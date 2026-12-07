//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

module compiler/backend/typed/cgen/decls

import std/core/undiv
import std/data/map
import std/data/set
import std/data/sort
import pretty/pprint
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/layout
import compiler/backend/typed/cgen/layout
import compiler/backend/typed/cgen/koka

// The payload of the block of an open constructor: the tag string of the constructor (the `_tag`
// of Koka's base struct), followed by the fields.
pub fun open-payload(fs: list<vtype>): vtype
  VProd(Cons((pos-field(0), VPtr(APrim(PString))), zip(list(1, fs.length), fs).map(fn((i, f)) (pos-field(i), f))))

// the top-level string that tags the blocks of an open constructor
pub fun open-tag-name(c: name): name
  make-hidden-name("tag", c)

// The declarations of the datatypes and open constructors of a module. Value types are declared in
// dependency order, after the reference types.
pub fun type-decls(mod-name: name, prog: program): div list<string>
  fun owned(n: name): bool
    n.is-qualified && n.qualifier == mod-name
  fun is-value-body(b: type-body): bool
    match b
      BodyValue -> True
      _ -> False
  val own = prog.types.values.filter(fn(d) owned(d.name) && koka-prim-types.find(fn((n, _)) n == d.name).is-nothing)
  val values = own.filter-map(fn(d) match d.body { BodyValue(v) -> Just((d, v)); _ -> Nothing })
  val refs = own.filter(fn(d) !is-value-body(d.body))
  val opens = prog.sigs.list.filter-map(fn((c, s)) match s { SigCon(_, fs, n) | owned(c) -> Just((c, fs, n)); _ -> Nothing })
  refs.flatmap(base-decls) ++ dependency-order(values).flatmap(value-decls)
    ++ refs.flatmap(ref-con-decls) ++ opens.flatmap(open-con-decls)

fun dependency-order(vs: list<(type-def,vtype)>): div list<(type-def,vtype)>
  strongly-connected-flat(vs.map(fn(x) (x, x.fst.name, x.fst.labels.flatmap(fn(l) l.decls.filter-map(fn(d) d)))))

// The nodes in the order of `flattenSCCs . stronglyConnComp` from Haskell's `Data.Graph`:
// strongly connected components with dependencies first, which the header needs, and the exact
// order within and between them, which the generated header shows. The vertices are sorted by key;
// edges to keys that are not nodes are ignored.
fun strongly-connected-flat(nodes: list<(a, name, list<name>)>): div list<a>
  val sorted = nodes.sort(?(<) = fn((_, k1, _), (_, k2, _)) k1 < k2)
  val n = sorted.length
  val index : map<name,int> = map/from-list(zip(sorted.map(fn((_, k, _)) k), list(0, n - 1)))
  val adj : map<int,list<int>> = map/from-list(zip(list(0, n - 1), sorted.map(fn((_, _, ds)) ds.filter-map(fn(d) index.lookup(d)))))
  // `transposeG` builds its adjacency lists by consing the reversed edges in vertex order
  fun reverse-edges(m: map<int,list<int>>, v: int): map<int,list<int>>
    adj.lookup(v).default([]).foldl(m, fn(m', w) m'.set(w, Cons(v, m'.lookup(w).default([]))))
  val tadj : map<int,list<int>> = list(0, n - 1).foldl(map/empty(), reverse-edges)
  // `dfs`: a preorder forest from the roots in order, skipping visited vertices; returns
  // the forest's vertices in preorder per tree and in postorder overall
  fun dfs(g: map<int,list<int>>, roots: list<int>): div (list<list<int>>, list<int>)
    var visited := set/empty()
    var post := []
    fun visit(v: int): <div,local<_h>> list<int>
      if visited.member(v) then []
      else
        visited := visited.add(v)
        val below = g.lookup(v).default([]).flatmap(fn(w) visit(w))
        post := Cons(v, post)
        Cons(v, below)
    val trees = roots.filter-map(fn(r) match visit(r) { Nil -> Nothing; t -> Just(t) })
    (trees, post.reverse)
  val (_, post-order) = dfs(tadj, list(0, n - 1))
  val (forest, _) = dfs(adj, post-order.reverse)
  forest.concat.filter-map(fn(i) sorted[i].map(fst))

// reference, abstract and open types

fun base-decls(d: type-def): list<string>
  val tn = koka-type-name(d.name)
  val is-open = match d.body
    BodyOpen -> True
    _ -> False
  [ "struct " ++ tn ++ "_s { kk_block_t _block;" ++ (if is-open then " kk_string_t _tag;" else "") ++ " };",
    "typedef kk_datatype_t " ++ tn ++ ";",
    c-fun(tn, tn ++ "_dup", [tn ++ " _x"], ["return kk_datatype_dup(_x,_ctx);"]),
    c-fun("void", tn ++ "_drop", [tn ++ " _x"], ["kk_datatype_drop(_x,_ctx);"]),
    c-fun("kk_box_t", tn ++ "_box", [tn ++ " _x"], ["return kk_datatype_box(_x);"]),
    c-fun(tn, tn ++ "_unbox", ["kk_box_t _x", "kk_borrow_t _borrow"], ["return kk_datatype_unbox(_x);"]) ]

// the constructors of a reference type, which are our alternatives in order (not those of a lazy type)
fun ref-con-decls(d: type-def): div list<string>
  val tn = koka-type-name(d.name)
  fun is-box(a: atype): bool
    match a
      ABox -> True
      _ -> False
  val alts = match d.body
    BodyRef(ASum(ts)) -> Just(ts)
    BodyRef(ALazy) -> Nothing
    BodyRef(a) -> Just([(0, a)])
    _ -> Nothing
  match alts
    Just(ts) | ts.length == d.labels.length ->
      zip(ts, d.labels).flatmap(fn((alt, lbl)) ref-con(tn, ts.length == 1, ts.all(fn((_, a)) is-box(a)), alt, lbl))
    _ -> []

fun ref-con(tn: string, single: bool, all-heap: bool, (tag, shape): (int,atype), lbl: con-label): div list<string>
  val c = lbl.con-name
  val ktag = "(kk_tag_t)" ++ kk-tag(tag).show
  val sname = "struct " ++ koka-name(c)
  val test = if single then "true"
             elif all-heap then "kk_datatype_ptr_has_tag(x," ++ ktag ++ ",_ctx)"
             else "kk_datatype_has_ptr_tag(x," ++ ktag ++ ",_ctx)"
  fun heap-con(v: vtype, fields: list<(string,string,int)>): div list<string>
    val ct = layout(v)
    block-defs(ct) ++
    [ sname ++ " {\n  struct " ++ tn ++ "_s _base;" ++ fields.map(fn((ty, f, _)) "\n  " ++ ty ++ " " ++ f ++ ";").join ++ "\n};",
      c-fun(tn, con-new(c), ["kk_reuse_t _at", "int32_t _cpath"] ++ params(lbl, v),
            [sname ++ "* _con = kk_block_alloc_at_as(" ++ sname ++ ", _at, " ++ scan-of(ct).show ++ ", _cpath, " ++ ktag ++ ", _ctx);"]
            ++ fields.map(fn((_, f, _)) "_con->" ++ f ++ " = " ++ f ++ ";")
            ++ ["return kk_datatype_from_base(&_con->_base, _ctx);"]),
      c-fun(sname ++ "*", con-as(c), [tn ++ " x"], ["return kk_datatype_as(" ++ sname ++ "*, x, _ctx);"]) ]
    ++ fields.map(fn((_, f, j)) assert-eq("offsetof(" ++ sname ++ "," ++ f ++ ")", block-leaf-offset(ct, j)))
  match shape
    AUnit -> [ c-fun(tn, con-new(c), [], ["return kk_datatype_from_tag(" ++ ktag ++ ");"]),
               c-fun("bool", con-is(c), [tn ++ " x"], ["return kk_datatype_has_singleton_tag(x," ++ ktag ++ ");"]) ]
    ABox(v) -> Cons(c-fun("bool", con-is(c), [tn ++ " x"], ["return " ++ test ++ ";"]),
                    match named-fields(lbl, v) { Just(fields) -> heap-con(v, fields); Nothing -> [] })
    _ -> []

// value types

fun value-decls((d, v): (type-def,vtype)): div list<string>
  val tn = koka-type-name(d.name)
  val ct = layout(v)
  val labels = d.labels
  val structural = struct-defs-of(ct) ++ ["typedef " ++ ct-name(ct) ++ " " ++ tn ++ ";"]
  fun pun(e: string): string
    "kt_pun(" ++ ct-name(ct) ++ "," ++ e ++ ")"
  val dup-drop =
    [ c-fun(tn, tn ++ "_dup", [tn ++ " _x"], ["return " ++ (match dup-fun(ct) { Just(f) -> "kt_pun(" ++ tn ++ "," ++ f ++ "(" ++ pun("_x") ++ ",_ctx))"; Nothing -> "_x" }) ++ ";"]),
      c-fun("void", tn ++ "_drop", [tn ++ " _x"], [match drop-fun(ct) { Just(f) -> f ++ "(" ++ pun("_x") ++ ",_ctx);"; Nothing -> "" }]) ]

  // an enumeration is boxed as the singleton of its tag (`elab/representation/box-a`)
  fun enum-decls(ts: list<(sum-con,vtype)>): list<string>
    [ "enum " ++ tn ++ "_e { " ++ ts.map(fn((c, _)) koka-name(c.con-name)).join(", ") ++ " };",
      "typedef " ++ ct-name(ct) ++ " " ++ tn ++ ";" ]
    ++ ts.flatmap(fn((sc, _)) { val c = sc.con-name
                                [ c-fun(tn, con-new(c), [], ["return " ++ koka-name(c) ++ ";"]),
                                  c-fun("bool", con-is(c), [tn ++ " x"], ["return (x == " ++ koka-name(c) ++ ");"]) ] })
  val enum-box = c-fun("kk_box_t", tn ++ "_box", [tn ++ " _x"], ["return kk_datatype_box(kk_datatype_from_tag((kk_tag_t)_x + 1));"])

  // the named fields of each alternative with leaves
  fun alt-fields(((_, s), lbl): ((sum-con,vtype),con-label)): div maybe<maybe<list<(string,string,int)>>>
    if leaves(s).is-nil then Just(Nothing) else named-fields(lbl, s).map(Just)

  fun sum-decls(ts: list<(sum-con,vtype)>, alts: list<maybe<list<(string,string,int)>>>): div list<string>
    match ct
      CSum(cts) | sum-pads(cts).any(fn(p) p != 0) ->
        impossible("compiler/backend/typed/cgen/decls/sum-decls: the value type " ++ d.name.show ++ " needs padding, unlike in Koka's C backend")
      _ ->
        val scan = scan-of(ct) - 1
        val sname = koka-name(d.name) ++ "_s"
        val cons = zip(list(1, ts.length), zip(zip(ts, labels), alts))
        struct-defs-of(ct)
        ++ cons.filter-map(fn((_, (((sc, _), _), alt))) alt.map(fn(fs) con-struct(sc.con-name, fs)))
        ++ [ "struct " ++ sname ++ " {\n  kk_value_tag_t _tag;\n  union {"
             ++ cons.filter-map(fn((_, (((sc, _), _), alt))) alt.map(fn(_) "\n    struct " ++ koka-name(sc.con-name) ++ " " ++ member(sc.con-name) ++ ";")).join
             ++ (if scan > 0 then "\n    kk_box_t _fields[" ++ scan.show ++ "];" else "\n    int32_t _unused;")
             ++ "\n  } _cons;\n};",
             "typedef struct " ++ sname ++ " " ++ tn ++ ";",
             assert-eq("sizeof(" ++ tn ++ ")", "sizeof(" ++ ct-name(ct) ++ ")") ]
        ++ cons.flatmap fn((i, (((sc, s), lbl), alt)))
             val c = sc.con-name
             val fs = alt.default([])
             [ c-fun(tn, con-new(c), params(lbl, s),
                     [tn ++ " _con;", "_con._tag = kk_value_tag(" ++ i.show ++ ");"]
                     ++ list(0, scan - 1).map(fn(j) "_con._cons._fields[" ++ j.show ++ "] = kk_box_null();")
                     ++ fs.map(fn((_, f, _)) "_con._cons." ++ member(c) ++ "." ++ f ++ " = " ++ f ++ ";")
                     ++ ["return _con;"]),
               c-fun("bool", con-is(c), [tn ++ " x"], ["return kk_value_tag_eq(x._tag, kk_value_tag(" ++ i.show ++ "));"]) ]
             ++ fs.map(fn((_, f, j)) assert-eq("offsetof(struct " ++ koka-name(c) ++ "," ++ f ++ ")", leaf-offset(layout(s), j)))

  fun single-decls(lbl: con-label, fields: list<(string,string,int)>): div list<string>
    val c = lbl.con-name
    struct-defs-of(ct)
    ++ [ con-struct(c, fields),
         "typedef struct " ++ koka-name(c) ++ " " ++ tn ++ ";",
         assert-eq("sizeof(" ++ tn ++ ")", "sizeof(" ++ ct-name(ct) ++ ")") ]
    ++ fields.map(fn((_, f, j)) assert-eq("offsetof(" ++ tn ++ "," ++ f ++ ")", leaf-offset(ct, j)))
    ++ [ c-fun(tn, con-new(c), params(lbl, v), [tn ++ " _con;"] ++ fields.map(fn((_, f, _)) "_con." ++ f ++ " = " ++ f ++ ";") ++ ["return _con;"]),
         c-fun("bool", con-is(c), [tn ++ " x"], ["return true;"]) ]

  // as `elab/representation/box-a`: a raw value as a scalar, other values in a block with tag 1
  fun box(): div list<string>
    match leaves(v)
      Nil -> []
      [VRaw(r)] -> [c-fun("kk_box_t", tn ++ "_box", [tn ++ " _x"], ["return " ++ prim-box(r).fst ++ "(" ++ pun("_x") ++ ",_ctx);"])]
      [s] | is-enum(s) -> []
      _ ->
        val bt = "struct " ++ block-name(ct)
        block-defs(ct) ++
        [c-fun("kk_box_t", tn ++ "_box", [tn ++ " _x"],
               [bt ++ "* _b = kk_block_alloc_as(" ++ bt ++ ", " ++ scan-of(ct).show ++ ", (kk_tag_t)1, _ctx);",
                "_b->p = " ++ pun("_x") ++ ";",
                "return kt_box_from_block(&_b->_block,_ctx);"])]

  fun sequence(xs: list<maybe<a>>): maybe<list<a>>
    match xs
      Nil -> Just(Nil)
      Cons(Just(x), rest) -> sequence(rest).map(fn(ys) Cons(x, ys))
      Cons(Nothing, _) -> Nothing

  val other = fn()
    match labels
      [lbl] | !leaves(v).is-nil -> match named-fields(lbl, v)
        Just(fields) -> single-decls(lbl, fields) ++ dup-drop ++ box()
        Nothing -> structural ++ dup-drop ++ box()
      _ -> structural ++ dup-drop ++ box()
  match v
    // (a single constructor whose only field is a sum is that sum, see `con-fields`)
    VSum(ts) | ts.length == labels.length && is-enum(v) -> enum-decls(ts) ++ dup-drop ++ [enum-box]
    VSum(ts) ->
      val alts = if ts.length == labels.length then sequence(zip(ts, labels).map(alt-fields)) else Nothing
      match alts
        Just(fss) -> sum-decls(ts, fss) ++ dup-drop
        Nothing -> if labels.length > 1 then structural ++ dup-drop else other()
    _ -> other()

fun con-struct(c: name, fields: list<(string,string,int)>): string
  "struct " ++ koka-name(c) ++ " {" ++ fields.map(fn((ty, f, _)) "\n  " ++ ty ++ " " ++ f ++ ";").join ++ "\n};"

fun member(c: name): string
  koka-local(c.unqualify)

// open constructors

// `new_C` of an open constructor (its fields have positional names)
fun open-con-decls((c, fs, n): (name,list<vtype>,name)): div list<string>
  if fs.any(fn(f) leaves(f).length > 1) then return []
  val ct = layout(open-payload(fs))
  val bt = "struct " ++ block-name(ct)
  val tag = c-name(open-tag-name(c))
  val xs = zip(list(0, fs.length - 1), fs).map(fn((i, t)) ("x" ++ i.show, t))
  val (reuse-params, at, cpath) = if fs.is-nil then ([], "kk_reuse_null", "0") else (["kk_reuse_t _at", "int32_t _cpath"], "_at", "_cpath")
  fun leaf(j: int): string
    match ct
      CProd -> "p.f" ++ j.show
      _ -> "p"
  val with-leaves = xs.filter(fn((_, t)) !leaves(t).is-nil)
  block-defs(ct) ++
  [ "extern kk_box_t " ++ tag ++ ";",
    c-fun(koka-type-name(n), con-new(c), reuse-params ++ xs.map(fn((x, t)) koka-field-type(Nothing, t) ++ " " ++ x),
          [bt ++ "* _b = kk_block_alloc_at_as(" ++ bt ++ ", " ++ at ++ ", " ++ scan-of(ct).show ++ ", " ++ cpath ++ ", KK_TAG_OPEN, _ctx);",
           "_b->" ++ leaf(0) ++ " = kk_box_dup(" ++ tag ++ ",_ctx);"]
          ++ zip(list(1, with-leaves.length), with-leaves).map(fn((j, (x, t))) "_b->" ++ leaf(j) ++ " = " ++ from-koka(koka-field-type(Nothing, t), layout(t), x.text).show ++ ";")
          ++ ["return kk_datatype_from_ptr(&_b->_block,_ctx);"]) ]

// fields

// The fields of a constructor with the payload `v`, with their declared types: a constructor has
// no payload, that of its only field, or the product of its fields (`types/prod-fields`).
fun con-fields(lbl: con-label, v: vtype): list<(field,vtype,maybe<name>)>
  fun unpacked(t: vtype): vtype
    match t
      VExists(_, b) -> unpacked(b)
      _ -> t
  val types = match (lbl.fields, unpacked(v))
    (Nil, _) -> []
    ([_], t) -> [t]
    (_, VProd(fs)) -> fs.map(snd)
    (_, t) -> [t]
  val decls = lbl.decls ++ replicate(Nothing, types.length)
  zip(lbl.fields, zip(types, decls)).map(fn((f, (t, d))) (f, t, d))

// The fields with leaves of a constructor in memory order, with their Koka C type, C name and leaf
// index, if each field has at most one leaf.
fun named-fields(lbl: con-label, v: vtype): div maybe<list<(string,string,int)>>
  val fs = con-fields(lbl, v)
  if fs.any(fn((_, t, _)) leaves(t).length > 1) then return Nothing
  val with-leaves = fs.filter(fn((_, t, _)) !leaves(t).is-nil)
  val by-leaf = zip(list(0, with-leaves.length - 1), with-leaves).map(fn((j, (f, t, d))) (koka-field-type(d, t), c-field-name(f), j))
  val memory-order = match layout(v)
    CProd(lfs) -> lfs.map(fst)
    _ -> list(0, by-leaf.length - 1)
  Just(memory-order.map(fn(j) match by-leaf[j] { Just(x) -> x; Nothing -> impossible("compiler/backend/typed/cgen/decls/named-fields: leaf out of range") }))

// the parameters of `new_C`: all fields in source order
fun params(lbl: con-label, v: vtype): list<string>
  con-fields(lbl, v).map(fn((f, t, d)) koka-field-type(d, t) ++ " " ++ c-field-name(f))

fun c-field-name(Field(n): field): string
  koka-local(n.unqualify)

// Koka's C type of a field: that of its declared value type, or of its type
fun koka-field-type(decl: maybe<name>, t: vtype): string
  fun ptr-type(a: atype): string
    match a
      ACon(n, _) -> koka-k-type(KCon(n))
      APrim(p) -> koka-prim-type(p)
      AFun -> koka-k-type(KFun)
      AForall(_, b) -> ptr-type(b)
      _ -> koka-k-type(KBox)
  match (decl, t)
    (Just(n), _) -> koka-k-type(KCon(n))
    (_, VPtr(a)) -> ptr-type(a)
    (_, VExists(_, b)) -> koka-field-type(Nothing, b.pretend-decreasing)
    _ -> ct-name(layout(t))

// C syntax

fun con-new(c: name): string
  koka-name(make-hidden-name("new", c))

fun con-is(c: name): string
  koka-name(make-hidden-name("is", c))

fun con-as(c: name): string
  koka-name(make-hidden-name("as", c))

// a static inline function with a context parameter
fun c-fun(res: string, n: string, ps: list<string>, body: list<string>): string
  "static inline " ++ res ++ " " ++ n ++ "(" ++ (ps ++ ["kk_context_t* _ctx"]).join(", ") ++ ") {"
  ++ body.filter(fn(s) !s.is-empty).map(fn(s) "\n  " ++ s).join ++ "\n}"

fun assert-eq(a: string, b: string): string
  "_Static_assert(" ++ a ++ " == " ++ b ++ ", \"kt_decl\");"

// the offset of leaf `j` in a value of layout `ct`, and in the block of a box of it
fun leaf-offset(c: ct, j: int): string
  match c
    CProd -> "offsetof(" ++ ct-name(c) ++ ",f" ++ j.show ++ ")"
    _ -> "0"

fun block-leaf-offset(c: ct, j: int): string
  "offsetof(struct " ++ block-name(c) ++ ",p) + " ++ leaf-offset(c, j)

// the layout structs (defined by `cgen/layout`, guarded against repetition), without their final newline
fun struct-defs-of(c: ct): list<string>
  struct-defs(c).map(fn((_, s)) s.init)

fun block-defs(c: ct): list<string>
  struct-defs-of(c) ++ [block-def(c).snd.init]

fun string/init(s: string): string
  s.list.init.string

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* C code generation from the typed IR (after Perceus).

  Unboxed types are represented as described in `cgen/layout`. A boxed sum is a `kk_box_t`:
  the alternative with index `i` of a sum has kklib's tag `kk-tag(i)`; unit alternatives are
  singletons and boxes are heap blocks. Externals are called with their Koka C types and their
  arguments are converted.

  The C code is a `doc`, and a list of documents is a list of statements. Fresh names are
  numbered in the order the generator asks for them, so the order of the effectful steps below
  is part of the output.
*/
module compiler/backend/typed/cgen/cgen

import std/core/undiv
import std/num/float64
import std/data/map
import std/data/set
import pretty/pprint
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/layout
import compiler/lidar/ground
import compiler/lidar/pretty
import compiler/backend/typed/cgen/layout
import compiler/backend/typed/cgen/koka
import compiler/backend/typed/cgen/decls
import compiler/backend/typed/cgen/reuse-slots

pub struct cenv
  mod-name: name
  imports: list<name>       // all imported modules (their headers, initialization and termination)

// generation state

// `uses-local`: whether the current definition uses declarations of the C file (static functions)
// `on-demand`: the values of the module initialised on demand (`kt_once`)
// `order-rev` and `decls-rev` are in reverse order.
struct gstate
  uniq: int
  structs: map<string,string>
  order-rev: list<string>
  decls-rev: list<doc>
  wrappers: name-set
  uses-local: bool
  on-demand: name-set

// `joins`: the label and the parameters of each join point in scope, and whether it is
// recursive (its jumps then assign the parameters in parallel)
// `shared`: blocks known to be shared (the else branch of `IsUnique`, and its aliases)
struct gctx
  env: env
  cenv: cenv
  gamma: gamma
  joins: name-map<(doc,list<(path,vtype)>,bool)>
  shared: set<path>

alias gen = <m-state<gstate>,qfail,div>

fun mismatch(what: string): gen a
  q-fail("pattern match failure in " ++ what)

fun fresh-name(s: string): gen string
  state(fn(st: gstate) ("_" ++ s ++ st.uniq.show, st(uniq = st.uniq + 1)))

fun fresh(s: string): gen doc
  fresh-name(s).text

fun emit-decl(d: doc): gen ()
  modify(fn(st: gstate) st(decls-rev = Cons(d, st.decls-rev), uses-local = True))

// documents

fun num(i: int): doc
  i.show.text

fun is-empty-doc(d: doc): bool
  match d
    Empty -> True
    _ -> False

// names

fun local-name(Path(x, ss): path): doc
  // by index, as paths compare (a boxed alternative by kklib's tag)
  fun step-name(s: step): string
    match s
      SInjA(i) -> "inj" ++ kk-tag(i).show
      SInjV(i) -> "inj" ++ i.show
      SField(i) -> "field" ++ i.show
      _ -> s.show
  ("x_" ++ encode(x.show) ++ ss.map(fn(s) "_p_" ++ encode(step-name(s))).join).text

fun kt-init-name(m: name): string
  c-name(m) ++ "__init"

fun kt-done-name(m: name): string
  c-name(m) ++ "__done"

// the path of a module's C files, without the extension (as Koka's)
fun module-path(m: name): string
  module-name-to-path(m)

// C syntax

fun cty(c: ct): doc
  ct-name(c).text

// a block with each statement on its own line
fun block(ss: list<doc>): doc
  "{".text |.| nest(hcat(ss.filter(fn(s) !is-empty-doc(s)).map(fn(s) line |.| s)), 2) |.| line |.| "}".text

// a statement expression `({ s1; s2; e; })` with each statement on its own line
fun stmt-expr(ss: list<doc>, e: doc): doc
  "({".text |+| align(vcat(ss ++ [e |.| ";".text])) |+| "})".text

// `dup-expr` and `drop-stmt` of `cgen/layout` on documents
fun dup-doc(c: ct, e: doc): doc
  match dup-fun(c)
    Just(f) -> f.text |.| "(".text |.| e |.| ",_ctx)".text
    Nothing -> e

fun drop-doc(c: ct, e: doc): doc
  match drop-fun(c)
    Just(f) -> f.text |.| "(".text |.| e |.| ",_ctx);".text
    Nothing -> pprint/empty

// The statement of `dup x`, if `x` needs one. Like aggregate dup helpers, keep field dups
// inline: a call can spill another live field and enlarge even the unique path's stack frame.
// Root dups may be tail calls, so leave their inlining to the C compiler.
fun dup-stmt(cx: gctx, n: int, x: path, t: ty, c: ct, ve: doc): div doc
  fun generic()
    match dup-fun(c)
      Just(f) -> f.text |.| "(".text |.| ve |.| ",_ctx);".text
      Nothing -> pprint/empty
  val field = match canonical(x)
    Path(_, Cons) -> True
    _ -> False
  if n > 1 then
    val heap = match pointer-shape(cx.env, t)
      Just(a) -> shape-is-heap(a)
      Nothing -> Nothing
    match (c, heap)
      (CBox, Just(False)) -> pprint/empty
      (CBox, Just(True)) -> "kk_block_dup_n(kt_box_as_ptr(".text |.| ve |.| ",_ctx),".text |.| num(n) |.| ");".text
      _ -> match dup-fun(c)
        Just(f) -> f.text |.| "_n(".text |.| ve |.| ",".text |.| num(n) |.| ",_ctx);".text
        Nothing -> pprint/empty
  else match c
    CBox -> match pointer-shape(cx.env, t)
      Just(a) -> match shape-is-heap(a)
        Just(False) -> pprint/empty
        heap ->
          val is-heap = match heap { Just(True) -> True; _ -> False }
          val f = if is-heap then "kk_datatype_ptr_dup" else "kk_datatype_dup"
          if field then (if is-heap then "kt_datatype_ptr_dup_inline" else "kt_datatype_dup_inline").text |.| "(".text |.| ve |.| ",_ctx);".text
          else f.text |.| "(kk_datatype_unbox(".text |.| ve |.| "),_ctx);".text
      Nothing -> if field then "kt_box_dup_inline(".text |.| ve |.| ",_ctx);".text else generic()
    _ -> generic()

// C types

fun ctype(t: vtype): gen ct
  val c = layout(t)
  match check-layout(c)
    Nil -> ()
    errs -> q-fail("invalid layout of " ++ V(t).ppr ++ ": " ++ errs.join(" "))
  struct-defs(c).foreach(fn((n, d)) define-struct(n, d))
  c

fun define-struct(n: string, d: string): gen ()
  modify fn(st: gstate)
    if st.structs.contains(n) then st
    else st(structs = st.structs.set(n, d), order-rev = Cons(n, st.order-rev))

// block types for boxes
fun block-type(c: ct): gen doc
  val (n, d) = block-def(c)
  define-struct(n, d)
  "struct".text |+| block-name(c).text

// types of values

fun ty-of(cx: gctx, v: vval): gen vtype
  infer-v(cx.env, cx.gamma, v)

fun ty-of-name(cx: gctx, x: path): gen ty
  infer-var(cx.gamma, x)

fun ct-of(t: ty): gen ct
  match t
    V(v) -> ctype(v)
    A -> CBox

// Translate a binary shape decision using the pointer bit when it identifies
// the two sides; otherwise the decision uses their tag intervals. Like Koka's C
// backend, a side that is a single constructor without fields is compared with its
// encoding instead: C compilers lay out a loop around this test better.
fun pointer-test(ve: doc, left: atype, right: atype): maybe<doc>
  match (left, right, shape-is-heap(left), shape-is-heap(right))
    (ASum([(i, AUnit)]), _, _, Just(True)) -> Just(singleton-test(ve, i))
    (_, ASum([(i, AUnit)]), Just(True), _) -> Just("!".text |.| singleton-test(ve, i))
    (_, _, Just(l), Just(r)) | l != r -> Just((if l then pprint/empty else "!".text) |.| "kk_datatype_is_ptr(kk_datatype_unbox(".text |.| ve |.| "))".text)
    _ -> Nothing

// whether a boxed sum is the immediate constructor i
fun singleton-test(ve: doc, i: int): doc
  "kk_datatype_has_singleton_tag(kk_datatype_unbox(".text |.| ve |.| "),".text |.| num(kk-tag(i)) |.| ")".text

// values

// a global, read through its initialisation if it is initialised on demand
fun gen-glob(x: name): gen doc
  val on-demand = gets(fn(st: gstate) st.on-demand.member(x))
  if on-demand then
    modify(fn(st: gstate) st(uses-local = True))
    once-read(x)
  else c-name(x).text

fun gen-v(cx: gctx, value: vval): gen doc
  match value
    Var(x) -> local-name(x)
    UnitV -> "kk_Unit".text
    Lit(l) -> gen-lit(l)
    NoReuse -> "kk_reuse_null".text
    TyApp(v, _) -> gen-v(cx, v)
    // every pointer is a `kk_box_t`, `any*` included
    Up(v) -> gen-v(cx, v)
    // the representation of `V?` is that of `V`
    Some(v) -> gen-v(cx, v)
    Null(t) -> yielded-value(ctype(t))
    Ptr(_, v) -> gen-a(cx, v)
    Pack(_, _, v) -> gen-v(cx, v)
    Inj(i, t, v) ->
      if is-enum(t) then
        val c = ctype(t)
        "((".text |.| cty(c) |.| ")".text |.| num(i) |.| ")".text
      else
        val c = ctype(t)
        val alts = match c
          CSum(alts) -> alts
          _ -> mismatch("gen-v: injection")
        val scan = scan-of(c)
        val x = fresh("v")
        val e = gen-v(cx, v)
        val set-alt = match alts[i]
          Just(Just) -> x |.| "._cons.".text |.| alt-member(alts, i).text |+| "=".text |+| e |.| ";".text
          _ -> pprint/empty
        stmt-expr([cty(c) |+| x |.| ";".text, x |.| "._tag = kk_value_tag(".text |.| num(i + 1) |.| ");".text]
                  ++ list(0, scan - 2).map(fn(j) x |.| "._cons._fields[".text |.| num(j) |.| "] = kk_box_null();".text)
                  ++ [set-alt], x)
    Tuple ->
      val t = ty-of(cx, value)
      gen-prod(cx, t, prod-leaf-vals(value))
    Hole -> "kk_box_null()".text   // the placeholder (`kk_cctx_hole`)
    Context(b, k) -> gen-ctx(cx, b, k)

// Contexts have the same two-box layout as Koka's `cctx`; convert at the boundary.
fun to-cctx(e: doc): doc
  "kt_pun(kk_std_core_types__cctx,".text |.| e |.| ")".text

fun from-cctx(c: ct, e: doc): doc
  "kt_pun(".text |.| cty(c) |.| ",".text |.| e |.| ")".text

// Construct a context with `kk_cctx_empty` or `kk_cctx_create`.
fun gen-ctx(cx: gctx, b: atype, k: vval): gen doc
  val c = ctype(ty-of(cx, Context(b, k)))
  match k
    Hole -> from-cctx(c, "kk_cctx_empty(_ctx)".text)
    _ ->
      val (ss, res, hole-addr) = gen-hole-path(bind-var(cx, name-hole, V(VPtr(b))), k)
      stmt-expr(ss, from-cctx(c, "kk_cctx_create(".text |.| res |.| ",".text |.| hole-addr |.| ",_ctx)".text))

// An operation on contexts or cells is a C expression (`gen-operation`), and so is `ctx-copy`
// followed by plugging the copy (`copy-plug`).
fun is-operation(expr: vexpr): div bool
  match expr
    Append -> True
    Plug -> True
    CtxCopy -> True
    Memoize -> True
    _ -> copy-plug(expr).is-just

fun gen-operation(cx: gctx, expr: vexpr): gen doc
  match copy-plug(expr)
    Just((c, v)) ->
      val ve = gen-v(cx, v)
      plug("kk_cctx_apply", cx, c, ve)
    Nothing -> match expr
      Append(c, d) -> gen-append(cx, c, d)
      Plug(c, v) ->
        val ve = gen-v(cx, v)
        plug("kk_cctx_apply_linear", cx, c, ve)
      CtxCopy(c) ->
        val ct = ctype(ty-of(cx, c))
        val ce = gen-v(cx, c)
        val x = fresh("c")
        stmt-expr([cty(ct) |+| x |+| "=".text |+| ce |.| ";".text, "kt_ctx_copy(&".text |.| x |.| ".f0,&".text |.| x |.| ".f1,_ctx);".text], x)
      Memoize(c, _, k, v) -> gen-box(cx, k, In(c), v)
      _ -> q-fail("not an operation: " ++ expr.ppr)

// `let c' = ctx-copy c in c'[v]`: plugging a copy of `c`
fun copy-plug(expr: vexpr): div maybe<(vval,vval)>
  match expr
    Let(x, _, CtxCopy(c), Plug(Var(y), v)) -> if y == x && !fv-v(v).member(x) then Just((c, v)) else Nothing
    _ -> Nothing

// Appending a nonempty context plugs its `res` into the hole and keeps its hole
// (`kk_cctx_extend_linear`); `kk_cctx_compose_linear` handles a possibly empty second context.
fun gen-append(cx: gctx, c: vval, d: vval): gen doc
  val ct = ctype(infer-e(cx.env, cx.gamma, no-joins, Append(c, d)))
  val td = ty-of(cx, d)
  val de = gen-v(cx, d)
  match td
    VCtx(Full) ->
      val y = fresh("c")
      val ce = gen-v(cx, c)
      stmt-expr(["kk_std_core_types__cctx".text |+| y |+| "=".text |+| to-cctx(de) |.| ";".text],
                from-cctx(ct, "kk_cctx_extend_linear(".text |.| to-cctx(ce) |.| ",".text |.| y |.| ".res,".text |.| y |.| ".holeptr,_ctx)".text))
    _ ->
      val ce = gen-v(cx, c)
      from-cctx(ct, "kk_cctx_compose_linear(".text |.| to-cctx(ce) |.| ",".text |.| to-cctx(de) |.| ",_ctx)".text)

// fill the hole of a unique context in place (`kk_cctx_apply_linear`); a copy of a context
// is filled in place if it is unique and copied with the child otherwise (`kk_cctx_apply`)
fun plug(fill: string, cx: gctx, c: vval, ve: doc): gen doc
  val ce = gen-v(cx, c)
  fill.text |.| "(".text |.| to-cctx(ce) |.| ",".text |.| ve |.| ",_ctx)".text

// Allocate a one-hole value (`gen-box` records the context path in the header of each block on
// the path to the hole): the statements, `res` and the address of the hole (`kk_field_addr_t`).
// The address is bound before the context is used, as in `kk_cctx_extend_linear`.
fun gen-hole-path(cx: gctx, k: vval): gen (list<doc>, doc, doc)
  val r = fresh("r")
  val h = fresh("h")
  val ke = gen-v(cx, k)
  val fields = path-fields(cx, k)
  val bs = fields.map(fn(_) fresh("b"))
  val parents = Cons(r, zip(bs, fields).map(fn((x, (bt, f))) "((".text |.| bt |.| "*)".text |.| x |.| ")->".text |.| f))
  val steps = zip(bs, parents).map(fn((x, parent)) "kk_block_t*".text |+| x |+| "= kt_box_as_ptr(".text |.| parent |.| ",_ctx);".text)
  match (fields.last, bs.last)
    (Just((bt, f)), Just(lb)) ->
      val hole-decl = "kk_box_t".text |+| h |+| "= kk_internal_ptr_box(&((".text |.| bt |.| "*)".text |.| lb |.| ")->".text |.| f |.| ",_ctx);".text
      (Cons("kk_box_t".text |+| r |+| "=".text |+| ke |.| ";".text, steps ++ [hole-decl]), r, h)
    _ -> q-fail("not a one-hole value: " ++ k.ppr)

// the type of each block on the path, and the member that leads to the hole
fun path-fields(cx: gctx, v: vval): gen list<(doc,doc)>
  match v
    Ptr(_, a) -> block-of(cx, a)
    _ -> q-fail("not a one-hole value: " ++ v.ppr)

fun block-of(cx: gctx, a: aval): gen list<(doc,doc)>
  match a
    Roll(_, w) -> block-of(cx, w)
    InjA(_, _, w) -> block-of(cx, w)
    InjLazy(_, _, w) -> block-of(cx, w)
    Box(v) -> hole-payload(cx, v)
    BoxAt(_, v) -> hole-payload(cx, v)
    _ -> q-fail("not a one-hole value: " ++ a.ppr)

fun hole-payload(cx: gctx, v: vval): gen list<(doc,doc)>
  val ct = ctype(ty-of(cx, v))
  val bt = block-type(ct)
  val (member, inner) = hole-member(cx, ct, v)
  val rest = match inner
    Just(i) -> path-fields(cx, i)
    Nothing -> []
  Cons((bt, member), rest)

// the member of a payload that leads to the hole, and the nested one-hole value there
fun hole-member(cx: gctx, c: ct, v: vval): gen (doc, maybe<vval>)
  fun leaf(w: vval, i: int): gen (int, maybe<vval>)
    match w
      Hole -> (i, Nothing)
      Tuple(ws) ->
        var before := []
        var rest := ws
        while { match rest { Cons(u, _) -> holes(u) != 1; Nil -> False } }
          match rest
            Cons(u, us) -> { before := Cons(u, before); rest := us }
            Nil -> ()
        match rest
          Cons(u, _) ->
            val tws = before.reverse.map(fn(b) ty-of(cx, b))
            leaf(u.pretend-decreasing, i + tws.map(fn(s) leaves(s).length).sum)
          Nil -> q-fail("not a one-hole value: " ++ w.ppr)
      _ -> (i, Just(w))
  val (j, inner) = leaf(v, 0)
  val member = match c
    CProd -> "p.f".text |.| num(j)
    _ -> "p".text
  (member, inner)

// Injections only contain construction forms, so their tag can be passed down to
// the allocation; a box or unit outside a sum has index 0.
fun gen-a(cx: gctx, v: aval): gen doc
  gen-a-in(cx, 0, v)

fun gen-a-in(cx: gctx, tag: int, value: aval): gen doc
  match value
    Fun(f) -> static-fun(f)
    UnitA -> "kk_datatype_box(kk_datatype_from_tag((kk_tag_t)".text |.| num(kk-tag(tag)) |.| "))".text
    Roll(_, v) -> gen-a-in(cx, tag, v)
    InjA(i, ASum, v) -> gen-a-in(cx, i, v)
    InjA -> q-fail("injection into a non-sum")
    InjLazy(_, _, v) -> gen-a-in(cx, tag, v)
    Box(v) -> gen-box(cx, tag, Fresh, v)
    Constant(c) -> gen-constant(c)
    BoxAt(r, v) -> gen-box(cx, tag, At(r), v)
    Scalar(v) -> gen-scalar(cx, v)
    OpenCon(c, tys, vs) -> gen-open-con(cx, c, tys, vs)
    Lam(ps, r, e) -> gen-lam(cx, ps, r, e)

fun prod-leaf-vals(v: vval): list<vval>
  match v
    Tuple(vs) -> vs.flatmap(fn(w) prod-leaf-vals(w.pretend-decreasing))
    _ -> [v]

// construct an unboxed product from values for its components
fun gen-prod(cx: gctx, t: vtype, vs: list<vval>): gen doc
  val parts = vs.map fn(v)
    val e = gen-v(cx, v)
    val tv = ty-of(cx, v)
    (e, tv)
  prod-from(t, parts)

// an unboxed product from the C expressions of its components and their types
fun prod-from(t: vtype, parts: list<(doc,vtype)>): gen doc
  val c = ctype(t)
  match c
    CProd ->
      // each value covers some leaves
      val x = fresh("p")
      var i := 0
      val assigns = parts.flatmap fn((e, s))
        val n = leaves(s).length
        val as' = leaf-assign(x, i, n, s, e)
        i := i + n
        as'
      stmt-expr(Cons(cty(c) |+| x |.| ";".text, assigns), x)
    // at most one value has a leaf
    _ -> match parts.filter(fn((_, s)) !leaves(s).is-nil).map(fst)
      [e] -> e
      _ -> "kk_Unit".text

fun leaf-assign(x: doc, i: int, n: int, s: vtype, e: doc): gen list<doc>
  if n == 0 then ["(void)(".text |.| e |.| ");".text]
  elif n == 1 then [x |.| ".f".text |.| num(i) |+| "=".text |+| e |.| ";".text]
  else
    val sct = ctype(s)
    val y = fresh("q")
    Cons(cty(sct) |+| y |+| "=".text |+| e |.| ";".text,
         list(0, n - 1).map(fn(j) x |.| ".f".text |.| num(i + j) |+| "=".text |+| y |.| ".f".text |.| num(j) |.| ";".text))

// project a component (a range of leaves) from a product
fun proj-leaves(whole: vtype, e: doc, start: int, part: vtype): gen doc
  val n = leaves(part).length
  val c = ctype(part)
  val wct = ctype(whole)
  if start == 0 && c == wct then e
  elif n == 0 then "kk_Unit".text
  else match wct
    CProd | n == 1 -> "(".text |.| e |.| ").f".text |.| num(start)
    CProd ->
      val y = fresh("q")
      stmt-expr(Cons(cty(c) |+| y |.| ";".text,
                     list(0, n - 1).map(fn(j) y |.| ".f".text |.| num(j) |+| "= (".text |.| e |.| ").f".text |.| num(start + j) |.| ";".text)), y)
    _ -> e

// where the block of a box comes from
type alloc
  Fresh
  At(credit: path)
  In(cell: vval)

// a box: freshly allocated, in the block of a
// reuse credit, or over the block of a cell (whose old fields were taken, see `[lock]`, and
// whose reference count is kept). A box on the path of a one-hole value records the context path with its header (see `gen-hole-path`).
fun gen-box(cx: gctx, tag: int, at: alloc, v: vval): gen doc
  val t = ty-of(cx, v)
  val c = ctype(t)
  val e = gen-v(cx, v)
  val bt = block-type(c)
  val x = fresh("b")
  val cpath = if holes(v) == 1 then
                val (member, _) = hole-member(cx, c, v)
                Just("(uint8_t)kk_field_index_of(".text |.| bt |.| ",".text |.| member |.| ")".text)
              else Nothing
  val scan = num(scan-of(c))
  val ktag = num(kk-tag(tag))
  val path = cpath.default("0".text)
  val box = "kt_box_from_block(&".text |.| x |.| "->_block,_ctx)".text
  fun alloc-at(r: doc): doc
    "kk_block_alloc_at_as(".text |.| bt |.| ",".text |.| r |.| ",".text |.| scan |.| ",".text |.| path |.| ",(kk_tag_t)".text |.| ktag |.| ",_ctx)".text
  val alloc-fresh = match cpath
    Nothing -> "kk_block_alloc_as(".text |.| bt |.| ",".text |.| scan |.| ",(kk_tag_t)".text |.| ktag |.| ",_ctx)".text
    Just -> alloc-at("kk_reuse_null".text)
  val set-path = match cpath
    Nothing -> pprint/empty
    Just(i) -> x |.| "->_block.header._field_idx =".text |+| i |.| ";".text
  fun store(): gen list<doc>
    val y = fresh("p")
    Cons(cty(c) |+| y |+| "=".text |+| e |.| ";".text, store-from(c, x, y))
  match at
    Fresh ->
      val s = store()
      stmt-expr(Cons(bt |.| "*".text |+| x |+| "=".text |+| alloc-fresh |.| ";".text, s), box)
    At(r) ->
      val rt = ty-of-name(cx, r)
      val check = "_Static_assert(sizeof(".text |.| bt |.| ") ==".text |+| num(block-size(c)) |.| ",\"kt_reuse\");".text
      match rt
        V(VReuse(Full)) ->
          val y = fresh("reuse_payload")
          fun field(i: int): doc
            match c
              CProd -> ".f".text |.| num(i)
              _ -> pprint/empty
          fun writes(matches: list<bool>): list<doc>
            zip(list(0, matches.length - 1), matches).filter-map fn((i, same))
              if same then Nothing else Just(x |.| "->p".text |.| field(i) |+| "=".text |+| y |.| field(i) |.| ";".text)
          fun set-tag(k: maybe<int>): doc
            match k
              Just(k') | k' == tag -> pprint/empty
              _ -> x |.| "->_block.header.tag = (kk_tag_t)".text |.| ktag |.| ";".text
          fun set-scan(old-scan: int): doc
            if old-scan == scan-of(c) then pprint/empty else x |.| "->_block.header.scan_fsize =".text |+| scan |.| ";".text
          // A described credit is a unique block of its described payload,
          // so its header only needs the new tag and scan size, where they differ,
          // and only the fields that change are stored. Dups still run, in `y`.
          val update = match kept-leaves(rt, t, v)
            Just((k, old-scan, matches)) -> [set-tag(k), set-scan(old-scan), set-path] ++ writes(matches)
            Nothing -> Cons("kk_block_init(&".text |.| x |.| "->_block,sizeof(".text |.| bt |.| "),".text |.| scan |.| ",".text |.| path |.| ",(kk_tag_t)".text |.| ktag |.| ");".text,
                            store-from(c, x, y))
          stmt-expr([check, cty(c) |+| y |+| "=".text |+| e |.| ";".text, bt |.| "*".text |+| x |+| "= (".text |.| bt |.| "*)".text |.| local-name(r) |.| ";".text]
                    ++ update, box)
        // a credit that may be empty, which `expandreuse` did not test
        _ ->
          val s = store()
          stmt-expr([check, bt |.| "*".text |+| x |+| "=".text |+| alloc-at(local-name(r)) |.| ";".text] ++ s, box)
    In(cell) ->
      val w = fresh("v")
      val ye = gen-v(cx, cell)
      val clear = "kt_block_clear(kt_box_as_ptr(".text |.| ye |.| ",_ctx),".text |.| scan |.| ",(kk_tag_t)".text |.| ktag |.| ",_ctx)".text
      stmt-expr([cty(c) |+| w |+| "=".text |+| e |.| ";".text, bt |.| "*".text |+| x |+| "= (".text |.| bt |.| "*)".text |.| clear |.| ";".text,
                 set-path] ++ store-from(c, x, w), box)

// Store a payload `y` in the block `x`: a product field by field, as a whole struct copy can
// also copy its padding, from a temporary on the stack.
fun store-from(c: ct, x: doc, y: doc): list<doc>
  match c
    CUnit -> []
    CProd(fs) -> fs.map(fn((i, _)) x |.| "->p.f".text |.| num(i) |+| "=".text |+| y |.| ".f".text |.| num(i) |.| ";".text)
    _ -> [x |.| "->p =".text |+| y |.| ";".text]

// A projection copies the field into a local.
fun gen-projection(cx: gctx, dest: dest, v: vval, j: int, x: path, e: vexpr): gen list<doc>
  val t = ty-of(cx, v)
  val (start, u) = field-range(t, j)
  val (base, pre) = match v
    Var(z) -> (local-name(z), [])
    _ ->
      val ve = gen-v(cx, v)
      val z = fresh("product")
      val c = ctype(t)
      (z, [cty(c) |+| z |+| "=".text |+| ve |.| ";".text])
  val p = proj-leaves(t, base, start, u)
  val c = ctype(u)
  val body = gen-e(bind-var(cx, x, V(u)), dest, e)
  pre ++ [declare(cty(c), x, p)] ++ body

// the first leaf and the type of the field i of a product
fun field-range(t: vtype, i: int): gen (int, vtype)
  match t
    VProd(fs) | i < fs.length -> match fs[i]
      Just((_, f)) -> (fs.take(i).map(fn((_, s)) leaves(s).length).sum, f)
      Nothing -> q-fail("projection of a non-product")
    _ -> q-fail("projection of a non-product")

// `[deref]` and `[unroll]` keep the pointer
// `x` is the same block as `y`, so it is shared if `y` is
fun share-alias(cx: gctx, y: path, x: path): gctx
  if cx.shared.member(y) then cx(shared = cx.shared.add(x)) else cx

// `share-alias` for a destructuring of a value, whose binder is an alias only of a variable
fun share-val-alias(cx: gctx, v: vval, x: path): gctx
  match v
    Var(y) -> share-alias(cx, y, x)
    _ -> cx

fun gen-alias(cx: gctx, dest: dest, ve: doc, x: path, t: ty, e: vexpr): gen list<doc>
  val s = gen-e(bind-var(cx, x, t), dest, e)
  Cons(declare("kk_box_t".text, x, ve), s)

// The contents of a box are loaded at once, while the box is alive.
fun gen-unbox(cx: gctx, dest: dest, v: path, x: path, e: vexpr): gen list<doc>
  val a = match ty-of-name(cx, v)
    A(a) -> a
    _ -> mismatch("gen-unbox")
  val t = box-contents(a)
  val ue = unbox-block(t, local-name(v))
  gen-read(cx, dest, x, t, ue, e)

// The read borrows the scalar; a heap-backed one is released by its drop (`drop-scalar`).
fun gen-unscalar(cx: gctx, dest: dest, v: path, x: path, e: vexpr): gen list<doc>
  val r = match ty-of-name(cx, v)
    A(AScalar(r)) -> r
    _ -> mismatch("gen-unscalar")
  gen-read(cx, dest, x, VRaw(r), unbox-scalar(r, local-name(v)), e)

// bind the contents `ue : t` that were read from a box or scalar
fun gen-read(cx: gctx, dest: dest, x: path, t: vtype, ue: doc, e: vexpr): gen list<doc>
  val c = ctype(t)
  val s = gen-e(bind-var(cx, x, V(t)), dest, e)
  Cons(declare(cty(c), x, ue), s)

// `[unbox-ru]` of `z` takes its block as a credit, which may then be freed or written. Its
// contents were already loaded at `[bunbox]`.
fun gen-unbox-ru(cx: gctx, dest: dest, z: path, e: vexpr): gen list<doc>
  val g' = unbox-ru-gamma(cx.gamma, z)
  val s = gen-e(cx(gamma = g'), dest, e)
  Cons(declare("kk_reuse_t".text, child(z, SCredit), "kt_box_as_ptr(".text |.| local-name(z) |.| ",_ctx)".text), s)

// `[copy-ru]` of `z` allocates a block with the header of `z` and copies its payload, and
// `[alloc-ru]` (`copy` is false) only allocates the block. The header is not copied: the
// reference count of `z` may change concurrently if `z` is thread-shared, and the copy needs a
// fresh one. The runtime's `kk_block_alloc_copy` would dup the fields, which the copy does
// not own.
fun gen-copy-ru(copy: bool, cx: gctx, dest: dest, z: path, r: path, e: vexpr): gen list<doc>
  val g' = if copy then copy-ru-gamma(cx.gamma, z, r) else alloc-ru-gamma(cx.gamma, z, r)
  val c = ctype(box-contents(infer-a-var(cx.gamma, z)))
  val bt = block-type(c)
  val x = fresh("copy")
  val s = gen-e(cx(gamma = g'), dest, e)
  val old = "((".text |.| bt |.| "*)kt_box_as_ptr(".text |.| local-name(z) |.| ",_ctx))".text
  val copy-payload = match c
    CUnit -> pprint/empty
    _ -> if copy then "memcpy(&".text |.| x |.| "->p,&".text |.| old |.| "->p,sizeof(".text |.| x |.| "->p));".text else pprint/empty
  [bt |.| "*".text |+| x |+| "= kk_block_alloc_as(".text |.| bt |.| ",".text |.| num(scan-of(c)) |.| ",(kk_tag_t)".text |.| num(kk-tag(box-tag(z))) |.| ",_ctx);".text,
   copy-payload,
   declare("kk_reuse_t".text, r, "&".text |.| x |.| "->_block".text)] ++ s

// `[lock]` of `z` takes its block as a cell, the pointer to the block, which is then written.
fun gen-lock(cx: gctx, dest: dest, z: path, e: vexpr): gen list<doc>
  val g' = lock-gamma(cx.gamma, z)
  val s = gen-e(cx(gamma = g'), dest, e)
  Cons(declare("kk_box_t".text, child(z, SCredit), local-name(z)), s)

// Koka's `box` of a scalar
fun gen-scalar(cx: gctx, v: vval): gen doc
  val r = match ty-of(cx, v)
    VRaw(r) -> r
    _ -> mismatch("gen-scalar")
  val e = gen-v(cx, v)
  prim-box(r).fst.text |.| "(".text |.| e |.| ",_ctx)".text

fun unbox-scalar(r: raw-type, e: doc): doc
  // kklib's `kk_uint8_unbox` takes no ownership argument: a `uint8` is always an immediate box
  val borrow = match r
    RInt(IntType(Unsigned, W8)) -> pprint/empty
    _ -> ",KK_BORROWED".text
  prim-box(r).snd.text |.| "(".text |.| e |.| borrow |.| ",_ctx)".text

// Koka's box of a scalar is a heap block only on targets where the scalar is not immediate
// (`scalar-heap-size`), and needs no drop elsewhere. Like kklib's unbox, which ignores
// ownership there, this does not release a polymorphic `kk_box_any` either.
fun drop-scalar(r: raw-type, e: doc): doc
  val d = drop-doc(CBox, e)
  match scalar-heap-size(r)
    Nothing -> d
    Just(0) -> pprint/empty
    Just(n) -> "if (KK_INTF_SIZE <=".text |+| num(n) |.| ")".text |+| block([d])

// the payload of a box, which is never the dummy value of a yield (`[is-null]`)
fun unbox-block(t: vtype, e: doc): gen doc
  val c = ctype(t)
  match c
    CUnit -> "kk_Unit".text
    _ ->
      val bt = block-type(c)
      "((".text |.| bt |.| "*)kt_box_as_ptr(".text |.| e |.| ",_ctx))->p".text

// The dummy value of a yield: Koka's `box-any` in every pointer, which the runtime may drop
// (`kcompose`), as `kk_valuetype_unbox_from_any` makes it, with the null in its niche (`niche`).
fun yielded-value(c: ct): doc
  match (c, niche(c))
    (CUnit, _) -> "kk_Unit".text
    (CBox, _) -> "kk_box_any(_ctx)".text
    (CEnum, _) -> enum-null(c)
    (_, Just(n)) | !(n.snd == CBox) ->
      stmt-expr([cty(c) |+| "_kt_d = kt_yielded(".text |.| cty(c) |.| ");".text, niche-field(n, "_kt_d".text) |+| "=".text |+| leaf-null(n.snd) |.| ";".text], "_kt_d".text)
    _ -> "kt_yielded(".text |.| cty(c) |.| ")".text

// The null of a tag (of an enum or a value sum) is all ones, which is never a tag (`enum-size`,
// and an odd word that is not one of the small integers 1..n); a pointer's is `box-any`.
fun leaf-null(leaf: ct): doc
  match leaf
    CSum -> "kt_null_tag".text
    _ -> enum-null(leaf)

fun enum-null(c: ct): doc
  "((".text |.| cty(c) |.| ")-1)".text

// the niche leaf of a value (`niche`): a pointer or a tag
fun niche-field((path, leaf): (list<int>, ct), e: doc): doc
  val field = hcat(Cons(e, path.map(fn(i) ".f".text |.| num(i))))
  match leaf
    CSum -> field |.| "._tag".text
    _ -> field

// whether the niche of a value is the null
fun null-test(n: (list<int>, ct), e: doc): doc
  val field = niche-field(n, e)
  match n.snd
    CBox -> "kt_is_box_any(".text |.| field |.| ",_ctx)".text
    CSum -> "kt_is_null_tag(".text |.| field |.| ")".text
    leaf -> "(".text |.| field |+| "==".text |+| enum-null(leaf) |.| ")".text

// literals

// a hexadecimal float literal, as Haskell's `showHFloat`: exact, and keeps negative zero
fun hfloat(d: float64): string
  d.show-hex(use-capitals = False)

fun gen-lit(l: lit): doc
  match l
    LitSmallInt(i) -> "kt_box_integer(kk_integer_from_small(".text |.| num(i) |.| "))".text
    LitInt(t, i) -> raw-lit(t, i)
    LitFloat(d) -> hfloat(d).text
    LitChar(c) -> "((kk_char_t)".text |.| num(c.int) |.| ")".text

// A constant is an owned reference: a fresh big integer, or a static string (whose reference
// count stays fixed, so a reference to it need not be dropped).
fun gen-constant(c: constant): gen doc
  match c
    ConstInt(i) -> "kt_box_integer(".text |.| big-int-lit(i) |.| ")".text
    ConstString(s) | s.is-empty -> "kt_box_string(kk_string_empty())".text
    ConstString(s) ->
      val x = fresh("s")
      val (cstr, clen) = cstring(s)
      stmt-expr(["kk_define_string_literal(static,".text |.| x |.| ",".text |.| num(clen) |.| ",".text |.| cstr.text |.| ",_ctx);".text],
                "kt_box_string(kk_string_dup(".text |.| x |.| ",_ctx))".text)

// Use a C literal when it fits; exclude the signed minimum, which is not a valid C literal.
// a big integer (`ConstInt`)
fun big-int-lit(i: int): doc
  if i.abs < 9223372036854775808 then "kk_integer_from_int64(KK_I64(".text |.| num(i) |.| "),_ctx)".text
  else "kk_integer_from_str(\"".text |.| num(i) |.| "\",_ctx)".text

// a literal of a raw integer type; the minimum of a signed type is not a C literal
fun raw-lit(t: int-type, i: int): doc
  val (lo, _) = int-range(t)
  if i == lo && lo < 0 then "(".text |.| raw-lit-in-range(t, i + 1) |+| "- 1)".text
  else raw-lit-in-range(t, i)

fun raw-lit-in-range(t: int-type, i: int): doc
  match t
    IntType(Signed, W32) -> "KK_I32(".text |.| num(i) |.| ")".text
    IntType(Signed, W64) -> "KK_I64(".text |.| num(i) |.| ")".text
    IntType(Signed, WSize) -> "KK_IZ(".text |.| num(i) |.| ")".text
    IntType(Signed, WPtr) -> "KK_IP(".text |.| num(i) |.| ")".text
    _ -> "((".text |.| ct-name(CPrim(RInt(t))).text |.| ")".text |.| num(i) |.| ")".text

fun cstring(s: string): (string, int)
  fun hex2(b: int): string
    b.show-hex(2, use-capitals = False, pre = "")
  fun bytes(bs: list<int>): string
    "\" \"" ++ bs.map(fn(b) "\\x" ++ hex2(b)).join ++ "\" \""
  fun escape(c: char): (string, int)
    val x = c.int
    if x == 0 then (bytes([0xC0, 0x80]), 2)
    elif c < ' ' then
      (if c == '\n' then "\\n" elif c == '\r' then "\\r" elif c == '\t' then "\\t" else bytes([x]), 1)
    elif x <= 0x7F then
      (if c == '"' then "\\\"" elif c == '\'' then "\\'" elif c == '\\' then "\\\\" elif c == '?' then "\\?" else c.string, 1)
    elif x <= 0x7FF then (bytes([0xC0 + x / 64, 0x80 + x % 64]), 2)
    elif x <= 0xFFFF then (bytes([0xE0 + x / 4096, 0x80 + (x / 64) % 64, 0x80 + x % 64]), 3)
    else (bytes([0xF0 + x / 262144, 0x80 + (x / 4096) % 64, 0x80 + (x / 64) % 64, 0x80 + x % 64]), 4)
  val es = s.list.map(escape)
  ("\"" ++ es.map(fst).join ++ "\"", es.map(snd).sum)

// top-level functions as values
fun static-fun(f: name): gen doc
  modify(fn(st: gstate) st(wrappers = st.wrappers.add(f), uses-local = True))
  val x = fresh("f")
  stmt-expr(["kk_define_static_function(".text |.| x |.| ",".text |.| c-name(f).text |.| "_fun,_ctx);".text], "kk_datatype_box(".text |.| x |.| ")".text)

// closures
fun gen-lam(cx: gctx, ps: list<(path,mode,vtype)>, r: vtype, e: vexpr): gen doc
  val caps = lam-free(ps, e).list
  val cap-tys = caps.map fn(x)
    match cx.gamma.lookup(x)
      Just(t) -> (x, t)
      Nothing -> q-fail("unbound captured variable " ++ x.show)
  val cap-cts = cap-tys.map(fn((_, t)) ct-of(t))
  // the captures in memory order, like the fields of a product
  val fields = order-fields(zip(list(0, cap-cts.length - 1), cap-cts))
  val scan = 1 + fields.map(fn((_, c)) scan-of(c)).sum
  val n = fresh-name("lam")
  val sname = ("struct kt_clo" ++ n).text
  val fname = ("kt_fun" ++ n).text
  val (cps, tokens) = erased(ps.map(fn((x, _, t)) (x, t)))
  val pcts = cps.map(fn((_, t)) ctype(t))
  val rct = ctype(r)
  val struct-def = sname |+| block(Cons("struct kk_function_s _base;".text, fields.map(fn((i, c)) cty(c) |+| "c".text |.| num(i) |.| ";".text))) |.| ";".text
  val g' = map/from-list(ps.map(fn((x, _, t)) (x, V(t)))).union(cx.gamma)
  val cx' = cx(gamma = g', joins = map/empty())
  val body = gen-e(cx', DReturn, e)
  fun cap(i: int): doc
    local-name(caps[i].default(Path(new-hidden-name("cap"), [])))
  // Transfer captures from unique closures; shared closures retain their own references.
  val loads = fields.map(fn((i, c)) cty(c) |+| cap(i) |+| "= _self->c".text |.| num(i) |.| ";".text)
  val units = zip(caps, cap-cts).filter-map(fn((x, c)) match c { CUnit -> Just(unit-local(x)); _ -> Nothing })
  val dups = fields.filter-map(fn((i, c)) if needs-rc(c) then Just(cap(i) |+| "=".text |+| dup-doc(c, cap(i)) |.| ";".text) else Nothing)
  val sig = "static".text |+| cty(rct) |+| fname |.| "(kk_function_t _fself".text
            |.| hcat(zip(cps, pcts).map(fn(((x, _), c)) ", ".text |.| cty(c) |+| local-name(x))) |.| ", kk_context_t* _ctx)".text
  val prologue = Cons(sname |.| "* _self = kk_function_as(".text |.| sname |.| "*,_fself,_ctx);".text, loads)
                 ++ ["kk_drop_match(_self,{".text |+| hsep(dups) |+| "},{},_ctx);".text] ++ units ++ tokens
  emit-decl(vcat([struct-def, sig |+| block(prologue ++ body)]))
  val x = fresh("c")
  stmt-expr([sname |.| "*".text |+| x |+| "= kk_function_alloc_as(".text |.| sname |.| ",".text |.| num(scan) |.| ",_ctx);".text,
             x |.| "->_base.fun = kk_kkfun_ptr_box(&".text |.| fname |.| ",_ctx);".text]
            ++ fields.map(fn((i, _)) x |.| "->c".text |.| num(i) |+| "=".text |+| cap(i) |.| ";".text),
            "kt_box_from_block(&".text |.| x |.| "->_base._block,_ctx)".text)

fun lam-free(ps: list<(path,mode,vtype)>, e: vexpr): div set<path>
  fv-a(Lam(ps, VUnit, e))

// The parameters of a function or closure in C: the effect token has no representation (see
// "The effect token" in `syntax`), so it is left out, and the body declares it as a local.
fun erased(ps: list<(path,vtype)>): (list<(path,vtype)>, list<doc>)
  (ps.filter(fn((_, t)) !is-token(t)), ps.filter-map(fn((x, t)) if is-token(t) then Just(unit-local(x)) else Nothing))

// A local whose C representation is unit.
fun unit-local(x: path): doc
  "kk_unit_t".text |+| local-name(x) |+| "= kk_Unit;".text

// the arguments for the parameters of the types `ts` that C passes (`erased`)
fun passed(ts: list<vtype>, xs: list<a>): list<a>
  match xs
    Nil -> Nil
    Cons(x, rest) -> match ts
      Cons(t, ts') -> if is-token(t) then passed(ts', rest) else Cons(x, passed(ts', rest))
      Nil -> Cons(x, passed([], rest))

// An open constructor is a block of its tag string and its fields (`open-payload`), as Koka's.
fun gen-open-con(cx: gctx, c: name, tys: list<atype>, vs: list<vval>): gen doc
  val fields = open-con-fields(cx, c, tys)
  val t = open-payload(fields)
  val ct = ctype(t)
  val bt = block-type(ct)
  val args = vs.map(fn(v) gen-v(cx, v))
  val field-types = match t
    VProd(fs) -> fs.map(snd)
    _ -> []
  val payload = prod-from(t, zip(Cons("kk_box_dup(".text |.| c-name(open-tag-name(c)).text |.| ",_ctx)".text, args), field-types))
  val x = fresh("b")
  val y = fresh("p")
  stmt-expr([bt |.| "*".text |+| x |+| "= kk_block_alloc_as(".text |.| bt |.| ",".text |.| num(scan-of(ct)) |.| ",KK_TAG_OPEN,_ctx);".text,
             cty(ct) |+| y |+| "=".text |+| payload |.| ";".text] ++ store-from(ct, x, y),
            "kt_box_from_block(&".text |.| x |.| "->_block,_ctx)".text)

// the fields of an open constructor at type arguments
fun open-con-fields(cx: gctx, c: name, tys: list<atype>): gen list<vtype>
  match cx.env.sigs.lookup(c)
    Just(SigCon(_, _, n)) -> open-fields(cx.env, c, ACon(n, tys))
    _ -> q-fail("unknown open constructor " ++ c.show)

// expressions

type dest
  DReturn
  DAssign(target: doc)
  DDiscard

fun assign-to(dest: dest, e: doc): list<doc>
  match dest
    DReturn -> ["return".text |+| e |.| ";".text]
    DAssign(x) -> [x |+| "=".text |+| e |.| ";".text]
    DDiscard -> ["(void)(".text |.| e |.| ");".text]

fun bind-var(cx: gctx, x: path, t: ty): gctx
  cx(gamma = cx.gamma.set(x, t))

// Declare the C variable of a binder. A path is bound at most once in a scope (`check-types`).
fun declare(ctype: doc, x: path, e: doc): doc
  ctype |+| local-name(x) |+| "=".text |+| e |.| ";".text

fun gen-e(cx: gctx, dest: dest, expr: vexpr): gen list<doc>
  match expr
    Ret(v) ->
      val t = ty-of(cx, v)
      val _ = ctype(t)
      val e = gen-v(cx, v)
      assign-to(dest, e)
    _ ->
      if is-operation(expr) then
        val _ = ctype(infer-e(cx.env, cx.gamma, no-joins, expr))
        val e = gen-operation(cx, expr)
        assign-to(dest, e)
      else gen-e-form(cx, dest, expr)

fun gen-e-form(cx: gctx, dest: dest, expr: vexpr): gen list<doc>
  match expr
    Let(x, t, e1, e2) ->
      // a copy that a bound plug fills is bound with the plug (`copy-plug`)
      val fused = match (e1, e2)
        (CtxCopy, Let(y, ty, Plug(Var(x'), pv), e3)) | x' == x ->
          if fv-e(e3).member(x) then Nothing else Just(Let(y, ty, Let(x, t, e1, Plug(Var(x'), pv)), e3))
        _ -> Nothing
      match fused
        Just(e') -> gen-e(cx, dest, e')
        Nothing ->
          val s1 = gen-bound(cx, x, t, e1)
          // a shared cell stays shared once memoized
          val cx' = match e1
            Memoize(Var(c)) -> share-alias(cx, c, x)
            _ -> cx
          val s2 = gen-e(bind-var(cx', x, V(t)), dest, e2)
          s1 ++ s2
    // the tokens are units (`erased`)
    IfYielding(_, (k3, e3), (k2, e2)) ->
      val s3 = gen-e(bind-var(cx, k3, V(VToken)), dest, e3)
      val s2 = gen-e(bind-var(cx, k2, V(VToken)), dest, e2)
      [if-chain([("kk_yielding(_ctx)".text, Cons(unit-local(k3), s3))], Cons(unit-local(k2), s2))]
    Unreachable(Nothing) -> ["kt_unreachable();".text]
    Unreachable(Just(msg)) -> ["kt_unreachable_msg(".text |.| cstring(msg).fst.text |.| ");".text]
    Drop(x, e) ->
      if cx.shared.member(x) then
        // like Koka's C backend: a shared block only needs a decrement
        val t = ty-of-name(cx, x)
        val ve = local-name(x)
        val s = gen-e(cx, dest, e)
        val f = match pointer-shape(cx.env, t)
          Just(a) -> if shape-is-small(a) then "kk_block_decref_small" else "kk_block_decref"
          Nothing -> "kk_block_decref"
        Cons(f.text |.| "(kt_box_as_ptr(".text |.| ve |.| ",_ctx),_ctx);".text, s)
      else
        val t = ty-of-name(cx, x)
        val ve = local-name(x)
        val d = match t
          A(AScalar(r)) -> drop-scalar(r, ve)
          _ -> drop-doc(ct-of(t), ve)
        val s = gen-e(cx, dest, e)
        Cons(d, s)
    Free(r, e) ->
      val rt = ty-of-name(cx, r)
      val s = gen-e(cx, dest, e)
      val free = match rt
        V(VReuse(Full)) -> "kt_reuse_free(".text |.| local-name(r) |.| ",_ctx);".text
        _ -> drop-doc(CReuse, local-name(r))
      Cons(free, s)
    Dup(n, x, e) ->
      val t = ty-of-name(cx, x)
      val c = ct-of(t)
      val s = gen-e(cx, dest, e)
      Cons(dup-stmt(cx, n, x, t, c, local-name(x)), s)
    IsUnique(x, e1, e2) ->
      val t = infer-var(cx.gamma, x)
      val s1 = gen-e(cx(gamma = unique-gamma(cx.gamma, x)), dest, e1)
      val xe = local-name(x)
      val block-of = "kt_box_as_ptr(".text |.| xe |.| ",_ctx)".text
      val shared = match t
        V(VCell) -> cx.shared.add(x)
        V -> q-fail("uniqueness test of an unboxed value: " ++ x.show)
        A -> cx.shared.add(x)
      val test = "kk_block_is_unique(".text |.| block-of |.| ")".text
      // a unique cell is a credit, its block, under the same name in the first branch
      val s1' = match t
        V(VCell) ->
          val b = fresh("block")
          ["kk_reuse_t".text |+| b |+| "=".text |+| block-of |.| ";".text, block(Cons(declare("kk_reuse_t".text, x, b), s1))]
        _ -> s1
      val s2 = gen-e(cx(shared = shared), dest, e2)
      ["if kk_likely(".text |.| test |.| ")".text |+| block(s1') |+| "else".text |+| block(s2)]
    IfFull(r, e1, e2) ->
      val t = infer-var(cx.gamma, r)
      val full = match t
        V(VReuse(_, n, p)) -> V(VReuse(Full, n, p))
        _ -> q-fail("test of a non-credit: " ++ r.show)
      val s1 = gen-e(bind-var(cx, r, full), dest, e1)
      val s2 = gen-e(cx, dest, e2)
      ["if kk_likely(".text |.| local-name(r) |+| "!= kk_reuse_null)".text |+| block(s1) |+| "else".text |+| block(s2)]
    UnboxRu(v, e) -> gen-unbox-ru(cx, dest, v, e)
    CopyRu(z, r, e) -> gen-copy-ru(True, cx, dest, z, r, e)
    AllocRu(z, r, e) -> gen-copy-ru(False, cx, dest, z, r, e)
    Lock(z, e) -> gen-lock(cx, dest, z, e)
    Gen(_, e) -> gen-e(cx, dest, e)
    // a no-op, as `?` and tokens have no representation of their own
    CastEv(_, _, e) -> gen-e(cx, dest, e)
    // the token is a unit (`erased`), so the result of e has the layout of the result
    Total(k, e) -> Cons(unit-local(k), gen-e(bind-var(cx, k, V(VToken)), dest, e))
    Join(j, _, ps, e1, e2) -> gen-joins(cx, dest, [(j, ps, e1)], False, e2)
    // the bodies of recursive join points are a loop, which only sees the group itself
    JoinRec(_, ds, e) -> gen-joins(cx, dest, ds.map(fn(d) (d.name, d.params, d.body)), True, e)
    Jump(j, _, vs) ->
      val (lbl, xs, recursive) = match cx.joins.lookup(j)
        Just(p) -> p
        Nothing -> q-fail("jump to unknown join point " ++ j.show)
      val args = vs.map(fn(v) gen-v(cx, v))
      if recursive then
        val assigns = parallel-assign(xs, args)
        [block(assigns ++ ["goto".text |+| lbl |.| ";".text])]
      else zip(xs, args).map(fn(((x, _), a)) local-name(x) |+| "=".text |+| a |.| ";".text) ++ ["goto".text |+| lbl |.| ";".text]
    Call(f, tys, vs) -> gen-call(cx, dest, f, tys, vs)
    App(f, vs) ->
      val ft = ty-of-name(cx, f)
      val (ps, r) = match ft
        A(AFun(ps, r)) -> (ps.map(snd), r)
        _ -> q-fail("application of " ++ ft.ppr)
      val pcts = passed(ps, ps).map(fn(p) ctype(p))
      val rct = ctype(r)
      val args-named = zip(pcts, passed(ps, vs)).map(fn(cv) named-arg(cx, cv))
      val fx = fresh("fn")
      val call = "kk_function_call(".text |.| cty(rct) |.| ",(kk_function_t".text |.| hcat(pcts.map(fn(c) ", ".text |.| cty(c))) |.| ", kk_context_t*),".text
                 |.| fx |.| ",(".text |.| fx |.| hcat(args-named.map(fn((_, a)) ", ".text |.| a)) |.| ", _ctx),_ctx)".text
      [block(args-named.flatmap(fst) ++ Cons("kk_function_t".text |+| fx |+| "= kk_datatype_unbox(".text |.| local-name(f) |.| ");".text, assign-to(dest, call)))]
    Proj(v, i, x, e) -> gen-projection(cx, dest, v, i, x, e)
    // the value is bound before the test, which only a niche needs (`niche`): a full value, or
    // one that admits null, takes the value branch
    IsNull(v, n, (x, e)) ->
      val t = match ty-of(cx, v)
        VOrNull(t) -> t
        _ -> mismatch("is-null")
      val c = ctype(t)
      val ve = gen-v(cx, v)
      val s2 = gen-e(bind-var(cx, x, V(t)), dest, e)
      val test = match t
        VOrNull -> Nothing
        _ -> match niche(c)
          Just(nn) -> Just((null-test(nn, local-name(x)), gen-e(cx, dest, n)))
          Nothing -> Nothing
      Cons(declare(cty(c), x, ve), match test { Nothing -> s2; Just((cond, s3)) -> [if-chain([("kk_unlikely(".text |.| cond |.| ")".text, s3)], s2)] })
    Unpack(v, tvs, x, e) ->
      val (bs, body) = match ty-of(cx, v)
        VExists(bs, body) -> (bs, body)
        _ -> mismatch("unpack")
      val t = inst(bs, tvs.map(AVar), body)
      val ve = gen-v(cx, v)
      gen-read(cx, dest, x, t, ve, e)
    Deref(v, x, e) ->
      val a = match ty-of(cx, v)
        VPtr(a) -> a
        _ -> mismatch("deref")
      val ve = gen-v(cx, v)
      gen-alias(share-val-alias(cx, v, x), dest, ve, x, A(a), e)
    LetCast(v, b, x, e) ->
      val ve = gen-v(cx, v)
      gen-read(share-val-alias(cx, v, x), dest, x, VPtr(b), ve, e)
    // every global is persistent or static (`kk_box_mark_persistent`)
    LetGlob(x, g, ts, e) ->
      val t = glob-type(cx.env, g, ts)
      val ge = gen-glob(g)
      gen-read(cx, dest, x, t, ge, e)
    Unroll(v, x, e) ->
      val t = match ty-of-name(cx, v)
        A(t) -> t
        _ -> mismatch("unroll")
      val a = data-body(cx.env, t)
      gen-alias(share-alias(cx, v, x), dest, local-name(v), x, A(a), e)
    Unbox(v, x, e) -> gen-unbox(cx, dest, v, x, e)
    Unscalar(v, x, e) -> gen-unscalar(cx, dest, v, x, e)
    _ -> match conjunction(expr)
      Just((tests, failure)) -> gen-conjunction(cx, dest, tests, failure)
      Nothing -> gen-e-case(cx, dest, expr)

fun gen-e-case(cx: gctx, dest: dest, expr: vexpr): gen list<doc>
  match expr
    SplitA -> q-fail("a split is a conjunction")
    // kklib's test needs the strict alternatives before the thunks, and only strict
    // alternatives are immediate
    IfWhnf(v, (x, e1), (y, e2)) ->
      val t = ty-of-name(cx, v)
      val (ts, ss, tl, ls) = match alt-types(cx.env, t, expr)
        [[A(ASum(ss))], [A(ASum(ls))]] -> (A(ASum(ss)), ss, A(ASum(ls)), ls)
        _ -> mismatch("if-whnf")
      val ve = local-name(v)
      val immediate = ss.any(fn((_, a)) match a { AUnit -> True; _ -> False })
      val first-thunk = ls.map(fst).foldl(ls.head.map(fst).default(0), min)
      val last-strict = ss.map(fst).foldl(ss.head.map(fst).default(0), max)
      val test = (if immediate then "kk_datatype_is_whnf" else "kk_datatype_ptr_is_whnf").text
                 |.| "(kk_datatype_unbox(".text |.| ve |.| "),".text |.| num(kk-tag(first-thunk)) |.| ",_ctx)".text
      if last-strict > first-thunk then
        q-fail("the strict alternatives of a lazy sum must come before its thunks: " ++ v.show)
      val s1 = gen-sum-branch(cx, dest, v, x, ts, e1)
      val s2 = gen-sum-branch(cx, dest, v, y, tl, e2)
      [if-chain([("kk_likely(".text |.| test |.| ")".text, s1)], s2)]
    CaseA(v, alts, def) ->
      val t = ty-of-name(cx, v)
      val tss = alt-types(cx.env, t, expr)
      val ve = local-name(v)
      val brs = zip(alts, tss).map fn(((i, x, e), ts))
        val ti = match ts
          [ti] -> ti
          _ -> mismatch("case-a")
        val body = gen-sum-branch(cx, dest, v, x, ti, e)
        ([kk-tag(i)], body)
      val fallback = match (def, tss.drop(alts.length))
        (Just((x, e)), [[td]]) -> Just(gen-sum-branch(cx, dest, v, x, td, e))
        _ -> Nothing
      val tg = fresh("t")
      // Match owns partitioning. A single alternative needs no test; two
      // are a conjunction.
      match (brs, fallback)
        ([(_, body)], Nothing) -> [block(body)]
        _ -> [block([tag-decl(t, tg, ve), switch-cases(tg, brs, fallback)])]
    // a variable is a local, another value is copied into one
    CaseV(v, alts) ->
      val t = ty-of(cx, v)
      val ts = match t
        VSum(ts) -> ts
        _ -> mismatch("case-v")
      val c = ctype(t)
      val ve = gen-v(cx, v)
      val (decls, z) = match v
        Var -> ([], ve)
        _ ->
          val w = fresh("w")
          ([cty(c) |+| w |+| "=".text |+| ve |.| ";".text], w)
      val brs = alts.map fn((i, x, e))
        val ti = match ts[i]
          Just((_, ti)) -> ti
          Nothing -> mismatch("case-v alternative")
        val cti = ctype(ti)
        val payload = match c
          CSum(alts') | alts'[i].map(is-just).default(False) -> z |.| "._cons.".text |.| alt-member(alts', i).text
          _ -> "kk_Unit".text
        val body = gen-e(bind-var(cx, x, V(ti)), dest, e)
        ([i], Cons(declare(cty(cti), x, payload), body))
      val tag = match c
        CEnum -> z
        _ -> "kk_smallint_from_integer(".text |.| z |.| "._tag) - 1".text
      val dispatch = match brs
        [(_, body)] -> body
        [([i], first), (_, second)] -> [if-chain([("(".text |.| tag |.| ") ==".text |+| num(i), first)], second)]
        _ -> [switch-cases(tag, brs, Just(["kt_unreachable();".text]))]
      [block(decls ++ dispatch)]
    CaseLit(v, alts, def) ->
      val _ = ty-of(cx, v)
      val ve = gen-v(cx, v)
      val brs = alts.map fn((l, e))
        val s = gen-e(cx, dest, e)
        (lit-test(ve, l), s)
      val sd = gen-e(cx, dest, def)
      [if-chain(brs, sd)]
    Append -> q-fail("an operation")
    Plug -> q-fail("an operation")
    CtxCopy -> q-fail("an operation")
    Memoize -> q-fail("an operation")
    CaseOpen(v, alts, def) ->
      val ve = local-name(v)
      val brs = alts.map fn((c, xs, e))
        val tys = open-type-args(cx, v)
        val fields = open-con-fields(cx, c, tys)
        val t = open-payload(fields)
        val payload = unbox-block(t, ve)
        var start := 1
        val decls = zip(xs, fields).map fn((x, f))
          val fct = ctype(f)
          val e' = proj-leaves(t, payload, start, f)
          start := start + leaves(f).length
          declare(cty(fct), x, e')
        val s = gen-e(zip(xs, fields).foldl(cx, fn(cx', (x, f)) bind-var(cx', x, V(f))), dest, e)
        val tag = c-name(open-tag-name(c)).text
        ("kt_open_is(".text |.| ve |.| ",kt_pun(kk_string_t,".text |.| tag |.| "),_ctx)".text, decls ++ s)
      val sd = gen-e(cx, dest, def)
      [if-chain(brs, sd)]
    _ -> q-fail("unexpected expression: " ++ expr.ppr)

// join points: the parameters are declared before the scope, and each body follows it under
// its label; the bodies of recursive join points only see their group
fun gen-joins(cx: gctx, dest: dest, js: list<(name,list<(path,mode,vtype)>,vexpr)>, recursive: bool, e: vexpr): gen list<doc>
  val lbls = js.map(fn(_) fresh("join"))
  val decls = js.flatmap fn((_, ps, _))
    ps.map fn((x, _, t))
      val c = ctype(t)
      cty(c) |+| local-name(x) |.| ";".text
  val points = map/from-list(zip(js, lbls).map(fn(((j, ps, _), lbl)) (j, (lbl, ps.map(fn((x, _, t)) (x, t)), recursive))))
  val inner = if recursive then points else cx.joins
  val s = gen-e(cx(joins = points.union(cx.joins)), dest, e)
  val bodies = zip(js, lbls).map fn(((_, ps, e1), lbl))
    val s1 = gen-e(ps.foldl(cx(joins = inner), fn(c, (x, _, t)) bind-var(c, x, V(t))), dest, e1)
    [lbl |.| ":".text |+| block(s1)]
  val end = lbls.head.default(pprint/empty) |.| "_end".text
  val (skip, finish) = match dest
    DReturn -> ([], [])
    _ -> (["goto".text |+| end |.| ";".text], [end |.| ": ;".text])
  [block(decls ++ s ++ skip ++ intercalate(bodies, skip) ++ finish)]

fun intercalate(xss: list<list<a>>, sep: list<a>): list<a>
  match xss
    Nil -> Nil
    Cons(xs, Nil) -> xs
    Cons(xs, rest) -> xs ++ sep ++ intercalate(rest, sep)

// declare the binder of a `let` and assign it the value of the bound expression
fun gen-bound(cx: gctx, x: path, t: vtype, e: vexpr): gen list<doc>
  val c = ctype(t)
  val s = gen-e(cx, DAssign(local-name(x)), e)
  // the binders of `e` are out of scope in the body, and a path may be bound in both
  val assign = match e
    Ret -> s
    _ -> if is-operation(e) then s else [block(s)]
  Cons(cty(c) |+| local-name(x) |.| ";".text, assign)

// A partition binder is an alias with a different static sum and tag origin.
fun gen-sum-branch(cx: gctx, dest: dest, v: path, x: path, t: ty, e: vexpr): gen list<doc>
  val body = gen-e(bind-var(cx, x, t), dest, e)
  Cons(declare("kk_box_t".text, x, local-name(v)), body)

// Read the tag of a boxed sum; when every alternative is a heap block, the
// tag is in the block header and needs no pointer test.
fun tag-decl(t: ty, tg: doc, ve: doc): doc
  "kk_tag_t".text |+| tg |+| "=".text |+| tag-read(t, ve) |.| ";".text

fun tag-read(t: ty, ve: doc): doc
  val f = match t
    A(a) | shape-is-heap(a).default(False) -> "kt_heap_tag"
    _ -> "kt_tag"
  f.text |.| "(".text |.| ve |.| ",_ctx)".text

// Consecutive tests with one failure (`failing-to`) form one condition, like a pattern
// level in Koka's C backend, so that the C compiler evaluates them together: with
// separate branches it sinks the loads of later operands behind earlier tests. The
// operands are in scope before the first test. A single test is a conjunction of one;
// the failure keeps the binder of its first test.
fun conjunction(expr: vexpr): div maybe<(list<test-side>,(path,vexpr))>
  val unused = Unreachable(Nothing, VUnit)
  // the payload of a sum value is read twice
  fun combinable(s: test-side): bool
    match s.test
      CaseV(v, _) -> match v { Var -> True; _ -> False }
      _ -> True
  fun more(failure: vexpr, xs: list<path>, e: vexpr): div list<test-side>
    match failing-to(failure, e)
      Just(s) | combinable(s) ->
        val captured = fv-e((s.rebuild)(unused, unused)).list.any(fn(u) xs.any(fn(x) u.within(x)))
        if captured then [] else Cons(s, more(failure, Cons(s.taken.fst, xs), s.taken.snd))
      _ -> []
  val cands = test-sides(expr).filter(combinable).map(fn(s) (Cons(s, more(s.other.snd, [s.taken.fst], s.taken.snd)), s.other))
  // the longest, the first of equally long ones (a stable sort on the length, descending)
  cands.foldl(Nothing, fn(best, c) match best { Just(b) | b.fst.length >= c.fst.length -> best; _ -> Just(c) })

fun gen-conjunction(cx: gctx, dest: dest, sides: list<test-side>, (_, failure): (path,vexpr)): gen list<doc>
  val tests = sides.map(fn(s) two-way(cx, s.test))
  val chosen = zip(sides, tests).map(fn((s, (c, a, b))) if s.first then (c, a) else ("!(".text |.| c |.| ")".text, b))
  val other = match (sides, tests)
    (Cons(s, _), Cons((_, a, b), _)) -> if s.first then b else a
    _ -> impossible("compiler/backend/typed/cgen/cgen/gen-conjunction: no test")
  val cond = match chosen
    [(c, _)] -> c
    _ -> hcat(punctuate(chosen.map(fn((c, _)) "(".text |.| c |.| ")".text), " && ".text))
  val last-chosen = match sides.last
    Just(s) -> s.taken.snd
    Nothing -> impossible("compiler/backend/typed/cgen/cgen/gen-conjunction: no test")
  val yes = gen-e(chosen.map(snd).foldl(cx, fn(c, (x, t, _)) bind-var(c, x, t)), dest, last-chosen)
  val (ox, ot, odecl) = other
  val no = gen-e(bind-var(cx, ox, ot), dest, failure)
  [if-chain([(cond, chosen.map(fn((_, (_, _, d))) d) ++ yes)], Cons(odecl, no))]

// The condition of the first alternative of a test with two alternatives, and the binder
// of each alternative with its type and declaration.
fun two-way(cx: gctx, expr: vexpr): gen (doc,(path,ty,doc),(path,ty,doc))
  fun side(v: path, x: path, t: ty): (path,ty,doc)
    (x, t, declare("kk_box_t".text, x, local-name(v)))
  // an immediate constructor is compared with its encoding, as by Koka's C backend
  fun tagged(v: path, i: int, x: path, y: path): gen (doc,(path,ty,doc),(path,ty,doc))
    val t = ty-of-name(cx, v)
    val (ti, to) = match alt-types(cx.env, t, expr)
      [[ti], [to]] -> (ti, to)
      _ -> mismatch("two-way")
    val ve = local-name(v)
    val test = match ti
      A(AUnit) -> singleton-test(ve, i)
      _ -> tag-read(t, ve) |+| "==".text |+| num(kk-tag(i))
    (test, side(v, x, ti), side(v, y, to))
  match expr
    SplitA(v, k, (x, _), (y, _)) ->
      val t = ty-of-name(cx, v)
      val (tl, ls, tr, rs) = match alt-types(cx.env, t, expr)
        [[A(ls)], [A(rs)]] -> (A(ls), ls, A(rs), rs)
        _ -> mismatch("two-way split")
      val ve = local-name(v)
      (pointer-test(ve, ls, rs).default(tag-read(t, ve) |+| "<".text |+| num(kk-tag(k))), side(v, x, tl), side(v, y, tr))
    CaseA(v, [(i, x, _)], Just((y, _))) -> tagged(v, i, x, y)
    CaseA(v, [(i, x, _), (_, y, _)], Nothing) -> tagged(v, i, x, y)
    CaseV(v, [(i, x, _), (j, y, _)]) | (match v { Var -> True; _ -> False }) ->
      val t = ty-of(cx, v)
      val ts = match t
        VSum(ts) -> ts
        _ -> mismatch("two-way case")
      val c = ctype(t)
      val z = gen-v(cx, v)
      val tag = match c
        CEnum -> z
        _ -> "kk_smallint_from_integer(".text |.| z |.| "._tag) - 1".text
      fun payload(k: int): doc
        match c
          CSum(alts) | alts[k].map(is-just).default(False) -> z |.| "._cons.".text |.| alt-member(alts, k).text
          _ -> "kk_Unit".text
      fun binder(k: int, w: path): gen (path,ty,doc)
        val tk = match ts[k]
          Just((_, tk)) -> tk
          Nothing -> mismatch("two-way alternative")
        val ctk = ctype(tk)
        (w, V(tk), declare(cty(ctk), w, payload(k)))
      val a = binder(i, x)
      val b = binder(j, y)
      ("(".text |.| tag |.| ") ==".text |+| num(i), a, b)
    _ -> q-fail("twoWay: not a test with two alternatives")

// The final arm of an exhaustive boxed case is the default, so that the switch
// needs no unreachable case (without emitting its body twice).
fun switch-cases(tag: doc, brs: list<(list<int>,list<doc>)>, def: maybe<list<doc>>): doc
  fun branch(labels: list<doc>, body: list<doc>): doc
    hsep(labels) |+| block(body ++ ["break;".text])
  val n = brs.length
  val arms = zip(list(0, n - 1), brs).map fn((i, (tags, body)))
    val last-default = match def
      Nothing | i == n - 1 -> ["default:".text]
      _ -> []
    branch(tags.map(fn(t) "case".text |+| num(t) |.| ":".text) ++ last-default, body)
  val default-arm = match def
    Just(body) -> [branch(["default:".text], body)]
    Nothing -> []
  "switch (".text |.| tag |.| ")".text |+| block(arms ++ default-arm)

// the tests in order, each with its branch, and the final `else` branch
fun if-chain(tests: list<(doc,list<doc>)>, other: list<doc>): doc
  match tests
    Nil -> block(other)
    Cons((test, s), rest) -> "if (".text |.| test |.| ")".text |+| block(s) |+| "else".text |+| if-chain(rest, other)

fun lit-test(ve: doc, l: lit): doc
  match l
    LitSmallInt -> impossible("compiler/backend/typed/cgen/cgen/lit-test: a case on an int* (only raw types)")
    LitInt(t, i) -> "(".text |.| ve |+| "==".text |+| raw-lit(t, i) |.| ")".text
    LitChar(c) -> "(".text |.| ve |+| "==".text |+| num(c.int) |.| ")".text
    LitFloat(d) -> "(".text |.| ve |+| "==".text |+| hfloat(d).text |.| ")".text

fun open-type-args(cx: gctx, v: path): gen list<atype>
  match ty-of-name(cx, v)
    A(ACon(_, args)) -> args
    _ -> []

// calls

fun gen-call(cx: gctx, dest: dest, f: name, tys: list<atype>, vs: list<vval>): gen list<doc>
  match cx.env.externs.lookup(f)
    Just(ext) -> gen-extern(cx, dest, f, tys, vs, ext)
    Nothing ->
      val (ps, r) = call-sig(cx, f, tys)
      val _ = ctype(r)
      val args = passed(ps, vs).map(fn(v) gen-v(cx, v))
      assign-to(dest, c-name(f).text |.| "(".text |.| hcat(args.map(fn(a) a |.| ", ".text)) |.| "_ctx)".text)

// An argument of an indirect call is evaluated into a local before the call: `kk_function_call`
// loads the target first, which C compilers would otherwise keep live across the evaluation
// of the argument (an allocation, say). Names and constants are passed as they are.
fun named-arg(cx: gctx, (c, v): (ct, vval)): gen (list<doc>, doc)
  fun is-immediate(w: vval): bool
    match w
      Var -> True
      UnitV -> True
      Lit -> True
      NoReuse -> True
      Null -> True
      Hole -> True
      TyApp(u, _) -> is-immediate(u)
      Up(u) -> is-immediate(u)
      Some(u) -> is-immediate(u)
      Pack(_, _, u) -> is-immediate(u)
      _ -> False
  val e = gen-v(cx, v)
  if is-immediate(v) then ([], e)
  else
    val a = fresh("a")
    ([cty(c) |+| a |+| "=".text |+| e |.| ";".text], a)

// assign the arguments to the parameters through temporaries, as they may read the parameters
fun parallel-assign(params: list<(path,vtype)>, args: list<doc>): gen list<doc>
  val tmps = args.map(fn(_) fresh("a"))
  val pcts = params.map(fn((_, t)) ctype(t))
  zip(tmps, zip(args, pcts)).map(fn((t, (a, c))) cty(c) |+| t |+| "=".text |+| a |.| ";".text)
  ++ zip(params, tmps).map(fn(((p, _), t)) local-name(p) |+| "=".text |+| t |.| ";".text)

fun call-sig(cx: gctx, f: name, tys: list<atype>): gen (list<vtype>, vtype)
  match cx.env.sigs.lookup(f)
    Just(SigFun(tvs, ps, _, r, _)) -> (ps.map(fn((_, p)) inst(tvs, tys, p)), inst(tvs, tys, r))
    _ -> q-fail("unknown function " ++ f.show)

fun gen-extern(cx: gctx, dest: dest, f: name, tys: list<atype>, vs: list<vval>, ext: extern-def): gen list<doc>
  val (ps0, r0) = call-sig(cx, f, tys)
  // the token has no representation, so a result `W ⊗ KCtx` is a `W` in C
  val ps = passed(ps0, ps0)
  val r = un-token(r0).default(r0)
  val rct = ctype(r)
  val kps = ext.params.map(snd) ++ replicate(KBox, ps.length)
  val args = zip(passed(ps0, vs), zip(ps, kps)).map fn((v, (p, kp)))
    val e = gen-v(cx, v)
    val c = ctype(p)
    val kt = extern-c-type(f, kp, p)
    (to-koka(c, kt, e), kt)
  val fmt = ext.format
  val idents = c-idents(fmt)
  val args-named = zip(ext.params.map(fn((n, _)) n.show), args).filter(fn((n, _)) idents.any(fn(i) i == n))
  val bindings = args-named.map(fn((n, (a, kt))) kt.text |+| n.text |+| "=".text |+| a |.| ";".text)
  val body = subst-format(fmt, args.map(fst))
  // A multiline template ends with the result expression. Keep its raw
  // newlines intact inside the block for C backslash continuations.
  val call = if fmt.list.any(fn(ch) ch == '\n') then stmt-expr(bindings, body)
             elif is-comment(fmt) then pprint/empty
             elif bindings.is-nil then body
             else stmt-expr(bindings, body)
  match r
    VUnit | is-empty-doc(call) -> assign-to(dest, "kk_Unit".text)
    VUnit -> Cons("(void)(".text |.| call |.| ");".text, assign-to(dest, "kk_Unit".text))
    _ -> assign-to(dest, from-koka(extern-c-type(f, ext.result, r), rct, call))

// definitions

fun gen-def(env: env, cenv: cenv, d: def): gen (doc, doc, doc)
  match d
    DefFun(f, _, args, _, res, body) ->
      val (cps, tokens) = erased(args.map(fn((x, _, t)) (x, t)))
      val pcts = cps.map(fn((_, t)) ctype(t))
      val rct = ctype(res)
      val g = map/from-list(args.map(fn((x, _, t)) (x, V(t))))
      val cx = Gctx(env, cenv, g, map/empty(), set/empty())
      val ss = gen-e(cx, DReturn, body)
      val sig = cty(rct) |+| c-name(f).text |.| "(".text |.| hcat(zip(cps, pcts).map(fn(((x, _), c)) cty(c) |+| local-name(x) |.| ", ".text)) |.| "kk_context_t* _ctx)".text
      (sig |.| ";".text, sig |+| block(tokens ++ ss), pprint/empty)
    DefVal(x, _, ini, t, body) ->
      val c = ctype(t)
      val cx = Gctx(env, cenv, map/empty(), map/empty(), set/empty())
      val ss = gen-e(cx, DReturn, body)
      val n = c-name(x).text
      val initf = "static".text |+| cty(c) |+| n |.| "_init(kk_context_t* _ctx)".text |+| block(ss)
      match ini
        AtLoad -> ("extern".text |+| cty(c) |+| n |.| ";".text, vcat([cty(c) |+| n |.| ";".text, initf]),
                   vcat(Cons(n |+| "=".text |+| n |.| "_init(_ctx);".text, box-fields(c, c-name(x)).map(persist))))
        OnDemand | c == CBox -> (pprint/empty, initf, pprint/empty)
        OnDemand -> q-fail("a value initialised on demand that is not a pointer")

// Marks a box of a global persistent, as it is never dropped: dups of globals are not counted.
// Any thread can read a global, so it is then marked thread-shared, as a value initialised on
// demand is (`once-helpers`): persistence is shallow, and its children would otherwise keep
// counts that threads update without synchronisation, so one could see a shared child as unique.
fun persist(e: string): doc
  ("kk_box_mark_persistent(" ++ e ++ ",_ctx); kk_box_mark_shared(" ++ e ++ ",_ctx);").text

// The read of a value initialised on demand: initialises it at its first read (`once-helpers`).
fun once-read(x: name): doc
  val n = c-name(x)
  ("kt_once(&" ++ n ++ ", &" ++ n ++ "_init, _ctx)").text

// The once-cell of a value initialised on demand and the prototype of its initialisation,
// before all definitions of the C file
fun once-decl(x: name): doc
  val n = c-name(x).text
  "static kt_once_t".text |+| n |.| ";".text |+| "static kk_box_t".text |+| n |.| "_init(kk_context_t* _ctx);".text

// The once-cells of the values initialised on demand, for a C file that has any: `state` is 0
// before, 1 during and 2 after the initialisation, which the first reader does. As the value
// can then be read by any thread, it is marked as thread-shared; first as persistent, so that the
// marking keeps it persistent and marks its children.
val once-helpers: doc = vcat(
  [ "typedef struct kt_once_s { kk_box_t value; _Atomic(int32_t) state; } kt_once_t;",
    "static kk_decl_noinline kk_box_t kt_once_cold(kt_once_t* once, kk_box_t (*init)(kk_context_t*), kk_context_t* _ctx) {",
    "  int32_t expected = 0;",
    "  if (kk_atomic_cas_strong_acq_rel(&once->state, &expected, 1)) {",
    "    kk_box_t value = init(_ctx);",
    "    kk_box_mark_persistent(value, _ctx);",
    "    kk_box_mark_shared(value, _ctx);",
    "    once->value = value;",
    "    kk_atomic_store_release(&once->state, 2);",
    "  }",
    "  else {",
    "    while (kk_atomic_load_acquire(&once->state) != 2) { kk_atomic_yield(); }",
    "  }",
    "  return once->value;",
    "}",
    "static inline kk_box_t kt_once(kt_once_t* once, kk_box_t (*init)(kk_context_t*), kk_context_t* _ctx) {",
    "  if kk_likely(kk_atomic_load_acquire(&once->state) == 2) return once->value;",
    "  return kt_once_cold(once, init, _ctx);",
    "}" ].map(text))

// wrappers for top-level functions used as values
fun gen-wrapper(env: env, cenv: cenv, f: name): gen (doc, doc)
  match env.sigs.lookup(f)
    Just(SigFun(tvs, ps, _, r, _)) ->
      val xs = list(0, ps.length - 1).map(fn(i) root(new-hidden-name("p" ++ i.show)))
      val (cps, tokens) = erased(zip(xs, ps).map(fn((x, (_, t))) (x, t)))
      val pcts = cps.map(fn((_, t)) ctype(t))
      val rct = ctype(r)
      val cx = Gctx(env, cenv, map/from-list(zip(xs, ps).map(fn((x, (_, t))) (x, V(t)))), map/empty(), set/empty())
      val body = gen-call(cx, DReturn, f, tvs.map(AVar), xs.map(Var))
      val sig = "static".text |+| cty(rct) |+| c-name(f).text |.| "_fun(kk_function_t _fself".text
                |.| hcat(zip(cps, pcts).map(fn(((x, _), c)) ", ".text |.| cty(c) |+| local-name(x))) |.| ", kk_context_t* _ctx)".text
      (sig |.| ";".text, sig |+| block(Cons("kk_function_static_drop(_fself,_ctx);".text, tokens) ++ body))
    _ -> q-fail("wrapper for unknown function " ++ f.show)

// static ground values

/* A ground value (`lidar/ground`) is static data: blocks with a stuck reference count
  (`KK_HEADER_STATIC`), which kklib never counts or frees, and strings that are valid UTF-8 as
  normal bytes blocks.
  A block pointer is its address (the typed C assumes uncompressed pointers, as its layouts do).
  Top-level functions as values stay initialised, as their static blocks are filled on first
  use (`kk_define_static_function`).
*/

// what the leaves of a ground value are made of: its locals and the ground globals written so
// far (as C constants, one per leaf), the types of its locals, and the prefix of its block names
struct sctx
  env: env
  locals: map<path,list<doc>>
  gamma: gamma
  globals: name-map<list<doc>>
  base: string

// The initialisers of the ground values of a program that can be written statically; their
// blocks go to the declarations of the C file. A value that cannot be written, or that refers
// to one that cannot, is initialised as before (its generation steps are undone).
fun static-values(prog: program): gen name-map<doc>
  val env = env-of(prog)
  val grounds = ground-values(fn(_) False, prog)
  val types : name-map<vtype> = map/from-list(prog.defs.filter-map(fn(d) match d { DefVal(x, _, _, t) -> Just((x, t)); _ -> Nothing }))
  fun one((inits, globals, blocks): (name-map<doc>, name-map<list<doc>>, list<doc>), x: name): gen (name-map<doc>, name-map<list<doc>>, list<doc>)
    val st0 : gstate = get()
    match (types.lookup(x), grounds.lookup(x))
      (Just(t), Just(gr)) ->
        match run-q({ static-value(Sctx(env, map/empty(), map/empty(), globals, c-name(x)), t, gr, blocks) })
          Right((ini, ls, blocks')) -> (inits.set(x, ini), globals.set(x, ls), blocks')
          Left ->
            put(st0)
            (inits, globals, blocks)
      _ -> (inits, globals, blocks)
  val (inits, _, blocks) = ground-order(grounds).foldl((map/empty(), map/empty(), []), one)
  if !blocks.is-nil then emit-decl(vcat(blocks.reverse))
  inits

// the initialiser and the leaves of a ground value of type t, and the blocks written so far
// (last first) with its own
fun static-value(sc0: sctx, t: vtype, gr: ground, blocks0: list<doc>): gen (doc, list<doc>, list<doc>)
  fun binding(sc: sctx, blocks: list<doc>, b: ground-bind): gen (list<doc>, list<doc>)
    match b
      GValue(v) -> static-leaves(sc, blocks, v)
      GCall(f) -> q-fail("cannot fold " ++ f.show)
      GGlob(g) -> match sc.globals.lookup(g)
        Just(ls) -> (ls, blocks)
        Nothing -> q-fail("not static: " ++ g.show)
  fun bind((sc, blocks): (sctx, list<doc>), (x, tx, b): (path, vtype, ground-bind)): gen (sctx, list<doc>)
    val (ls, blocks') = binding(sc, blocks, b)
    (sc(locals = sc.locals.set(x, ls), gamma = sc.gamma.set(x, V(tx))), blocks')
  val (sc, blocks) = gr.binds.foldl((sc0, blocks0), bind)
  val (ls, blocks') = binding(sc, blocks, gr.result)
  val c = ctype(t)
  val ini = static-init(c, ls)
  (ini, ls, blocks')

// the C constants of the leaves of a ground value, and the blocks written so far with its own
fun static-leaves(sc: sctx, blocks: list<doc>, value: vval): gen (list<doc>, list<doc>)
  fun valid-char(c: char): bool
    c.int != 0 && (c.int < 0xD800 || c.int > 0xDFFF)
  // a new static block of a C type with an initialiser, and the member that is its `kk_block_t`
  fun new-block(decl: doc, ini: doc, member: string): (list<doc>, list<doc>)
    val n = (sc.base ++ "_value_" ++ blocks.length.show).text
    (["((kk_intb_t)&".text |.| n |.| member.text |.| ")".text], Cons("static".text |+| decl |+| n |+| "=".text |+| ini |.| ";".text, blocks))
  match value
    Var(x) -> match sc.locals.lookup(x)
      Just(ls) -> (ls, blocks)
      Nothing -> q-fail("not static: " ++ value.ppr)
    UnitV -> ([], blocks)
    Lit(LitSmallInt(i)) -> (["((kk_intb_t)".text |.| num(4 * i + 1) |.| ")".text], blocks)   // `kk_integer_from_small`
    Lit(LitInt(t, i)) -> ([raw-lit(t, i)], blocks)
    Lit(LitChar(c)) -> (["((kk_char_t)".text |.| num(c.int) |.| ")".text], blocks)
    Ptr(_, a) -> match a
      Constant(ConstString(s)) | s.is-empty -> (["kk_datatype_tag_init(1)".text], blocks)    // `kk_string_empty`
      // as `kk_string_alloc_from_utf8n` leaves it, which converts invalid UTF-8 (a NUL is `C0 80`)
      Constant(ConstString(s)) | s.list.all(valid-char) ->
        val (cstr, clen) = cstring(s)
        new-block("struct { struct kk_bytes_s _base; kk_ssize_t length; uint8_t buf[".text |.| num(clen + 1) |.| "]; }".text,
                  "{ { { KK_HEADER_STATIC(0,KK_TAG_STRING) } },".text |+| num(clen) |.| ",".text |+| cstr.text |+| "}".text, "._base._block")
      _ -> static-box(sc, blocks, 0, a)
    Inj(i, t, UnitV) | is-enum(t) -> ([num(i)], blocks)
    Tuple(vs) -> vs.foldl(([], blocks), fn((ls, bs), v) { val (ls', bs') = static-leaves(sc, bs, v); (ls ++ ls', bs') })
    TyApp(v, _) -> static-leaves(sc, blocks, v)
    Up(v) -> static-leaves(sc, blocks, v)
    Some(v) -> static-leaves(sc, blocks, v)
    Pack(_, _, v) -> static-leaves(sc, blocks, v)
    _ -> q-fail("not a static value: " ++ value.ppr)

// a pointer to a block or a singleton, with the index of the alternative that it is an injection into
fun static-box(sc: sctx, blocks: list<doc>, tag: int, value: aval): gen (list<doc>, list<doc>)
  match value
    UnitA -> (["kk_datatype_tag_init(".text |.| num(kk-tag(tag)) |.| ")".text], blocks)   // `kk_datatype_from_tag`
    Roll(_, v) -> static-box(sc, blocks, tag, v)
    InjA(i, _, v) -> static-box(sc, blocks, i, v)
    InjLazy(_, _, v) -> static-box(sc, blocks, tag, v)
    Box(v) ->
      val t = infer-v(sc.env, sc.gamma, v)
      val c = ctype(t)
      val bt = block-type(c)
      val (ls, blocks') = static-leaves(sc, blocks, v)
      val payload = if c == CUnit then [] else [static-init(c, ls)]
      val n = (sc.base ++ "_value_" ++ blocks'.length.show).text
      val header = "{ KK_HEADER_STATIC(".text |.| num(scan-of(c)) |.| ",".text |.| num(kk-tag(tag)) |.| ") }".text
      (["((kk_intb_t)&".text |.| n |.| "._block)".text],
       Cons("static".text |+| bt |+| n |+| "= {".text |+| hcat(punctuate(Cons(header, payload), ", ".text)) |+| "};".text, blocks'))
    _ -> q-fail("not a static block: " ++ value.ppr)

// the initialiser of a value of a C type from the C constants of its leaves
fun static-init(c: ct, ls: list<doc>): gen doc
  fun leaf(f: ct, l: doc): doc
    match f
      CBox -> "{".text |+| l |+| "}".text
      _ -> l
  fun is-leaf(f: ct): bool
    match f
      CBox -> True
      CPrim -> True
      CEnum -> True
      _ -> False
  match (c, ls)
    (CProd(fs), _) | fs.length == ls.length ->
      "{".text |+| hcat(punctuate(fs.map(fn((i, f)) ".".text |.| "f".text |.| num(i) |+| "=".text |+| leaf(f, ls[i].default(pprint/empty))), ", ".text)) |+| "}".text
    (CUnit, Nil) -> "kk_Unit".text
    (_, [l]) | is-leaf(c) -> leaf(c, l)
    _ -> q-fail("a static value of this C type")

// modules

fun def-type(d: def): vtype
  match d
    DefVal(vtype = t) -> t
    DefFun(res = r) -> r

// The header and the C source of a module, and the errors of the definitions that could not be
// generated.
pub fun cgen-module(cenv: cenv, prog: program): div (string, string, list<string>)
  val env = env-of(prog)
  fun is-inline(d: def): bool
    match d
      DefFun(inl = InlineAlways) -> True
      _ -> False
  // (prototype, definition in the header, definition in the C file, initialization)
  fun gen-def-e(statics: name-map<doc>, d: def): gen either<string,(doc,doc,doc,doc)>
    match statics.lookup(d.name)
      Just(ini) ->
        val c = ctype(def-type(d))
        val n = cty(c) |+| c-name(d.name).text
        Right(("extern".text |+| n |.| ";".text, pprint/empty, n |+| "=".text |+| ini |.| ";".text, pprint/empty))
      Nothing ->
        val st0 : gstate = get()
        put(st0(uses-local = False))
        match run-q({ gen-def(env, cenv, d) })
          Left(err) ->
            put(st0)
            Left(d.name.show ++ ": " ++ err)
          Right((p, c, i)) ->
            // an inline function is defined in the header unless it uses declarations of the C file
            val in-header = is-inline(d) && !get().uses-local
            Right(if in-header then ("static inline".text |+| p, "static inline".text |+| c, pprint/empty, i) else (p, pprint/empty, c, i))
  fun gen-all(): gen (list<either<string,(doc,doc,doc,doc)>>, list<(doc,doc)>)
    val statics = static-values(prog)
    val rs = prog.defs.map(fn(d) gen-def-e(statics, d))
    val ws = gets(fn(st: gstate) st.wrappers.list)
    val wdefs = ws.map(fn(w) gen-wrapper(env, cenv, w))
    (rs, wdefs)
  val on-demand = set/from-list(prog.defs.filter-map(fn(d) match d { DefVal(x, _, OnDemand) -> Just(x); _ -> Nothing }))
  match run-m({ gen-all() }, (), Gstate(0, map/empty(), [], [], set/empty(), False, on-demand))
    Left(err) -> ("", "", [err])
    Right(((rs, wdefs), st)) ->
      val ok = rs.filter-map(fn(r) match r { Right(x) -> Just(x); _ -> Nothing })
      val errs = rs.filter-map(fn(r) match r { Left(e) -> Just(e); _ -> Nothing })
      val mod-name = cenv.mod-name
      val guard-n = ("KT_" ++ encode(mod-name.show) ++ "_H").text
      val initf = "void".text |+| kt-init-name(mod-name).text |.| "(kk_context_t* _ctx)".text
      val donef = "void".text |+| kt-done-name(mod-name).text |.| "(kk_context_t* _ctx)".text
      fun include(h: string): doc
        ("#include \"" ++ h ++ "\"").text
      // `cgen/layout` writes its definitions as lines that end in a newline
      fun layout-def(s: string): doc
        string/pretty(s.list.init.string)
      val ffi = prog.foreign
      // the hooks that the foreign C of a module may define (as for Koka's C)
      fun hook(h: string): list<doc>
        [("#if defined(" ++ h ++ ")").text, ("  " ++ h ++ "(_ctx);").text, "#endif".text]
      fun once(flag: string): list<doc>
        [("static bool " ++ flag ++ " = false;").text, ("if (" ++ flag ++ ") return;").text, (flag ++ " = true;").text]
      val hdr = vcat(["#ifndef".text |+| guard-n, "#define".text |+| guard-n, "#include <kklib.h>".text, runtime-header]
                     ++ cenv.imports.map(fn(m) include(module-path(m) ++ ".h"))
                     ++ ffi.header.map(string/pretty)
                     ++ type-decls(mod-name, prog).map(string/pretty)
                     ++ st.order-rev.reverse.map(fn(n) layout-def(st.structs.lookup(n).default("\n")))
                     ++ ok.map(fn((p, _, _, _)) p)
                     ++ ok.map(fn((_, h, _, _)) h)
                     ++ ffi.header-end.map(string/pretty)
                     ++ [initf |.| ";".text, donef |.| ";".text, "#endif".text])
      val csrc = vcat([include(module-path(mod-name) ++ ".h")]
                      ++ ffi.source.map(string/pretty)
                      ++ (if on-demand.is-empty then [] else [once-helpers])
                      ++ on-demand.list.map(once-decl)
                      ++ wdefs.map(fst)
                      ++ st.decls-rev.reverse
                      ++ ok.map(fn((_, _, c, _)) c)
                      ++ wdefs.map(snd)
                      ++ [initf |+| block(once("_initialized")
                                          ++ cenv.imports.map(fn(m) (kt-init-name(m) ++ "(_ctx);").text)
                                          ++ hook("KK_CUSTOM_INIT")
                                          ++ ok.filter-map(fn((_, _, _, i)) if is-empty-doc(i) then Nothing else Just(i))),
                          donef |+| block(once("_done")
                                          ++ hook("KK_CUSTOM_DONE")
                                          ++ cenv.imports.reverse.map(fn(m) (kt-done-name(m) ++ "(_ctx);").text))])
      (hdr.show ++ "\n", csrc.show ++ "\n", errs)

// The C source of the main module of a typed program: its typed C followed by the entry point
// `main-name`, which initializes the modules (each initializes its imports) and runs `entry-name`.
pub fun cgen-main(main-name: string, stack-size: int, prog-name: name, entry-name: name): string
  val ls = ["#include \"" ++ module-path(prog-name) ++ ".c\"",
            "#include <execinfo.h>",
            "#include <stdlib.h>",
            "#include <unistd.h>",
            "#include <signal.h>",
            "static void kt_segv(int sig) { fflush(stdout); void* b[64]; int n = backtrace(b,64); backtrace_symbols_fd(b,n,2); _exit(139); }",
            "int " ++ main-name ++ "(int argc, char** argv) {",
            "  if (getenv(\"KT_BACKTRACE\") != NULL) { signal(SIGSEGV,&kt_segv); signal(SIGBUS,&kt_segv); }"]
           ++ (if stack-size != 0 then ["  kk_os_set_stack_size(KK_IZ(" ++ stack-size.show ++ "));"] else [])
           ++ ["  kk_context_t* _ctx = kk_main_start(argc, argv);",
               "  " ++ kt-init-name(prog-name) ++ "(_ctx);",
               "  " ++ c-name(entry-name) ++ "(_ctx);",
               "  " ++ kt-done-name(prog-name) ++ "(_ctx);",  // e.g. stops the task threads
               "  kk_main_end(_ctx);",
               "  return 0;",
               "}"]
  ls.map(fn(l) l ++ "\n").join

// warning pragmas for generated typed C
val runtime-header: doc = vcat(
  [ "#pragma clang diagnostic ignored \"-Wreturn-type\"",
    "#pragma clang diagnostic ignored \"-Wsometimes-uninitialized\"",
    "#pragma clang diagnostic ignored \"-Wunused-function\"",
    "#pragma clang diagnostic ignored \"-Wshadow\"" ].map(text))

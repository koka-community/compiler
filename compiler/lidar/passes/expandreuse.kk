//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Expansion of reuse (after `joinargs`), as in Lean's `ExpandResetReuse`.

  The credits of `reuse` come from uniqueness tests (`if-unique z`) and may be empty. Each
  allocation in a credit that may be empty is bound by its own join point (Lean's `reusejp`),
  and both branches of a test of the credit (`[if-full]`) jump to it:

    f(.., ptr box@r v, ..)   becomes   join j(x) = f(.., x, ..) in
                                       if-full r then jump j(ptr box@r v)
                                       else jump j(ptr box v)

  In the first branch the credit is full, so code generation writes its block in place
  without a test, and only stores the fields that its description does not already hold
  (Lean's fast path); in the second branch it is empty and the box is allocated freshly
  (the slow path). Only the allocation is copied: the rest of the statement (a `ret`, call,
  application or jump, or a `let` of a `ret`, call or application together with its body) is
  the body of the join point, which captures its variables. A `let` of the allocation itself
  binds its variable by the join point instead. Nested allocations in credits are bound
  innermost first, and the other allocations inside one (fresh boxes and closures) are bound
  by a `let` before the test, so that each branch only writes the credit's own block.

  The blocks on the path of a context `ctx K` to its hole cannot be bound by themselves, as the
  hole must stay in `K`. The whole context is bound instead, by a unique parameter: its other
  allocations are bound first, and the context is copied for each credit on its path that may
  be empty (in practice there is at most one).

  The alternatives of a case that differ only in an allocation in the same credit, such as
  `f(MkLo@r(x,k))` and `f(MkHi@r(x,k))`, share one join point, and the test of the credit (if
  it may be empty) is done before the case. A credit that may be empty is preferred, as it
  saves tests as well. Where their tags differ, the description of the credit forgets its
  tag, so that every alternative writes the tag and the C compiler can select it without a
  branch.

  The test that made the credit is Lean's `reset`, which `dropspec` and `reuse` already expand,
  and whose credit `fillcredits` makes full where the continuation always allocates in it.
  A credit is full where it is bound at a full type (`◆n`), by `[unbox-ru]` or `[copy-ru]`, and
  in the first branch of a test.
*/
module compiler/lidar/passes/expandreuse

import std/data/set
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/passes/common

// the credits in scope that are full
alias full = set<path>

// a counter for fresh names, and the credits whose descriptions forget their tags
struct xstate
  supply: name-supply
  untag: set<path>

alias xr = <m-state<xstate>,div>

pub fun expandreuse-program(prog: program): div program
  fun params(d: def): full
    match d
      DefFun(args = a) -> full-of(a.map(fn((x, _, t)) (x, t)))
      DefVal -> set/empty()
  fun one(d: def): div def
    var st := Xstate(fresh-for(d), set/empty())
    val body = handle({ ex-e(params(d), d.body) })
      fun get() st
      fun put(s) st := s
    d.with-body(body)
  prog(defs = prog.defs.map(one))

fun fresh(s: string): xr name
  val st : xstate = get()
  val (x, n') = fresh-name-from(s, st.supply)
  put(st(supply = n'))
  x

fun full-of(bs: list<(path,vtype)>): full
  set/from-list(bs.flatmap(fn((x, t)) match t { VReuse(Full) -> [x]; _ -> [] }))

// the type of a binder, without the tag of its description if a case forgot it
fun untagged(x: path, t: vtype): xr vtype
  val u = get().untag
  match t
    VReuse(f, n, Just(Contents(_, v, s))) | u.member(x) -> VReuse(f, n, Just(Contents(Nothing, v, s)))
    _ -> t

fun ex-e(full: full, expr: vexpr): xr vexpr
  fun plain()
    descend-e(fn(p) p, ex-v, fn(_, e) ex-e(full, e), expr)
  fun point(ps: list<(path,mode,vtype)>, e1: vexpr): xr (list<(path,mode,vtype)>, vexpr)
    val e1' = ex-e(full.union(full-of(ps.map(fn((x, _, t)) (x, t)))), e1)
    val ps' = ps.map(fn((x, m, t)) (x, m, untagged(x, t)))
    (ps', e1')
  fun alternatives()
    val alts = arms(expr).map(fn(e) if is-statement(e) then statement(e) else e)
    match shared(full, alts)
      Just(alloc) -> merge(full, with-arms(expr, alts), alloc)
      Nothing -> plain()
  if is-statement(expr) then allocate(full, statement(expr)) else
    match expr
      Let(x, t, e1, e2) ->
        if is-statement(e1) then
          val e1' = statement(e1)
          val e2' = ex-e(full.union(full-of([(x, t)])), e2)
          allocate(full, Let(x, t, e1', e2'))
        else
          val e1' = ex-e(full, e1)
          val e2' = ex-e(full.union(full-of([(x, t)])), e2)
          val t' = untagged(x, t)
          Let(x, t', e1', e2')
      Join(j, tvs, ps, e1, e2) ->
        val (ps', e1') = point(ps, e1)
        Join(j, tvs, ps', e1', ex-e(full, e2))
      JoinRec(t, ds, e) ->
        val ds' = ds.map(fn(d) { val (ps', e1') = point(d.params, d.body); JoinDef(d.name, d.tvars, ps', e1') })
        JoinRec(t, ds', ex-e(full, e))
      UnboxRu(z, e) -> UnboxRu(z, ex-e(full.add(child(z, SCredit)), e))
      CopyRu(z, r, e) -> CopyRu(z, r, ex-e(full.add(r), e))
      AllocRu(z, r, e) -> AllocRu(z, r, ex-e(full.add(r), e))
      IfFull(r, e1, e2) ->
        val e1' = ex-e(full.add(r), e1)
        IfFull(r, e1', ex-e(full, e2))
      CaseV -> alternatives()
      CaseA -> alternatives()
      SplitA -> alternatives()
      IfWhnf -> alternatives()
      CaseLit -> alternatives()
      _ -> plain()

// a statement, whose closures are expanded
fun statement(e: vexpr): xr vexpr
  descend-e(fn(p) p, ex-v, fn(_, b) b, e)

fun is-statement(e: vexpr): bool
  match e
    Ret -> True
    Call -> True
    App -> True
    Jump -> True
    Append -> True
    Plug -> True
    CtxCopy -> True
    Memoize -> True
    _ -> False

// closures get no credits
fun ex-v(v: vval): xr vval
  lams-v(fn(ps, _, e) ex-e(full-of(ps.map(fn((x, _, t)) (x, t))), e), v)

fun mode-of(u: vval): mode
  match u
    Context -> Unique
    _ -> Owned

// Bind each allocation of a statement in a credit that may be empty by a join point.
fun allocate(full: full, stmt: vexpr): xr vexpr
  match pick(fn(r) !full.member(r), stmt)
    Nothing -> stmt
    Just((u, m, t)) ->
      val bound-let = match stmt
        Let(x, tx, Ret(v), e) -> if v == u then Just((x, tx, e)) else Nothing
        _ -> Nothing
      match bound-let
        Just((x, tx, e)) ->
          val j = fresh("reusejp")
          val (u', bs) = hoist(u)
          val body = test(full, Jump(j, [], [u']))
          lets(bs, Join(j, [], [(x, mode-of(u), tx)], e, body))
        Nothing ->
          val j = fresh("reusejp")
          val x = root(fresh("alloc"))
          val e = allocate(full, replace(u, Var(x), stmt))
          val (u', bs) = hoist(u)
          val body = test(full, Jump(j, [], [u']))
          lets(bs, Join(j, [], [(x, m, t)], e, body))

// Alternatives that are the same statement up to an allocation in the same credit `r` jump to
// one join point, after one test of `r` if it may be empty.
fun merge(full: full, expr: vexpr, (r, m, t, stmt, us): (path, mode, vtype, (vval) -> div vexpr, list<vval>)): xr vexpr
  val j = fresh("reusejp")
  val x = root(fresh("alloc"))
  val e = allocate(full, stmt(Var(x)))
  val hs = us.map(hoist)
  fun jumps(f: (vexpr) -> div vexpr): div vexpr
    with-arms(expr, hs.map(fn((u', bs)) lets(bs, f(Jump(j, [], [u'])))))
  val tags = us.map(tag-of)
  if tags.any(fn(a) tags.any(fn(b) !same-tag(a, b))) then
    val st : xstate = get()
    put(st(untag = st.untag.add(r)))
  if full.member(r) then Join(j, [], [(x, m, t)], e, jumps(fn(b) b))
  else
    val slow = clone-e({ root(fresh("reusecopy")) }, jumps(fn(b) alloc-fresh(r, b)))
    Join(j, [], [(x, m, t)], e, IfFull(r, jumps(fn(b) b), slow))

fun same-tag(a: maybe<int>, b: maybe<int>): bool
  match (a, b)
    (Just(i), Just(k)) -> i == k
    (Nothing, Nothing) -> True
    _ -> False

fun tag-of(v: vval): maybe<int>
  match v
    Context(_, k) -> tag-of(k)
    Ptr(_, a) -> tag-a(a)
    _ -> Nothing

fun tag-a(a: aval): maybe<int>
  match a
    Roll(_, b) -> tag-a(b)
    InjA(i, _, b) -> match tag-a(b)
      Just(k) -> Just(k)
      Nothing -> Just(i)
    _ -> Nothing

// The statements of all alternatives, if they are the same up to an allocation in the same
// credit (the alternatives bind different paths, so the statement does not use them): one
// that may be empty, or else a full one.
fun shared(full: full, alts: list<vexpr>): div maybe<(path, mode, vtype, (vval) -> div vexpr, list<vval>)>
  val hole-var = root(new-hidden-name("alloc"))
  fun picks(may: (path) -> bool): div maybe<list<(vval, mode, vtype)>>
    fun step(e: vexpr, acc: maybe<list<(vval, mode, vtype)>>): div maybe<list<(vval, mode, vtype)>>
      match acc
        Nothing -> Nothing
        Just(ps) -> pick(may, e).map(fn(p) Cons(p, ps))
    alts.foldr(Just([]), step)
  fun shared-in(may: (path) -> bool): div maybe<(path, mode, vtype, (vval) -> div vexpr, list<vval>)>
    match picks(may)
      Nothing -> Nothing
      Just(ps) ->
        val us = ps.map(fn((u, _, _)) u)
        val rss = nub-by(us.map(fn(u) nub-by(credits(u), fn(a: path, b: path) a == b).filter(may)), fn(a: list<path>, b: list<path>) a.length == b.length && zip(a, b).all(fn((p, q)) p == q))
        match rss
          [[r]] ->
            val mts = nub-by(ps.map(fn((_, m, t)) (m, t)), fn((m1, t1): (mode, vtype), (m2, t2): (mode, vtype)) m1 == m2 && t1 == t2)
            val stmts = nub-by(zip(us, alts).map(fn((u, e)) replace(u, Var(hole-var), e)), fn(a: vexpr, b: vexpr) a == b)
            match (mts, stmts)
              ([(m, t)], [stmt]) -> Just((r, m, t, fn(v) replace(Var(hole-var), v, stmt), us))
              _ -> Nothing
          _ -> Nothing
  if alts.length > 1 && alts.all(is-statement) then
    match shared-in(fn(r) !full.member(r))
      Just(s) -> Just(s)
      Nothing -> shared-in(fn(_) True)
  else Nothing

// the alternatives of a case
fun arms(expr: vexpr): div list<vexpr>
  var acc := []
  descend-e(fn(p) p, fn(v) v, fn(_, e) { acc := acc ++ [e]; e }, expr)
  acc

fun with-arms(expr: vexpr, es: list<vexpr>): div vexpr
  var rest := es
  fun next()
    match rest
      Cons(e, rest') ->
        rest := rest'
        e
      Nil -> impossible("compiler/lidar/passes/expandreuse/with-arms: too few alternatives")
  descend-e(fn(p) p, fn(v) v, fn(_, _) next(), expr)

// the allocations bound before an allocation's own blocks
effect hoisting
  fun emit(b: (path, vtype, vval)): ()

// Bind the other allocations of an allocation (beside its path), so that only its own blocks
// are copied.
fun hoist(u: vval): xr (vval, list<(path, vtype, vval)>)
  var bs := []
  val u' = handle({ descend-v(hoist-a, hoist-v, u) })
    fun emit(b) bs := bs ++ [b]
  (u', bs)

fun hoist-v(v: vval): <hoisting|xr> vval
  match v
    Ptr(a, c) | True ->
      if holes(v) == 0 && allocates(c) then
        val y = root(fresh("alloc"))
        emit((y, VPtr(a), v))
        Var(y)
      else descend-v(hoist-a, hoist-v, v)
    _ -> descend-v(hoist-a, hoist-v, v)

fun hoist-a(a: aval): <hoisting|xr> aval
  descend-a(fn(p) p, hoist-a, hoist-v, a)

fun lets(bs: list<(path, vtype, vval)>, e: vexpr): vexpr
  bs.foldr(e, fn((y, t, v), b) Let(y, t, Ret(v), b))

// whether a boxed value allocates a block (closures included)
fun allocates(a: aval): div bool
  match a
    Box -> True
    Constant -> True
    BoxAt -> True
    OpenCon -> True
    Lam -> True
    _ ->
      var any := False
      descend-a(fn(p) p, fn(b) { any := (any || allocates(b)); b }, fn(w) { any := (any || allocates-v(w)); w }, a)
      any

fun allocates-v(v: vval): div bool
  var any := False
  descend-v(fn(b) { any := (any || allocates(b)); b }, fn(w) { any := (any || allocates-v(w)); w }, v)
  any

// the values of a statement; those of a `let` are those of its bound expression
fun values(stmt: vexpr): div list<vval>
  match stmt
    Let(_, _, e1) -> values(e1)
    _ ->
      var acc := []
      descend-e(fn(p) p, fn(v) { acc := acc ++ [v]; v }, fn(_, b) b, stmt)
      acc

fun replace(u: vval, x: vval, stmt: vexpr): div vexpr
  match stmt
    Let(y, t, e1, e2) -> Let(y, t, replace(u, x, e1), e2)
    _ -> descend-e(fn(p) p, fn(v) replace-v(u, x, v), fn(_, e) e, stmt)

fun replace-v(u: vval, x: vval, v: vval): div vval
  if v == u then x else descend-v(fn(a) replace-a(u, x, a), fn(w) replace-v(u, x, w), v)

fun replace-a(u: vval, x: vval, a: aval): div aval
  descend-a(fn(p) p, fn(b) replace-a(u, x, b), fn(w) replace-v(u, x, w), a)

// The first allocation to bind, with the mode and type of its join parameter: a pointer to a
// box in a credit that it `may` pick, or a context with such a box on its path, whose values
// allocate in no other such credit.
fun pick(may: (path) -> bool, stmt: vexpr): div maybe<(vval, mode, vtype)>
  values(stmt).foldl(Nothing, fn(acc, v) match acc { Just -> acc; Nothing -> pick-v(may, v) })

fun pick-v(may: (path) -> bool, v: vval): div maybe<(vval, mode, vtype)>
  fun self(m: mode, t: vtype): div maybe<(vval, mode, vtype)>
    if credits(v).any(may) then Just((v, m, t)) else Nothing
  fun inner()
    var first := Nothing
    fun keep(r: maybe<(vval, mode, vtype)>)
      match first
        Nothing -> first := r
        Just -> ()
    descend-v(fn(a) { keep(pick-a(may, a)); a }, fn(w) { keep(pick-v(may, w)); w }, v)
    first
  fun or-else(x: maybe<(vval, mode, vtype)>, y: () -> div maybe<(vval, mode, vtype)>): div maybe<(vval, mode, vtype)>
    match x
      Just -> x
      Nothing -> y()
  match v
    Context(b, k) -> match k
      Ptr(a) -> or-else(pick-v(may, k), { self(Unique, VCtx(Full, a, b)) })
      _ -> inner()
    Ptr(a, c) -> match box-credit(c)
      Just(r) | may(r) -> if holes(v) == 0 then or-else(inner(), { self(Owned, VPtr(a)) }) else inner()
      _ -> inner()
    _ -> inner()

fun pick-a(may: (path) -> bool, a: aval): div maybe<(vval, mode, vtype)>
  var first := Nothing
  fun keep(r: maybe<(vval, mode, vtype)>)
    match first
      Nothing -> first := r
      Just -> ()
  descend-a(fn(p) p, fn(b) { keep(pick-a(may, b)); b }, fn(w) { keep(pick-v(may, w)); w }, a)
  first

fun box-credit(a: aval): maybe<path>
  match a
    Roll(_, b) -> box-credit(b)
    InjA(_, _, b) -> box-credit(b)
    BoxAt(r) -> Just(r)
    _ -> Nothing

// the credits that may be empty and that values allocate in
fun tested(full: full, vs: list<vval>): div list<path>
  nub-by(vs.flatmap(credits), fn(a: path, b: path) a == b).filter(fn(r) !full.member(r))

// Test each credit that may be empty and that a statement allocates in.
fun test(full: full, stmt: vexpr): xr vexpr
  match tested(full, values(stmt))
    Cons(r, _) ->
      // A statement may contain a closure. Freshen its bound roots in the
      // copied branch; copying just the outer statement is not enough.
      val slow = clone-e({ root(fresh("reusecopy")) }, alloc-fresh(r, stmt))
      val fast = test(full.add(r), stmt)
      IfFull(r, fast, test(full, slow))
    Nil -> stmt

// the credits that a value allocates in
fun credits(v: vval): div list<path>
  var acc := []
  descend-v(fn(a) { acc := acc ++ credits-a(a); a }, fn(w) { acc := acc ++ credits(w); w }, v)
  acc

fun credits-a(a: aval): div list<path>
  match a
    BoxAt(r, v) -> Cons(r, credits(v))
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ credits-a(b); b }, fn(w) { acc := acc ++ credits(w); w }, a)
      acc

// allocate freshly instead of in an empty credit
fun alloc-fresh(r: path, e: vexpr): div vexpr
  descend-e(fn(p) p, fn(v) fresh-v(r, v), fn(_, b) b, e)

fun fresh-v(r: path, v: vval): div vval
  descend-v(fn(a) fresh-a(r, a), fn(w) fresh-v(r, w), v)

fun fresh-a(r: path, a: aval): div aval
  match a
    BoxAt(r', v) | r' == r -> Box(fresh-v(r, v))
    _ -> descend-a(fn(p) p, fn(b) fresh-a(r, b), fn(w) fresh-v(r, w), a)

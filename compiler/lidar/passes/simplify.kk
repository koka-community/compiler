//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Copy propagation (before Perceus): `let x = ret y in e` becomes `e[x := y]`.

  Pattern matching binds many aliases (such as the whole scrutinee); an alias that
  is still live keeps the scrutinee alive, so destructuring could not take ownership.
  Roots are unique throughout a definition. Substitution renames descendant paths
  and descriptions too, and reuses destructured children already in scope.

  Before that, join points with at most one jump, or whose body only returns a value without
  lambdas, are inlined: each jump becomes a binding of the parameters to the arguments
  (aliases that copy propagation then removes), and instantiates the type parameters. First, a jump whose arguments select an alternative of
  a destructuring at the start of the join body (under dereferences and unrolls) is replaced
  by a copy of that alternative, if it does not use its binder, with the same bindings. With
  the commuting conversions of `anf`, this is case-of-case: in
  `join j(x) = case x of {...} in ... jump j(inj₁ ()) ...` the jump becomes the first
  alternative.

  Inlining can put a case on a boxed sum `z` in the default of a case on `z`, whose binder
  `z.rest` it would bind again (`subst-step` reuses the outer case only if both took the same
  tags). The inner case then scrutinizes `z.rest` instead: it drops the alternatives that
  the outer case took, keeps its default only if a tag remains, and is its default if no
  alternative remains.

  Afterwards, a fresh context that is only appended is inlined: elaboration binds the
  argument of `c ++ ctx K` (Koka's `cctx/(++)`) and copies it as if it may be shared
  but the literal is unique, and appended in place it extends `c` without testing
  whether it is empty (see `genAppend` in `CGen`).

  Finally, a case on a known value (an injection, or a value that the definition binds with
  `let x = ret v`, through the pointers and rolls of `v`), or an `is-null` of a known `some`
  or `null`, is replaced by its alternative if that does not use its binder. An `is-null`
  whose value is unused and whose null branch is `unreachable` goes away: in `std/core/hnd`, a
  dummy may pass with the flag clear (the result of a final yield's continuation, or of a
  closure at a type variable), and only a used value needs the test. Inlining leaves such cases, mostly on constructors without
  fields. The bindings of values, pointers, rolls and globals that are then unused are removed.
  A let that only returns its binder is its bound expression, `let x = e in ret x` ~> `e`, so
  that a call there is in tail position (for `tailrec`): Lean's IR binds every call.
*/
module compiler/lidar/passes/simplify

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// `State NameSupply` and `M () ()`
alias sp = <m-reader<()>,m-state<name-supply>,qfail,div>

pub fun simplify-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  per-body(fn(d) simplify-def(env, d), prog)

fun simplify-def(env: env, d: def): <qfail,div> vexpr
  fun run(action: () -> sp a): <qfail,div> a
    match eval-m(action, (), fresh-for(d))
      Left(err) -> q-fail(err)
      Right(x) -> x
  val inlined = run({ inline-e(d.body) })
  val copied = run({ rests-e(env, def-gamma(d), copy-e(def-scope(d), fn(_) Nothing, inlined)) })
  known-e(map/empty(), fresh-e(copied)).fst

// join points

fun inline-e(expr: vexpr): sp vexpr
  match expr
    Join(j, tvs, ps, e1, e2) ->
      val e1' = inline-e(e1)
      fun bind-args(body: vexpr, ts: list<atype>, vs: list<vval>): div vexpr
        val sub = map/from-list(zip(tvs, ts))
        zip(ps, vs).foldr(subst-types-e(sub, body), fn(((x, _, t), v), e) Let(x, vtype/subst(sub, t), Ret(v), e))
      fun clone(e: vexpr): sp vexpr
        clone-e(fn() root(state(fn(ns) fresh-name-from("known", ns))), e)
      fun known(ts: list<atype>, vs: list<vval>): sp vexpr
        match selected(map/from-list(zip(ps.map(fn((x, _, _)) x), vs)), e1')
          Just(alt) -> clone(bind-args(alt, ts, vs))
          Nothing -> if returns(e1') then clone(bind-args(e1', ts, vs)) else Jump(j, ts, vs)
      val e2' = subst-jump(j, known, inline-e(e2))
      match jump-args(j, e2').length
        0 -> e2'
        1 -> subst-jump(j, fn(ts, vs) bind-args(e1', ts, vs), e2')
        _ -> Join(j, tvs, ps, e1', e2')
    _ -> descend-all(fn(_, e) inline-e(e), expr)

// whether a join body only returns a value, which costs no more than a jump when inlined
fun returns(expr: vexpr): div bool
  match expr
    Ret(v) ->
      var lams := 0
      lams-v(fn(_, _, e) { lams := lams + 1; e }, v)
      lams == 0
    _ -> False

// The alternative of a destructuring (under dereferences and unrolls) that the known values
// select, if it does not use its binder.
fun selected(known: map<path,vval>, expr: vexpr): div maybe<vexpr>
  match expr
    Deref(v, x, e) -> selected(shadow([x], known), e).map(fn(e') if-used(x, fn(b) Deref(v, x, b), e'))
    Unroll(v, x, e) -> selected(shadow([x], known), e).map(fn(e') if-used(x, fn(b) Unroll(v, x, b), e'))
    _ -> match decided(known, expr)
      Just((x, e)) -> if used(x, e) then Nothing else Just(e)
      Nothing -> Nothing

fun copy-e(scope: common/scope, sub: subst, expr: vexpr): div vexpr
  match expr
    Let(x, _, Ret(Var(y)), e) ->
      val y' = subst-name(sub, y)
      fun alias-of(p: path): div maybe<vval>
        if p.within(x) then project(Var(y'), steps-from(x, p)) else sub(p)
      copy-e(scope, alias-of, e)
    _ -> inline-apply(subst-step(copy-e, scope, sub, expr))

// Copy propagation exposes let-bound adapters that elaboration cannot fuse.
// Inline only an immediate, single call, including one whose result is let-bound, and not a
// `[total]` region, which may be in token-threaded code here (`traversal/has-region`).
// Parameter bindings must not capture names in the actual arguments.
fun inline-apply(expr: vexpr): div vexpr
  match expr
    Let(f, _, Ret(Ptr(_, Lam(ps, _, body))), rest) -> if has-region(body) then expr else
      fun apply(call: vexpr): div maybe<vexpr>
        match call
          Deref(Var(x), g, App(h, vs)) | x == f && g == h && ps.length == vs.length ->
            if vs.all(fn(v) !fv-v(v).member(f)) && ps.all(fn((p, _, _)) vs.all(fn(v) !fv-v(v).member(p)))
              then Just(zip(ps, vs).foldr(body, fn(((p, _, t), v), e) Let(p, t, Ret(v), e)))
              else Nothing
          _ -> Nothing
      fun whole(): div vexpr
        match apply(rest)
          Just(body') -> body'
          Nothing -> expr
      match rest
        Let(x, t, call, e) -> if fv-e(e).member(f) then whole() else match apply(call)
          Just(body') -> Let(x, t, body', e)
          Nothing -> match call
            CastEv(u, s, call') -> match apply(call')
              Just(body') -> Let(x, t, CastEv(u, s, body'), e)
              Nothing -> whole()
            _ -> whole()
        _ -> whole()
    _ -> expr

// cases in the default of a case on the same sum

fun rests-e(env: env, g: gamma, expr: vexpr): sp vexpr
  // the case on `z` as a case on its default binder `r` in scope
  fun in-rest(r: path, z: path, alts: list<(int,path,vexpr)>, dflt: maybe<(path,vexpr)>): sp vexpr
    val tags = match infer-var(g, r)
      A(ASum(ts)) -> ts.map(fst)
      _ -> q-fail("the default of a case is not a boxed sum: " ++ r.show)
    fun moved(y: path, e: vexpr): div (path, vexpr)
      val y' = if y.within(z) then steps-from(z, y).foldl(r, child) else y
      (y', rename-path(y, y', e))
    val alts' = alts.flatmap fn((i, y, e))
      if tags.any(fn(t) t == i) then { val (y', e') = moved(y, e); [(i, y', e')] } else []
    val left = tags.filter(fn(i) !alts'.any(fn((j, _, _)) j == i))
    match (alts', dflt)
      (Nil, Just((dd, e))) -> rename-path(dd, r, e)
      (Nil, Nothing) -> q-fail("a case without alternatives in the default of a case: " ++ z.show)
      _ -> CaseA(r, alts', if left.is-nil then Nothing else dflt.map(fn((y, e)) moved(y, e)))
  match expr
    CaseA(z, alts, dflt) | g.contains-key(child(z, SRest)) -> rests-e(env, g, in-rest(child(z, SRest), z, alts, dflt))
    _ -> descend-typed(env, g, fn(v) lams-typed(g, fn(g', e) rests-e(env, g', e), v), fn(g', e) rests-e(env, g', e), expr)

fun shadow(xs: list<path>, sub: map<path,a>): map<path,a>
  xs.foldr(sub, fn(x, m) m.remove(x))

// fresh contexts

fun fresh-e(expr: vexpr): div vexpr
  match expr
    Let(x, _, Ret(k as Context), e) -> match append-fresh(x, k, e)
      Just(e') -> fresh-e(e')
      Nothing -> map-all(fn(_, b) fresh-e(b), expr)
    _ -> map-all(fn(_, b) fresh-e(b), expr)

// Inline the fresh context `x = k` into an append that follows immediately and is its only
// use, as `let c = ctx-copy c₀ in let d = ctx-copy x in c ++ d`: the copy of `x` goes away.
fun append-fresh(x: path, k: vval, expr: vexpr): div maybe<vexpr>
  fun append(d: path, e: vexpr): div maybe<vexpr>
    match e
      Append(c, Var(z)) | z == d -> if fv-v(c).member(d) then Nothing else Just(Append(c, k))
      _ -> Nothing
  fun appended(d: path, e: vexpr): div maybe<vexpr>
    match e
      Let(y, t, e1, e2) -> match append(d, e1)
        Just(e1') -> if fv-e(e2).member(d) then append(d, e) else Just(Let(y, t, e1', e2))
        Nothing -> append(d, e)
      _ -> append(d, e)
  match expr
    Let(c, t, e1 as CtxCopy(cv), e) ->
      val copies-x = match cv { Var(z) -> z == x; _ -> False }
      if copies-x && !fv-e(e).member(x) then appended(c, e)
      elif !fv-e(e1).member(x) then append-fresh(x, k, e).map(fn(e') Let(c, t, e1, e'))
      else Nothing
    _ -> Nothing

// cases of known values

// The result comes with its free variables, which `known-e` keeps as it rebuilds (`fv-from`).
fun known-e(known: map<path,vval>, expr: vexpr): div (vexpr, set<path>)
  fun descend(): div (vexpr, set<path>)
    var fvs := []
    val e' = descend-e(fn(p) p,
                       fn(v) lams-v(fn(ps, _, e) known-e(shadow(ps.map(fn((y, _, _)) y), known), e).fst, v),
                       fn(xs, e) { val (e2, fv) = known-e(shadow(xs, known), e); fvs := fvs ++ [fv]; e2 }, expr)
    rebuilt(fvs, e')
  // the taken alternative, unless it uses its binder
  fun taken(x: path, e: vexpr): div (vexpr, set<path>)
    val r = known-e(shadow([x], known), e)
    if used-in(x, r.snd) then descend() else r
  match expr
    Let(x, t, e1, e2) ->
      val (e1', fv1) = known-e(known, e1)
      val known' = match e1'
        Ret(v) -> shadow([x], known).set(x, v)
        _ -> shadow([x], known)
      val r2 = known-e(known', e2)
      if e1'.is-ret && !used-in(x, r2.snd) then r2
      elif r2.fst == Ret(Var(x)) then (e1', fv1)
      else rebuilt([fv1, r2.snd], Let(x, t, e1', r2.fst))
    Deref(v, x, e) -> keep-if-used(x, fn(b) Deref(v, x, b), [], known-e(shadow([x], known), e))
    LetCast(v, b, x, e) -> keep-if-used(x, fn(c) LetCast(v, b, x, c), [], known-e(shadow([x], known), e))
    LetGlob(x, g, ts, e) -> keep-if-used(x, fn(b) LetGlob(x, g, ts, b), [], known-e(shadow([x], known), e))
    Unroll(v, x, e) -> keep-if-used(x, fn(b) Unroll(v, x, b), [], known-e(shadow([x], known), e))
    _ -> match decided(known, expr)
      Just((x, e)) -> taken(x, e)
      Nothing -> match expr
        IsNull(v, n as Unreachable, (x, e)) -> keep-if-used(x, fn(b) IsNull(v, n, (x, b)), [set/empty()], known-e(shadow([x], known), e))
        _ -> descend()

// an expression with its free variables, given those of its subexpressions
fun rebuilt(fvs: list<set<path>>, e: vexpr): div (vexpr, set<path>)
  (e, fv-from(fvs, e))

// `if-used` on an expression with its free variables; `wrap` puts it last among subexpressions
// whose free variables are `fvs`
fun keep-if-used(x: path, wrap: (vexpr) -> vexpr, fvs: list<set<path>>, r: (vexpr, set<path>)): div (vexpr, set<path>)
  if used-in(x, r.snd) then rebuilt(fvs ++ [r.snd], wrap(r.fst)) else r

// the alternative of a destructuring of a known value, with its binder
fun decided(known: map<path,vval>, expr: vexpr): div maybe<(path, vexpr)>
  fun alt(i: int, alts: list<(int,path,vexpr)>, dflt: maybe<(path,vexpr)>): maybe<(path, vexpr)>
    match alts.filter(fn((j, _, _)) j == i).map(fn((_, x, e)) (x, e)) ++ dflt.list
      Cons(a, _) -> Just(a)
      Nil -> Nothing
  fun value(v: vval): div maybe<vval>
    match v
      Var(x) -> value-at(known, x)
      _ -> Just(v)
  match expr
    CaseV(v, alts) -> match value(v)
      Just(Inj(i)) -> alt(i, alts, Nothing)
      _ -> Nothing
    CaseA(v, alts, dflt) -> match known-at(known, v)
      Just(InjA(i)) -> alt(i, alts, dflt)
      _ -> Nothing
    SplitA(v, k, (x, e1), (y, e2)) -> match known-at(known, v)
      Just(InjA(i)) -> Just(if i < k then (x, e1) else (y, e2))
      _ -> Nothing
    IfWhnf(v, (x, e1), (y, e2)) -> match known-at(known, v)
      Just(InjLazy(d)) -> Just(if d.is-whnf then (x, e1) else (y, e2))
      _ -> Nothing
    IsNull(v, n, (x, e)) -> match value(v)
      Just(Some) -> Just((x, e))
      Just(Null) -> Just((x, n))
      _ -> Nothing
    _ -> Nothing

// keep a destructuring with the binder `x` around `e` if `e` uses it
fun if-used(x: path, wrap: (vexpr) -> vexpr, e: vexpr): div vexpr
  if used(x, e) then wrap(e) else e

fun used(x: path, e: vexpr): div bool
  used-in(x, fv-e(e))

// the known boxed value at a path that passes through a pointer of a known value
fun known-at(known: map<path,vval>, Path(x, ss): path): div maybe<aval>
  fun inside-a(a: aval, steps: list<step>): div maybe<aval>
    match (a, steps)
      (_, Nil) -> Just(a)
      (Roll(_, b), Cons(SRoll, rest)) -> inside-a(b, rest)
      (InjA(i), Cons(SInjA(j), rest)) | i == j -> inside-a(a, rest)
      (InjA, Cons(s, rest)) | s == SRest || s == SLo || s == SHi -> inside-a(a, rest)
      (InjLazy(Whnf, _, b), Cons(SWhnf, rest)) -> inside-a(b, rest)
      (InjLazy(Delay, _, b), Cons(SDelay, rest)) -> inside-a(b, rest)
      _ -> Nothing
  fun inside(v: vval, steps: list<step>): div maybe<aval>
    val vs = steps.take-while(fn(s) s != SDeref)
    match steps.drop(vs.length)
      Cons(SDeref, rest) -> match project(v, vs)
        Just(Ptr(_, a)) -> inside-a(a, rest)
        _ -> Nothing
      _ -> Nothing
  list(0, ss.length).reverse.find-maybe fn(k)
    match known.lookup(Path(x, ss.take(k)))
      Just(v) -> inside(v, ss.drop(k))
      Nothing -> Nothing

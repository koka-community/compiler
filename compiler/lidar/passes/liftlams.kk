//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Lifting of closures without captures.

  A lambda without free variables is a top-level function: each becomes a `DefFun`
  `@lam<n>-f`, with the free type variables of the lambda as its type parameters, and is used
  as the static closure `Fun g` (instantiated with those variables). `Fun` is ground, so
  `closed` extracts the values that hold such closures.

  The lambdas are lifted bottom-up, so the body of a lifted lambda already uses the functions
  of the lambdas inside it. A lambda's parameters are owned (`[lam]`), as a closure needs
  (`[fun]`), and so is its result. A lambda that is not directly under a pointer keeps its
  form if it has free type variables, as its use needs a `[tyapp]`.

  An eta-expansion `fn(x̄) h[B̄](x̄)` is not lifted but becomes `h[B̄]` if h can be a closure
  (`[fun]`: owned parameters and result), so that it needs no function of its own.

  A call through a variable bound to a known function, `let x = ret h[B̄]`, is a direct call
  `h[B̄](v̄)`, so that an adapter calling x captures nothing and is lifted too. This includes a
  function that is lifted here, and one that elaboration casts: through `let x = cast-ev[U, V]
  ret h[B̄]`, the call is the call of h at U, cast to V (`build/cast-ret`); a token that V adds
  as the last parameter is not passed but paired with the result. The binding goes away if x
  has no other use.

  A lifted function has the annotation of the function it comes from, without allocations:
  `fip(n)` becomes `fip` and `fbip(n)` becomes `fbip`, as `check-fip` requires of the
  functions passed as closures.
*/
module compiler/lidar/passes/liftlams

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/passes/common

pub fun liftlams-program(prog: program): div program
  val results = prog.defs.map(fn(d) lift-def(prog.sigs, d))
  fun sig-of(d: def, fip: fip): sig
    match d
      DefFun(_, tvs, ps, q, r) -> SigFun(tvs, ps.map(fn((_, m, t)) (m, t)), q, r, fip)
      DefVal(_, tvs, _, t) -> SigVal(tvs, t)
  val lifted = results.flatmap(fn((f, ds)) ds.map(fn(d) (d, lambda-fip(fip-of(prog.sigs, f.name)))))
  prog(sigs = prog.sigs.union(map/from-list(lifted.map(fn((d, fip)) (d.name, sig-of(d, fip))))),
       defs = results.flatmap(fn((d, ds)) ds ++ [d]))

// the annotation of a function lifted from a lambda of a function with the given annotation:
// a closure may be called any number of times, so it allocates nothing
fun lambda-fip(fip: fip): fip
  match fip
    Fip -> Fip(AllocAtMost(0))
    Fbip(_, t) -> Fbip(AllocAtMost(0), t)
    NoFip(t) -> NoFip(t)

// `State (Int,[Def],NameSupply)`: the functions of lifted lambdas, and fresh names
effect lift
  fun define(tvs: list<tvar>, ps: list<(path,mode,vtype)>, r: vtype, e: vexpr): name
  fun fresh-direct(): path

alias lf = <lift,div>

// a definition with its lambdas lifted, and the functions of those lambdas
fun lift-def(sigs: sigs, d: def): div (def, list<def>)
  var n := 1
  var lifted := []
  var ns := fresh-for(d)
  val body = handle({ lift-e(sigs, d.body) })
    fun define(tvs, ps, r, e)
      val g = make-hidden-name("lam" ++ n.show, d.name)
      n := n + 1
      lifted := Cons(DefFun(g, tvs, ps, Owned, r, e, InlineAuto, passes-of(d)), lifted)
      g
    fun fresh-direct()
      val (p, ns') = fresh-path-from("direct", ns)
      ns := ns'
      p
  (d.with-body(body), lifted.reverse)

fun lift-e(sigs: sigs, expr: vexpr): lf vexpr
  match expr
    Let(x, t, e1, e2) ->
      val e1' = lift-e(sigs, e1)
      match known-fun(e1')
        Just(h) ->
          val e2' = lift-e(sigs, direct-calls(x, h, e2))
          if used-in(x, fv-e(e2')) then Let(x, t, e1', e2') else e2'
        Nothing -> Let(x, t, e1', lift-e(sigs, e2))
    _ -> descend-e(fn(p) p, fn(v) lift-v(sigs, v), fn(_, e) lift-e(sigs, e), expr)

fun lift-v(sigs: sigs, v: vval): lf vval
  val v' = descend-v(fn(a) lift-a(sigs, a), fn(w) lift-v(sigs, w), v)
  match v'
    Ptr(_, lam as Lam(ps, r, e)) -> match eta(sigs, ps, e)
      Just((h, ty, tys)) -> TyApp(Ptr(ty, Fun(h)), tys)
      Nothing -> if !closed(lam) then v' else
        val tvs = tvars-a(set/empty(), lam).nub
        val g = define(tvs, ps, r, e)
        TyApp(Ptr(forall-a(tvs, AFun(ps.map(fn((_, m, t)) (m, t)), r)), Fun(g)), tvs.map(AVar))
    _ -> v'

fun lift-a(sigs: sigs, v: aval): lf aval
  match v
    Lam(ps, r, e) ->
      val e' = lift-e(sigs, e)
      val lam = Lam(ps, r, e')
      match eta(sigs, ps, e')
        Just((h, _, Nil)) -> Fun(h)
        _ -> if closed(lam) && tvars-a(set/empty(), lam).is-nil then Fun(define([], ps, r, e')) else lam
    _ -> descend-a(fn(p) p, fn(a) lift-a(sigs, a), fn(w) lift-v(sigs, w), v)

fun closed(lam: aval): div bool
  fv-a(lam).is-empty

// the function, its type and the type arguments of an eta-expansion of a function that
// can be a closure
fun eta(sigs: sigs, ps: list<(path,mode,vtype)>, e: vexpr): div maybe<(name, atype, list<atype>)>
  match e
    Call(h, tys, vs) -> if vs != ps.map(fn((x, _, _)) Var(x)) then Nothing else match sigs.lookup(h)
      Just(SigFun(tvs, qs, Owned, r)) | qs.all(fn((m, _)) m == Owned) -> Just((h, forall-a(tvs, AFun(qs, r)), tys))
      _ -> Nothing
    _ -> Nothing

// the calls through x of the known function h, as direct calls
fun direct-calls(x: path, h: known, expr: vexpr): lf vexpr
  match expr
    Deref(Var(y), d, App(d', vs)) | y == x && d == d' -> call-at(h, vs, fresh-direct()).default(expr)
    _ -> descend-all(fn(_, e) direct-calls(x, h, e), expr)

// a known function `h[B̄]`, with the types `U` and `V` of a `[cast-ev]` from `h[B̄]`
struct known
  fname: name
  tys: list<atype>
  cast: maybe<(vtype, vtype)>

fun known-fun(e: vexpr): maybe<known>
  fun fun-val(v: vval): maybe<(name, list<atype>)>
    match v
      Ptr(_, Fun(h)) -> Just((h, []))
      TyApp(Ptr(_, Fun(h)), tys) -> Just((h, tys))
      _ -> Nothing
  match e
    Ret(v) -> fun-val(v).map(fn((h, tys)) Known(h, tys, Nothing))
    CastEv(u, t, Ret(v)) -> fun-val(v).map(fn((h, tys)) Known(h, tys, Just((u, t))))
    _ -> Nothing

// The direct call of a known function with the arguments of a call of its closure, with `res`
// for its result if it is cast. Only the token and the result may differ in a cast.
fun call-at(Known(h, tys, cast): known, vs: list<vval>, res: path): div maybe<vexpr>
  match cast
    Nothing -> Just(Call(h, tys, vs))
    Just((VPtr(AFun(ps, r)), VPtr(AFun(qs, w)))) ->
      val (ps', tok-u) = token-param(ps)
      val (qs', tok-v) = token-param(qs)
      if !((!tok-u || tok-v) && ps'.length == qs'.length && zip(ps', qs').all(fn(((_, p), (_, q))) vtype/alpha-eq(p, q))) then Nothing else
        val call = Call(h, tys, if tok-u then vs else vs.take(ps'.length))
        match vs.drop(ps'.length)
          [k] | !tok-u -> cast-ret(with-token(r), w, Tuple([Var(res), k])).map(fn(c) Let(res, r, call, c))
          _ -> if vtype/alpha-eq(r, w) then Just(call) else cast-ret(r, w, Var(res)).map(fn(c) Let(res, r, call, c))
    Just -> Nothing

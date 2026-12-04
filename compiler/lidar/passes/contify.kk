//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Turn nonescaping local closures called only in tail position into closed
// join points. Captured unboxed variables become explicit owned parameters.
module compiler/lidar/passes/contify

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// `M () NameSupply`
alias cp = <m-reader<()>,m-state<name-supply>,qfail,div>

fun fresh(s: string): cp name
  state(fn(ns) fresh-name-from("cont" ++ s, ns))

pub fun contify-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  fun one(d: def): <qfail,div> vexpr
    match eval-m({ contify-e(env, def-gamma(d), d.body) }, (), fresh-for(d))
      Left(err) -> q-fail(err)
      Right(e) -> e
  per-body(one, prog)

fun contify-e(env: env, g: gamma, expr: vexpr): cp vexpr
  fun descend(): cp vexpr
    descend-typed(env, g, fn(v) lams-typed(g, fn(g', e) contify-e(env, g', e), v), fn(g', e) contify-e(env, g', e), expr)
  match expr
    Let(f, _, Ret(Ptr(_, lam as Lam(ps, _, body))), rest) ->
      val captures = fv-a(lam).list
      val bound = binders-e(rest)
      if tail-only(f, rest) && !(has-region(body) && g.values.any(token-ty)) && Cons(f, captures).all(fn(x) !bound.any(fn(y) y == x)) then
        val ts = captures.map(fn(x) infer-var(g, x))
        if ts.all(is-v) then
          val vs = ts.map(fn(t) match t { V(v) -> v; A -> impossible("compiler/lidar/passes/contify: not a value type") })
          val j = fresh("join")
          val qs = captures.map(fn(_) root(fresh("capture")))
          val sub = map/from-list(zip(captures, qs))
          val params = ps ++ zip(qs, vs).map(fn((q, v)) (q, Owned, v))
          val closed = rename-e(sub, body)
          val body' = contify-e(env, map/from-list(params.map(fn((x, _, v)) (x, V(v)))), closed)
          val rest' = contify-e(env, g, redirect(f, j, captures.map(Var), rest))
          Join(j, [], params, body', rest')
        else descend()
      else descend()
    _ -> descend()

// Elaboration applies a closure by dereferencing it into a boxed operand.
fun call-of(f: path, e: vexpr): maybe<list<vval>>
  match e
    Deref(Var(x), g, App(h, vs)) | x == f && g == h -> Just(vs)
    _ -> Nothing

// Ordinary uses, including captures and non-tail calls, prevent contification.
fun tail-only(f: path, e: vexpr): div bool
  fun occurs(b: vexpr): div bool
    fv-e(b).member(f)
  fun body-ok(ps: list<(path,mode,vtype)>, e1: vexpr): div bool
    ps.any(fn((x, _, _)) x == f) || !occurs(e1)
  fun tails(b: vexpr): div bool
    match call-of(f, b)
      Just(vs) -> vs.all(fn(v) !fv-v(v).member(f))
      Nothing -> match b
        Let(x, _, e1, e2) -> !occurs(e1) && (x == f || tails(e2))
        Gen -> !occurs(b)
        CastEv -> !occurs(b)
        Total -> !occurs(b)
        Join(_, _, ps, e1, e2) -> body-ok(ps, e1) && tails(e2)
        JoinRec(_, ds, e2) -> ds.all(fn(JoinDef(_, _, ps, e1)) body-ok(ps, e1)) && tails(e2)
        _ ->
          var ok := True
          descend-e(fn(p) { if p == f then ok := False; p },
                    fn(v) { if fv-v(v).member(f) then ok := False; v },
                    fn(xs, body) { if !(xs.any(fn(x) x == f) || tails(body)) then ok := False; body }, b)
          ok
  occurs(e) && tails(e)

fun redirect(f: path, j: name, captures: list<vval>, expr: vexpr): div vexpr
  match call-of(f, expr)
    Just(vs) -> Jump(j, [], vs ++ captures)
    Nothing -> descend-e(fn(p) p, fn(v) v, fn(xs, e) if xs.any(fn(x) x == f) then e else redirect(f, j, captures, e), expr)

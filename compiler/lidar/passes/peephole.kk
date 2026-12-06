//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// before any C is emitted: bound C expression nesting (`hoist-deep`), and remove projections
// whose binder is not used.
module compiler/lidar/passes/peephole

import std/data/set
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// `M (Env,Gamma) NameSupply`
alias ph = <m-reader<(env,gamma)>,m-state<name-supply>,qfail,div>

pub fun peephole-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  fun one(d: def): <qfail,div> vexpr
    match eval-m({ expr(d.body) }, (env, def-gamma(d)), fresh-for(d))
      Left(err) -> q-fail(err)
      Right(e) -> e
  per-body(one, prog)

fun expr(e: vexpr): ph vexpr
  match hoist-deep(e)
    Just((v, mk)) ->
      val (env, g) = ask()
      val t = infer-v(env, g, v)
      val x = state(fn(ns) fresh-path-from("hoist", ns))
      expr(Let(x, t, Ret(v), mk(Var(x))))
    Nothing -> match e
      // a later pass may remove every use (`dropspec` removes the drop of a field that reuse overwrites)
      Proj(_, _, x, b) | True -> if fv-e(b).list.any(fn(y) y.within(x)) then typed-children(expr, e) else expr(b)
      _ -> typed-children(expr, e)

// bind deeply nested values first (C compilers limit the nesting of brackets)
fun hoist-deep(e: vexpr): div maybe<(vval, (vval) -> div vexpr)>
  fun one(v: vval, k: (vval) -> vexpr): div maybe<(vval, (vval) -> div vexpr)>
    deep(0, v).map(fn((w, mk)) (w, fn(x) k(mk(x))))
  fun many(vs: list<vval>, k: (list<vval>) -> vexpr): div maybe<(vval, (vval) -> div vexpr)>
    val found = vs.map-indexed(fn(i, v) (i, deep(0, v))).flatmap(fn((i, r)) match r { Just(p) -> [(i, p)]; Nothing -> [] })
    match found
      Cons((i, (w, mk)), _) -> Just((w, fn(x) k(vs.take(i) ++ [mk(x)] ++ vs.drop(i + 1))))
      Nil -> Nothing
  match e
    Ret(v) -> one(v, Ret)
    Call(f, ts, vs) -> many(vs, fn(ws) Call(f, ts, ws))
    App(f, vs) -> many(vs, fn(ws) App(f, ws))
    Memoize(c, d, k, w) -> one(w, fn(x) Memoize(c, d, k, x))
    _ -> Nothing

// only whole values of named types, whose tags have no offset in an enclosing sum
fun deep(d: int, v: vval): div maybe<(vval, (vval) -> div vval)>
  val is-ptr = match v
    Ptr -> True
    _ -> False
  if d >= 24 && depth(v) > 8 && is-ptr then Just((v, fn(x) x))
  else
    val found = children-v(v).flatmap(fn((w, rebuild)) match deep(d + 1, w) { Just(r) -> [(rebuild, r)]; Nothing -> [] })
    match found
      Cons((rebuild, (u, mk)), _) -> Just((u, fn(x) rebuild(mk(x))))
      Nil -> Nothing

// nesting depth of value constructors
fun depth(v: vval): div int
  match children-v(v)
    Nil -> 0
    ws -> 1 + ws.map(fn((w, _)) depth(w)).foldl(0, max)

// Unboxed children reached through boxed constructors, with typed rebuild functions.
fun children-v(v: vval): list<(vval, (vval) -> vval)>
  match v
    Inj(i, t, w) -> [(w, fn(x) Inj(i, t, x))]
    Tuple(ws) -> ws.map-indexed(fn(i, w) (w, fn(x) Tuple(ws.take(i) ++ [x] ++ ws.drop(i + 1))))
    Ptr(a, w) -> children-a(w).map(fn((u, rebuild)) (u, fn(x) Ptr(a, rebuild(x))))
    Pack(t, ts, w) -> [(w, fn(x) Pack(t, ts, x))]
    TyApp(w, ts) -> [(w, fn(x) TyApp(x, ts))]
    Up(w) -> [(w, Up)]
    _ -> []

fun children-a(v: aval): list<(vval, (vval) -> aval)>
  match v
    InjA(i, a, w) -> children-a(w).map(fn((u, rebuild)) (u, fn(x) InjA(i, a, rebuild(x))))
    Roll(a, w) -> children-a(w).map(fn((u, rebuild)) (u, fn(x) Roll(a, rebuild(x))))
    InjLazy(d, a, w) -> children-a(w).map(fn((u, rebuild)) (u, fn(x) InjLazy(d, a, rebuild(x))))
    Box(w) -> [(w, Box)]
    OpenCon(c, ts, ws) -> ws.map-indexed(fn(i, w) (w, fn(x) OpenCon(c, ts, ws.take(i) ++ [x] ++ ws.drop(i + 1))))
    BoxAt(r, w) -> [(w, fn(x) BoxAt(r, x))]
    _ -> []

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* A-normal form (after `contify`).

  Nested lets are reassociated. Roots are unique throughout a definition, so moving a let
  out of its bound computation cannot capture a variable in its continuation. A test for a
  yield keeps its shape (see `yields`): a let is not moved into or out of the bound
  computation of a result that may yield.

  A let whose bound computation has several tail positions becomes a join point for its
  continuation (a commuting conversion, as in case-of-case):

    let x = case v of { injᵢ y -> eᵢ } in e   ~>   join j(x) = e in case v of { injᵢ y -> eᵢ' }

  where each tail `ret w` of eᵢ becomes `jump j(w)`, and any other tail `t` becomes
  `let x' = t in jump j(x')`. Jumps to the join points of the bound computation stay, as
  their bodies are converted. The join point captures the free variables of the
  continuation (Perceus passes them at the jumps). The conversion is skipped if the bound
  computation binds one of them again, if x is a context, which may need to be unique, or if
  x may be the dummy of a yield.

  This runs after `contify`, as converting the calls of a closure in the tail positions
  would prevent its contification. `simplify` then inlines the joins with a single jump or a
  body that only returns a value (as for `let x = case ... in ret x`), and replaces the jumps with a known argument by the alternative of the join body.
*/
module compiler/lidar/passes/anf

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/passes/common

// `M () NameSupply`
alias ap = <m-reader<()>,m-state<name-supply>,qfail,div>

fun fresh(s: string): ap name
  state(fn(ns) fresh-name-from(s, ns))

pub fun anf-program(prog: program): div (program, list<string>)
  fun one(d: def): <qfail,div> vexpr
    match eval-m({ anf-e(d.body) }, (), fresh-for(d))
      Left(err) -> q-fail(err)
      Right(e) -> e
  per-body(one, prog)

fun anf-e(expr: vexpr): ap vexpr
  val expr' = descend-all(fn(_, e) anf-e(e), expr)
  match expr'
    Let(x, t, e1, e2) -> bind(x, t, e1, e2)
    _ -> expr'

fun bind(x: path, t: vtype, e: vexpr, body: vexpr): ap vexpr
  match e
    Let(y, s, e1, e2) | !(yields(t) || yields(s)) -> { val e2' = bind(x, t, e2, body); Let(y, s, e1, e2') }
    LetGlob(y, h, ts, e1) -> LetGlob(y, h, ts, bind(x, t, e1, body))
    _ ->
      val joinable = match t
        VCtx -> False
        _ -> !yields(t)
      if tail-count(e) > 1 && joinable && fv-e(body).disjoint(set/from-list(binders-e(e))) then
        val j = fresh("join")
        Join(j, [], [(x, Owned, t)], body, to-jumps(j, t, e))
      else Let(x, t, e, body)

// Replace each tail position of an expression by a jump to `j` that passes its result.
fun to-jumps(j: name, t: vtype, expr: vexpr): ap vexpr
  match descend-tails(fn(e) to-jumps(j, t, e), expr)
    Just(e) -> e
    Nothing -> match expr
      Ret(v) -> Jump(j, [], [v])
      _ ->
        val y = root(fresh("res"))
        Let(y, t, expr, Jump(j, [], [Var(y)]))

// One layer of the tail positions of an expression, or `Nothing` if it is a tail itself. A
// jump has none, and a lambda, `gen` and a recursive join point are tails. So is a test for a
// yield: the continuation cannot know its outcome, and `yields` removes the test of a call
// whose result is only reboxed in the bound expression of a let.
fun descend-tails(go: (vexpr) -> e vexpr, expr: vexpr): e maybe<vexpr>
  match expr
    Let(x, t, e1, e2) -> Just(Let(x, t, e1, go(e2)))
    IfYielding -> Nothing
    Jump -> Just(expr)
    Gen -> Nothing
    CastEv -> Nothing
    Total -> Nothing
    JoinRec -> Nothing
    _ | expr.subexprs.is-nil -> Nothing
      | True -> Just(descend-e(fn(p) p, fn(v) v, fn(_, e) go(e), expr))

fun tail-count(e: vexpr): div int
  var n := 0
  match descend-tails(fn(b) { n := n + tail-count(b); b }, e)
    Just -> n
    Nothing -> 1

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Filling the credit of a uniqueness test in its shared branch (after `joinargs`, before
  `expandreuse`).

  The test that makes a credit (Lean's `reset`) leaves it empty in the shared branch. `dropspec`
  makes the test the scope of a join point, which takes the credit (besides the variables that
  it passes on) when `reuse` uses the credit in the join body:

    join j(ȳ,r : ◇n[k; z.contents : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (..; jump j(w̄,no-reuse n [k; z.contents : V]))

  and `reuse` binds it by a `let` (`drop-reuse`):

    let r : ◇n[k; z.contents : V] = if-unique z then (let @ r' = z in ..; ret r')
                                    else (drop z; ret no-reuse n [k; z.contents : V]) in e

  The credit is the one that describes the contents of `z`. If every path of `e` allocates in
  it (`consumed`), the shared branch fills it with a copy of the block of `z` (`[copy-ru]`)
  instead, so that it is full on both paths:

    join j(ȳ,r : ◆n[k; z.contents : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (let @copy c = z in ..; jump j(w̄,c))

  `expandreuse` then tests nothing, and `e` exists once, where Lean copies it into both
  branches (`ExpandResetReuse`). As the copy has the description of the block, code generation
  stores only the fields that change on both paths. The shared path pays for this:

  - the allocation moves before the calls of `e` (`map` without TRMC, for example, allocates
    on the way down);
  - the copy writes the fields that `e` then overwrites;
  - a cold path on which an effect yields may free the block that it just allocated.

  If no allocation keeps a field of `z` (`keeps-field`), the copy preserves nothing: the shared
  branch fills the credit with a fresh block with the header of `z` instead (`[alloc-ru]`), and
  the credit forgets its contents, which the allocations would not use, but keeps its tag:

    join j(ȳ,r : ◆n[k; _ : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (let @alloc c = z in ..; jump j(w̄,c))
*/
module compiler/lidar/passes/fillcredits

import std/data/set
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/passes/common

// `State NameSupply`
alias fc = <m-state<name-supply>,div>

pub fun fillcredits-program(prog: program): div program
  fun one(d: def): div def
    var st := fresh-for(d)
    val body = handle({ fill-e(d.body) })
      fun get() st
      fun put(s) st := s
    d.with-body(body)
  prog(defs = prog.defs.map(one))

fun fresh(): fc path
  state(fn(ns) fresh-path-from("fc", ns))

fun fill-e(expr: vexpr): fc vexpr
  fun default()
    descend-all(fn(_, e) fill-e(e), expr)
  match expr
    Join(j, tvs, ps, e, IsUnique(z, u, s)) ->
      val cands = ps.map-indexed(fn(i, p) (i, p)).flatmap fn((i, (r, m, t)))
        match t
          VReuse(MaybeEmpty, n, p) | describes(z, p) -> [(i, r, m, n, p)]
          _ -> []
      match cands
        Cons((i, r, m, n, p), _) | True ->
          if !consumed(False, r, e) then default() else
            val c = fresh()
            val (t, fill) = filled(z, r, n, p, e, c)
            val ps' = ps.map-indexed(fn(k, b) if k == i then (r, m, t) else b)
            val s' = subst-jump(j, fn(ts, vs) Jump(j, ts, vs.map-indexed(fn(k, v) if k == i then Var(c) else v)), s)
            val e' = fill-e(e)
            val u' = fill-e(u)
            val s'' = fill-e(s')
            Join(j, tvs, ps', e', IsUnique(z, u', fill(s'')))
        _ -> default()
    Let(r, VReuse(MaybeEmpty, n, p), IsUnique(z, u, Drop(z', Ret(NoReuse))), e) | z' == z && describes(z, p) ->
      if !consumed(False, r, e) then default() else
        val c = fresh()
        val u' = fill-e(u)
        val (t, fill) = filled(z, r, n, p, e, c)
        Let(r, t, IsUnique(z, u', fill(Drop(z, Ret(Var(c))))), fill-e(e))
    _ -> default()

// the description of a credit for the block of `z`
fun describes(z: path, p: maybe<contents>): bool
  match p
    Just(Contents(_, Just(Var(x)), _)) -> x == child(z, SContents)
    _ -> False

// The type of the credit `r` of size `n` and description `p` for the block of `z`, filled in the
// shared branch by `c`, and the binding of `c`: a copy of the block if the allocations in `e`
// keep a field of it, and a fresh block with its header otherwise
fun filled(z: path, r: path, n: int, p: maybe<contents>, e: vexpr, c: path): div (vtype, (vexpr) -> vexpr)
  if keeps-field(z, r, e) then (VReuse(Full, n, p), fn(b) CopyRu(z, c, b))
  else (VReuse(Full, n, p.map(fn(Contents(k, _, s)) Contents(k, Nothing, s))), fn(b) AllocRu(z, c, b))

// whether some allocation in the credit `r` keeps a field of the block of `z`: its payload is
// the contents of `z`, or a tuple with a field `z.contents.i` at the index `i` (code generation
// stores only the fields that change), or with an enum constant, which `inline` replaces by the
// old field where the branch proves them equal
fun keeps-field(z: path, r: path, e: vexpr): div bool
  val zc = child(z, SContents)
  fun is-field(i: int, w: vval): bool
    match w
      Var(Path(x, ss)) -> match ss.reverse
        Cons(SField(j), rs) -> j == i && Path(x, rs.reverse) == zc
        _ -> False
      Inj(_, _, UnitV) -> True
      _ -> False
  fun keeps(v: vval): div bool
    match collapse(v)
      Var(y) -> y == zc
      Tuple(ws) -> ws.map-indexed(is-field).any(fn(b) b)
      _ -> False
  allocs-e(r, e).any(keeps)

fun allocs-e(r: path, e: vexpr): div list<vval>
  var acc := []
  descend-e(fn(p) p, fn(v) { acc := acc ++ allocs-v(r, v); v }, fn(_, b) { acc := acc ++ allocs-e(r, b); b }, e)
  acc

fun allocs-v(r: path, v: vval): div list<vval>
  var acc := []
  descend-v(fn(a) { acc := acc ++ allocs-a(r, a); a }, fn(w) { acc := acc ++ allocs-v(r, w); w }, v)
  acc

fun allocs-a(r: path, a: aval): div list<vval>
  match a
    BoxAt(r', v) | r' == r -> Cons(v, allocs-v(r, v))
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ allocs-a(r, b); b }, fn(w) { acc := acc ++ allocs-v(r, w); w }, a)
      acc

// Lean's `consumed`: every path consumes the credit directly, by an allocation in it or (if
// `freeing`) a `free`, and not by passing it on to a join point, function or result. Unlike in
// Lean, a jump to a join point whose body consumes the credit (which it captures) consumes it too,
// as the body runs at most once, and only by a jump. The paths on which an effect yields may
// always free it.
fun consumed(freeing: bool, r: path, expr: vexpr): div bool
  consumed-in(set/empty(), freeing, r, expr)

// `js`: the join points in scope whose bodies consume the credit
fun consumed-in(js: set<name>, freeing: bool, r: path, expr: vexpr): div bool
  fun mentions(e: vexpr): div bool
    fv-e(e).member(r)
  fun direct(stmt: vexpr): div bool
    val vs = statement-values(stmt)
    vs.any(fn(v) boxes-in(r, v)) && !vs.any(fn(v) var-in(r, v))
  fun go(e: vexpr): div bool
    consumed-in(js, freeing, r, e)
  match yielding-alts(expr)
    Just((e, ey)) -> go(e) && consumed-in(js, True, r, ey)
    Nothing -> match expr
      Free(r', e) -> if r' == r then freeing else go(e)
      Let(_, _, e1, e2) ->
        if is-statement(e1) then (if mentions(e1) then direct(e1) else go(e2))
        else !mentions(e1) && go(e2)
      Join(k, _, _, e1, e2) ->
        if mentions(e1) then go(e1) && consumed-in(js.add(k), freeing, r, e2) else go(e2)
      JoinRec(_, ds, e) ->
        if ds.any(fn(d) mentions(d.body)) then ds.all(fn(d) go(d.body)) && consumed-in(js.union(set/from-list(ds.map(fn(d) d.name))), freeing, r, e)
        else go(e)
      IfFull(r') | r' == r -> False
      Jump(k, _, vs) | js.member(k) -> !vs.any(fn(v) var-in(r, v))
      _ ->
        if is-statement(expr) then direct(expr)
        else
          var ok := True
          descend-e(fn(p) p, fn(v) { ok := (ok && !fv-v(v).member(r)); v }, fn(_, e) { ok := (ok && go(e)); e }, expr)
          ok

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

fun statement-values(e: vexpr): div list<vval>
  var acc := []
  descend-e(fn(p) p, fn(v) { acc := acc ++ [v]; v }, fn(_, b) b, e)
  acc

// whether a value allocates in the credit
fun boxes-in(r: path, v: vval): div bool
  var any := False
  descend-v(fn(a) { any := (any || boxes-in-a(r, a)); a }, fn(w) { any := (any || boxes-in(r, w)); w }, v)
  any

fun boxes-in-a(r: path, a: aval): div bool
  match a
    BoxAt(r', v) -> r' == r || boxes-in(r, v)
    _ ->
      var any := False
      descend-a(fn(p) p, fn(b) { any := (any || boxes-in-a(r, b)); b }, fn(w) { any := (any || boxes-in(r, w)); w }, a)
      any

// whether a value uses the credit as a value (and not by allocating in it)
fun var-in(r: path, v: vval): div bool
  match v
    Var(x) -> x == r
    _ ->
      var any := False
      descend-v(fn(a) { any := (any || var-in-a(r, a)); a }, fn(w) { any := (any || var-in(r, w)); w }, v)
      any

fun var-in-a(r: path, a: aval): div bool
  var any := False
  descend-a(fn(p) p, fn(b) { any := (any || var-in-a(r, b)); b }, fn(w) { any := (any || var-in(r, w)); w }, a)
  any

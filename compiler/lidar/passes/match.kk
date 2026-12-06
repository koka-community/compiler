//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Shape boxed dispatch after the ownership passes, without moving or copying
   branch bodies. Exhaustive cases become binary partitions: prefer a boundary
   separating immediates from heap blocks (even for two alternatives), otherwise
   balance by alternative count down to two-way cases.
   Sparse cases can split off a default on one side of a pointer test from the
   alternatives on the other. The default's residual sum keeps its original
   indices; its body is never copied.

   Finally, the tests of a nested pattern are scheduled by level. A chain is a nest
   of tests with two alternatives that share one failure, interleaved with
   the reads that bring their operands into scope: projections,
   dereferences, rolls, unboxes and cases with one alternative. Elaboration reads a
   field where it is first used, but unboxes a payload as soon as its tag is known,
   so the tests of sibling patterns are separated by reads, and the reads of their
   fields by tests. Like Koka's C backend, which tests a pattern one nesting level at
   a time, the steps are ordered by level: the number of tests that a step depends on
   through its bindings. Each level performs the reads that its tests need and then
   the tests, which code generation joins into one condition (`failing-to`), so that
   the C compiler issues their loads together. Reads that no test needs move behind
   the last test. Reads and tests are pure and defined once their operands are in
   scope, and the failure is outside the scope of the chain, so any order that
   respects the bindings is equivalent.
*/
module compiler/lidar/passes/match

import std/data/map
import std/data/set
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/layout
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// `M (Env,Gamma) ()`
alias mt = <m-reader<(env,gamma)>,m-state<()>,qfail,div>

pub fun match-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  fun one(d: def): <qfail,div> def
    match eval-m({ match-e(d.body) }, (env, def-gamma(d)), ())
      Left(err) -> q-fail(err)
      Right(e) -> d.with-body(level-e(reuse-established(def-scope(d), e)))
  per-def(one, prog)

fun match-e(expr: vexpr): mt vexpr
  val e = typed-children(match-e, expr)
  match e
    CaseA(v, alts, def) ->
      val (_, g) = ask()
      match infer-var(g, v)
        A(ASum(ts)) -> partition(v, ts, alts.sort-on-tag, def)
        _ -> e
    _ -> e

// a stable sort on the constructor index
fun sort-on-tag(alts: list<(int,path,vexpr)>): list<(int,path,vexpr)>
  fun insert(a: (int,path,vexpr), xs: list<(int,path,vexpr)>): list<(int,path,vexpr)>
    match xs
      Cons(b, xs') -> if a.fst < b.fst then Cons(a, xs) else Cons(b, insert(a, xs'))
      Nil -> [a]
  alts.foldr([], insert)

fun partition(v: path, ts: list<(int,atype)>, alts: list<(int,path,vexpr)>, def: maybe<(path,vexpr)>): div vexpr
  val selected = alts.map(fn((i, _, _)) i)
  fun is-selected(i: int): bool
    selected.any(fn(j) j == i)
  // A sparse default must fit wholly on one side of a pointer test, so that
  // its body is not copied.
  fun can-split(k: int): div bool
    match def
      Nothing -> True
      Just ->
        val ls = ts.take-while(fn((i, _)) i < k)
        val rs = ts.drop(ls.length)
        val pointer = match (shape-is-heap(ASum(ls)), shape-is-heap(ASum(rs)))
                        (Just(l), Just(r)) -> l != r
                        _ -> False
        fun defaults(ss: list<(int,atype)>): bool
          ss.all(fn((i, _)) !is-selected(i))
        fun matched(ss: list<(int,atype)>): bool
          ss.all(fn((i, _)) is-selected(i))
        pointer && ((defaults(ls) && matched(rs)) || (matched(ls) && defaults(rs)))
  match (alts, def)
    (Nil, Just((d, e))) -> rename-e(map/empty().set(d, v), e)
    _ -> match split-at-index(ts).list.filter(can-split)
      [k] ->
        val ls = ts.take-while(fn((i, _)) i < k)
        val rs = ts.drop(ls.length)
        val left = alts.take-while(fn((i, _, _)) i < k)
        val right = alts.drop(left.length)
        fun default-for(ss: list<(int,atype)>): maybe<(path,vexpr)>
          if ss.any(fn((i, _)) !is-selected(i)) then def else Nothing
        val x = child(v, SLo)
        val y = child(v, SHi)
        val e1 = partition(x, ls, left, default-for(ls))
        val e2 = partition(y, rs, right, default-for(rs))
        SplitA(v, k, (x, e1), (y, e2))
      _ -> name-children(CaseA(v, alts, def))

// Only contiguous groups preserve the runtime tag order. A pointer split is
// useful when there is exactly one change of representation; otherwise use a
// balanced tree, without guessing which constructors are hot.
fun split-at-index(ts: list<(int,atype)>): div maybe<int>
  fun at(i: int): int
    match ts.drop(i)
      Cons((k, _), _) -> k
      Nil -> impossible("compiler/lidar/passes/match/split-at-index: out of range")
  val balanced = if ts.length > 2 then Just(at(ts.length / 2)) else Nothing
  val shapes = ts.map(fn((_, a)) shape-is-heap(a))
  if shapes.any(is-nothing) then balanced
  else match shapes.map(fn(s) s.default(False))
    Cons(b, bs) ->
      val same = bs.take-while(fn(c) c == b)
      val rest = bs.drop(same.length)
      if !rest.is-nil && rest.all(fn(c) c != b) then Just(at(1 + same.length)) else balanced
    Nil -> balanced

// Partitioning changes the paths of branch binders. A continuation may already
// destructure that same variable; select its established alternative instead of
// binding the path twice.
fun reuse-established(scope: common/scope, e: vexpr): div vexpr
  match known-alt(scope, e)
    Just -> reuse-established(scope, reuse-children(scope, e))
    Nothing ->
      fun branch(xs: list<path>, b: vexpr): div vexpr
        reuse-established(bind-scope(e, xs, scope), b)
      // only the captures of a closure are in scope in its body
      fun value(v: vval): div vval
        map-lams(fn(ps, _, b) { val fvs = fv-e(b); reuse-established(scope-of(ps.map(fn((x, _, _)) x)).union(scope.filter-keys(fn(k) fvs.member(k))), b) }, v)
      descend-e(fn(p) p, value, branch, e)

fun filter-keys(m: map<path,a>, keep: (path) -> bool): map<path,a>
  map/from-list(m.list.filter(fn((k, _)) keep(k)))

// test levels

// a read or a test, with its binders and free variables
struct op
  is-test: bool
  build: (vexpr) -> vexpr
  binds: list<path>
  uses: set<path>

fun level-e(expr: vexpr): div vexpr
  match chain(expr)
    Just((failure, ops, body)) ->
      val failure' = level-e(failure)
      schedule(ops.map(fn(o) o(failure')), level-e(body))
    Nothing -> map-all(fn(_, e) level-e(e), expr)

// A chain of at least two tests, starting at a test. Its steps still need the failure.
fun chain(expr: vexpr): div maybe<(vexpr, list<(vexpr) -> div op>, vexpr)>
  fun try(sides: list<test-side>): div maybe<(vexpr, list<(vexpr) -> div op>, vexpr)>
    match sides
      Nil -> Nothing
      Cons(s, rest) ->
        val (y, failure) = s.other
        if fv-e(failure).list.any(fn(z) z.within(y)) then try(rest)
        else
          val (ops, body) = collect(failure, s.taken.snd)
          if ops.any(fn(o) o(failure).is-test) then Just((failure, Cons(fn(f) test(s, f), ops), body)) else try(rest)
  try(test-sides(expr))

// the steps up to the first expression that is neither a read nor a test with this failure
fun collect(failure: vexpr, expr: vexpr): div (list<(vexpr) -> div op>, vexpr)
  fun then-step(o: (vexpr) -> div op, next: vexpr): div (list<(vexpr) -> div op>, vexpr)
    val (ops, body) = collect(failure, next)
    (Cons(o, ops), body)
  match read-step(expr)
    Just((x, build, next)) -> then-step(fn(_) make-op(False, build, [x]), next)
    Nothing -> match failing-to(failure, expr)
      Just(s) -> then-step(fn(f) test(s, f), s.taken.snd)
      Nothing -> ([], expr)

fun test(s: test-side, failure: vexpr): div op
  make-op(True, fn(success) (s.rebuild)(success, failure), [s.taken.fst])

fun make-op(is-test: bool, build: (vexpr) -> vexpr, xs: list<path>): div op
  Op(is-test, build, xs, fv-e(build(Unreachable(Nothing, VUnit))))

// Reads of variables cannot fail, call, yield, force or allocate.
fun read-step(expr: vexpr): maybe<(path, (vexpr) -> vexpr, vexpr)>
  match expr
    Proj(Var(z), i, x, b) -> Just((x, fn(b') Proj(Var(z), i, x, b'), b))
    Deref(Var(z), x, b) -> Just((x, fn(b') Deref(Var(z), x, b'), b))
    Unroll(v, x, b) -> Just((x, fn(b') Unroll(v, x, b'), b))
    Unbox(v, x, b) -> Just((x, fn(b') Unbox(v, x, b'), b))
    CaseA(v, [(i, x, b)], Nothing) -> Just((x, fn(b') CaseA(v, [(i, x, b')], Nothing), b))
    _ -> Nothing

// Level by level: the reads that the tests of a level need first needed there, then those
// tests, each in its original order; finally the reads that no test needs.
fun schedule(ops: list<op>, body: vexpr): div vexpr
  val n = ops.length
  val idx = list(0, n - 1)
  fun op-at(i: int): op
    match ops.drop(i)
      Cons(o, _) -> o
      Nil -> impossible("compiler/lidar/passes/match/schedule: out of range")
  fun deps(i: int): list<int>
    val o = op-at(i)
    list(0, i - 1).filter(fn(j) op-at(j).binds.any(fn(b) o.uses.list.any(fn(u) u.within(b))))
  // each step's level and the reads it needs, computed in order: a step depends only on earlier ones
  val (levels, reads) = idx.foldl(([], [])) fn((ls, rs), i)
    fun level-of(j: int): int
      ls.drop(j).head.default(0)
    fun reads-of(j: int): set<int>
      rs.drop(j).head.default(set/empty())
    val ds = deps(i)
    val l = ds.map(fn(j) level-of(j) + (if op-at(j).is-test then 1 else 0)).foldl(0, max)
    val r = unions(ds.filter(fn(j) !op-at(j).is-test).map(fn(j) reads-of(j).add(j)))
    (ls ++ [l], rs ++ [r])
  fun level(i: int): int
    levels.drop(i).head.default(0)
  val tests = idx.filter(fn(i) op-at(i).is-test)
  fun needed(i: int): list<int>
    tests.filter(fn(t) reads.drop(t).head.default(set/empty()).member(i)).map(level)
  fun minimum(ns: list<int>): maybe<int>
    match ns
      Nil -> Nothing
      Cons(m, ms) -> Just(ms.foldl(m, min))
  val top = tests.map(level).foldl(0, max)
  val order = list(0, top).flatmap(fn(k) idx.filter(fn(i) !op-at(i).is-test && minimum(needed(i)).default(-1) == k) ++ tests.filter(fn(t) level(t) == k))
              ++ idx.filter(fn(i) !op-at(i).is-test && needed(i).is-nil)
  order.foldr(body, fn(i, b) (op-at(i).build)(b))

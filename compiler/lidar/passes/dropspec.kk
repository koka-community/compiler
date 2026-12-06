//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Drop specialization (after Perceus, before reuse).

  Perceus takes the descendants of the contents of a box `z` that it gives up by duplicating them
  and dropping the box:

    dup x₁; ..; dup xₙ; drop z; e

  If the box is unique, the dups and the drop cancel out: the descendants are taken without
  reference counting, and the block becomes a reuse credit, which still contains them. The
  other descendants of the contents are dropped, and the block is freed. Both branches leave
  the descendants owned, and continue at a join point:

    join j() = e
    if-unique z then (let @ r' = z in drop ..; free r'; jump j())
    else (dup x₁; ..; dup xₙ; drop z; jump j())

  The shared branch is the original code. If `e` allocates a block of the same size, `reuse`
  passes the credit to the join point instead of freeing it.

  As in Koka's Parc, a descendant that is under a pointer in the contents is duplicated in the
  unique branch as well, and the box on the way to it is dropped, which is specialized in turn: the
  unique branch of a nested pattern reuses the inner block too.
*/
module compiler/lidar/passes/dropspec

import std/data/map
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// `M (Env,Gamma) NameSupply`
alias ds = <m-reader<(env,gamma)>,m-state<name-supply>,qfail,div>

fun fresh(s: string): ds path
  state(fn(ns) fresh-path-from("ds" ++ s, ns))

fun bind(bs: list<(path,ty)>, action: () -> ds a): ds a
  val (env, g) = ask()
  val g' = bind-all(bs, g)
  local(fn(_) (env, g'), action)

fun with-gamma(g: gamma, action: () -> ds a): ds a
  val (env, _) = ask()
  local(fn(_) (env, g), action)

pub fun dropspec-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  fun one(d: def): <qfail,div> vexpr
    match eval-m({ ds-e(d.body) }, (env, def-gamma(d)), fresh-for(d))
      Left(err) -> q-fail(err)
      Right(e) -> e
  per-body(one, prog)

fun ds-e(expr: vexpr): ds vexpr
  val (_, g) = ask()
  match transfer-of(g, expr)
    Just((others, inside, z, s, e)) ->
      match inside.map(fn(x) way-to(child(z, SContents), inside, x)).sequence
        Just(ways) -> compose(others.map(fn(x) fn(b) Dup(1, x, b)))(specialize(zip(inside, ways), z, s, e))
        Nothing -> typed-children(ds-e, expr)
    Nothing -> typed-children(ds-e, expr)

fun sequence(xs: list<maybe<a>>): maybe<list<a>>
  match xs
    Cons(Just(x), xs') -> match sequence(xs')
      Just(ys) -> Just(Cons(x, ys))
      Nothing -> Nothing
    Cons(Nothing, _) -> Nothing
    Nil -> Just([])

// The dups of descendants of the contents of a box `z` (among other dups) that Perceus makes
// before it drops `z`, a heap block, with the type of the contents.
fun transfer-of(g: gamma, expr: vexpr): div maybe<(list<path>, list<path>, path, vtype, vexpr)>
  fun dups-then-drop(e: vexpr): maybe<(list<path>, path, vexpr)>
    match e
      Dup(1, x, e') -> match dups-then-drop(e')
        Just((xs, z, r)) -> Just((Cons(x, xs), z, r))
        Nothing -> Nothing
      Drop(z, e') -> Just(([], z, e'))
      _ -> Nothing
  match dups-then-drop(expr)
    Just((xs, z, e)) ->
      val p = child(z, SContents)
      val inside = xs.filter(fn(x) x.within(p))
      val others = xs.filter(fn(x) !x.within(p))
      if inside.is-nil then Nothing
      else match run-q({ val s = box-contents(infer-a-var(g, z)); reuse-size(s); s })
        Right(s) -> Just((others, inside, z, s, e))
        Left -> Nothing
    Nothing -> Nothing

// How the unique branch takes a duplicated descendant of the contents
type way
  Moved              // passed on
  Covered            // duplicated, as a descendant of another duplicated one
  Under(q: path, b: path)   // duplicated, under a pointer in the contents: the pointer and the
                            // box on the way (its dereference, through destructurings that keep it)

// the way of a duplicated descendant `x` of the contents `p` with duplicated descendants `xs`, unless
// there is no box on the way to it under a pointer.
fun way-to(p: path, xs: list<path>, x: path): maybe<way>
  if xs.any(fn(y) y != x && x.within(y)) then Just(Covered)
  else
    val steps = steps-from(p, x)
    val pre = steps.take-while(fn(s) s != SDeref)
    match steps.drop(pre.length)
      Nil -> Just(Moved)
      rest ->
        val bs = rest.take-while(fn(s) s != SContents)
        match rest.drop(bs.length)
          Cons -> Just(Under(pre.foldl(p, child), (pre ++ bs).foldl(p, child)))
          Nil -> Nothing

// In the unique branch, a descendant under a pointer is duplicated, and its box is dropped after
// the dups of its descendants (so that the drop is specialized as well).
fun specialize(ways: list<(path,way)>, z: path, s: vtype, e: vexpr): ds vexpr
  val (_, g) = ask()
  val j = state(fn(ns) fresh-name-from("dsj", ns))
  val p = child(z, SContents)
  val r = child(z, SCredit)
  val moved = ways.flatmap(fn((x, w)) match w { Moved -> [x]; _ -> [] })
  val unders = ways.flatmap(fn((_, w)) match w { Under(q, b) -> [(q, b)]; _ -> [] })
  val covered : list<kont> = ways.flatmap(fn((x, w)) match w { Covered -> [fn(k) Dup(1, x, k)]; _ -> [] })
  fun dups(b: path): list<kont>
    ways.flatmap(fn((x, w)) match w { Under(_, b') | b' == b -> [fn(k) Dup(1, x, k)]; _ -> [] })
  val g' = unbox-ru-gamma(g, z)
  val boxes : list<kont> = unders.map(snd).nub.map(fn(b) { val ds = dups(b); fn(k) compose(ds)(Drop(b, k)) })
  val rest = compose(covered)(compose(boxes)(Free(r, Jump(j, [], []))))
  val taken = with-gamma(g', { drop-except(moved ++ unders.map(fst).nub, p, s, rest) })
  val unique = ds-e(UnboxRu(z, taken))
  val shared = compose(ways.map(fn((x, _)) fn(k) Dup(1, x, k)))(Drop(z, Jump(j, [], [])))
  val body = ds-e(e)
  Join(j, [], [], body, IsUnique(z, unique, shared))

// Drop `v : t` except for its descendants `xs`, which the unique branch passes on.
fun drop-except(xs: list<path>, v: path, t: vtype, e: vexpr): ds vexpr
  val (env, g) = ask()
  if xs.any(fn(x) v.within(x)) then e
  elif !xs.any(fn(x) x.within(v)) then
    val sc = scope-of(g.keys)
    drop-value(fn(ty) trivial-ty(env, ty), { fresh("d") }, sc, v, V(t), e)
  else match t
    VProd ->
      val fields = fields-at(v, t)
      val body = bind(fields.map(fn((y, _, s)) (y, V(s))), { fields.reverse.foldl(e, fn(rest, (y, _, s)) drop-except(xs, y, s, rest)) })
      project-all(scope-of(g.keys), v, fields, body)
    _ ->
      val ys = g.list.flatmap fn((y, ty))
        match ty
          V(s) | y.within(v) && steps-from(v, y).length == 1 && xs.any(fn(x) x.within(y)) -> [(y, s)]
          _ -> []
      match ys
        [(y, s)] -> drop-except(xs, y, s, e)
        _ -> q-fail("cannot drop the rest of " ++ v.show)

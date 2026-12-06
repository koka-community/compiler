//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Join sinking (before `joinargs`).

  A join point is moved into a subexpression of its scope as long as that subexpression
  contains all of its jumps. The match compiler defines the join of a guard's fall-through
  after the whole match, outside the branch that binds the variables passed to it:

    join j(x) = e1 in case z of { injᵢ y -> ... jump j(y) ... jump j(y) ...; ... }

  becomes

    case z of { injᵢ y -> join j(x) = e1 in ... jump j(y) ... jump j(y) ...; ... }

  so that `joinargs` can make the invariant argument `y` a capture (and a credit keeps its
  description in the join body). A recursive join point is sunk in the same way, so that
  `joinargs` can capture a borrowed variable that the branch of its entry jumps binds.

  A join point stays outside the binders of the free variables of its body and of the paths
  that its body binds (a path is bound at most once in a scope), and outside a join that it
  jumps to or that shadows it.
*/
module compiler/lidar/passes/sinkjoins

import std/data/set
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/passes/common

pub fun sinkjoins-program(prog: program): div program
  prog(defs = prog.defs.map(fn(d) d.with-body(sj-e(d.body))))

fun sj-e(expr: vexpr): div vexpr
  // the paths whose binders a join point stays outside of
  fun fixed(ps: list<(path,mode,vtype)>, e1: vexpr): div set<path>
    fv-e(e1).difference(set/from-list(ps.map(fn((x, _, _)) x))).union(set/from-list(binders-e(e1)))
  match expr
    Join(j, tvs, ps, e1, e2) ->
      val e1' = sj-e(e1)
      sink([j], fixed(ps, e1'), [e1'], fn(b) Join(j, tvs, ps, e1', b), sj-e(e2))
    JoinRec(t, ds, e) ->
      val ds' = ds.map(fn(d) JoinDef(d.name, d.tvars, d.params, sj-e(d.body)))
      sink(ds'.map(fn(d) d.name), unions(ds'.map(fn(d) fixed(d.params, d.body))), ds'.map(fn(d) d.body), fn(b) JoinRec(t, ds', b), sj-e(e))
    _ -> map-all(fn(_, e) sj-e(e), expr)

// define the join points `js` with the paths `fixed` (their free variables and the paths that
// their bodies bind) and bodies (`point(e)` defines them around `e`) in the innermost
// subexpression of `e` that contains every jump to them and binds none of `fixed`
fun sink(js: list<name>, fixed: set<path>, bodies: list<vexpr>, point: (vexpr) -> vexpr, e: vexpr): div vexpr
  fun jumps-in(sub: vexpr): div bool
    js.any(fn(j) !jump-args(j, sub).is-nil)
  fun outside(ks: list<name>): div bool
    ks.all(fn(k) !js.any(fn(j) j == k)) && ks.all(fn(k) bodies.all(fn(b) jump-args(k, b).is-nil))
  val movable = match e
    Join(k) -> outside([k])
    JoinRec(_, ds) -> outside(ds.map(fn(d) d.name))
    _ -> True
  var subs := []
  descend-e(fn(p) p, fn(v) v, fn(xs, sub) { if jumps-in(sub) then subs := subs ++ [xs]; sub }, e)
  match subs
    [xs] | movable && xs.all(fn(x) !fixed.member(x)) ->
      descend-e(fn(p) p, fn(v) v, fn(_, sub) if jumps-in(sub) then sink(js, fixed, bodies, point, sub) else sub, e)
    _ -> point(e)

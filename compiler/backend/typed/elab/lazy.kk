//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Koka's conventions for lazy types: the functions that evaluate them (for `passes/lazy`),
// and its tests of WHNF.
module compiler/backend/typed/elab/lazy

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-prim
import compiler/kind/newtypes
import compiler/type/type
import compiler/lidar/syntax
import compiler/lidar/env
import compiler/lidar/traversal
import compiler/backend/typed/elab/type-info
import compiler/backend/typed/elab/monad

pub fun lazy-funs(nt: newtypes, tdefs: type-defs): <div,exn> lazies
  val lenv = Env(tdefs, map/empty(), map/empty())
  fun fun-name(info: data-info, stem: string): exn name
    info.name.qualifier.qualify(lazy-name(info, stem))
  val infos = nt.list.filter-map fn((_, info))
    match tdefs.lookup(info.name)
      Just(td) -> match try-q({ lazy-sides(lenv, ACon(info.name, td.params.map(AVar))) })
        Just((thunks, _)) -> Just((info, td.params, thunks))
        Nothing -> Nothing
      Nothing -> Nothing
  val cons = infos.flatmap fn((info, tvs, thunks))
    list(0, info.constrs.length - 1).zip(info.constrs).filter-map fn((tag, ci))
      if is-lazy-indirect-con-name(ci.name) then Nothing
      else match thunks.find(fn((t, _)) t == tag)
        Just((_, ABox(s))) -> match (try-q({ reuse-size(s) }), try-q({ con-field-types(nt, tvs.map(AVar), ci) }))
          (Just(n), Just(fs)) -> Just((fun-name(info, ci.name.unqualify.show), (tag, n, fs)))
          _ -> Nothing
        _ -> Nothing
  Lazies(map/from-list(cons),
         set/from-list(infos.map(fn((info, _, _)) fun-name(info, "eval-locked"))),
         map/from-list(infos.filter-map(fn((info, _, _)) lazy-indirect-index(info).map(fn(tag) (info.name, tag)))))

// Tests of WHNF (`[if-whnf]`). Koka tests a lazy value `x` with `datatype-(ptr-)is-whnf(x, tag)`,
// after the lets of its tag argument, and a case on the result, with the join points of its
// match in between. The test becomes `[if-whnf]` on `x`. `paths` resolves a test or a match
// of `x` inside another test of `x`, as its binders are then in scope.
pub fun whnf-tests(expr: vexpr): elab vexpr
  fun descend()
    descend-all(fn(_, e) whnf-tests(e), expr)
  match expr
    Let(b, _, e, body) -> match (whnf-test(e), joins-to(body))
      (Just((x, pre)), Just((joins, b', alts))) | b == b' -> match alts.sort-by-index
        [(_, _, e0), (_, _, e1)] ->
          val d = fresh("d")
          val r = fresh("r")
          val s = fresh("whnf")
          val l = fresh("delay")
          val e1' = whnf-tests(e1)
          val e0' = whnf-tests(e0)
          val test = Deref(Var(x), d, Unroll(d, r, IfWhnf(r, (s, e1'), (l, e0'))))
          val joins' = joins.map(fn((j, tvs, ps, e2)) (j, tvs, ps, whnf-tests(e2)))
          val expr' = pre(joins'.foldr(test, fn((j, tvs, ps, e2), acc) Join(j, tvs, ps, e2, acc)))
          if fv-e(expr').member(b) then descend() else expr'
        _ -> descend()
      _ -> descend()
    _ -> descend()

fun sort-by-index(alts: list<(int,path,vexpr)>): list<(int,path,vexpr)>
  match alts
    [(i, y, e), (j, z, f)] | j < i -> [(j, z, f), (i, y, e)]
    _ -> alts

// the test of `x`, after the lets of its tag argument
fun whnf-test(e: vexpr): maybe<(path, (vexpr) -> vexpr)>
  match e
    Call(f, [_], [Var(x), _]) | f == nameLazyIsWhnf || f == nameLazyPtrIsWhnf -> Just((x, id))
    Let(y, t, e1, e2) -> whnf-test(e2).map(fn((x, pre)) (x, fn(body) Let(y, t, e1, pre(body))))
    _ -> Nothing

// the join points before the case on the result of the test
fun joins-to(e: vexpr): maybe<(list<(name,list<tvar>,list<(path,mode,vtype)>,vexpr)>, path, list<(int,path,vexpr)>)>
  match e
    Join(j, tvs, ps, e1, e2) -> joins-to(e2).map(fn((js, y, alts)) (Cons((j, tvs, ps, e1), js), y, alts))
    CaseV(Var(y), alts) -> Just(([], y, alts))
    _ -> Nothing

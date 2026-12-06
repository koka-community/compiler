//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Invariant join arguments (the last pass).

  An owned join parameter that receives the same variable at every jump is removed, and
  the join body captures that variable instead (`[join]`). A credit then keeps its
  description in the join body, so code generation can omit the stores of unchanged fields
  when it reuses the credit.

  The variable must be in scope at the join point and not be bound in its body or scope:
  every jump then passes the same one. No path below it may be in scope at the join point,
  as the body would bind that path again when it reads the parameter. It is captured for
  one parameter only: two parameters that receive it hold two references (the jumps
  duplicate it), and the body would bind the same paths of both. A field that the branches read themselves is first
  brought into scope: elaboration reads a field where it is used, and `paths` merges the
  reads only within a scope, before `contify` makes the join point. When every binder of
  the variable in the scope of the join is a borrowed `[proj]` of the same variable in scope
  at the join point, that read moves to just before it. It cannot fail, and the variable it
  reads is live there, as the branches read it.

  A credit that `reuse` asks for has no description. If the jumps pass different credits
  with the same declared description, or empty ones (which satisfy every description), the
  parameter gets that description, so the join body can still omit the stores: for example,
  the shared continuation of two branches that both took the block of the same box. Its
  names must be in scope at the join point, as substitution does not follow a name out of
  its scope (such as `z.contents` before the `[bunbox]` of `z`); `sinkjoins` moves a join
  into the branch that binds the box.

  A recursive join point can only capture borrowed variables (`[join-rec]`): a borrowed
  parameter becomes a capture when every entry jump (from the scope or the other bodies of
  its group) passes the same variable and every jump in its body passes the parameter itself. The variable must be in scope at the join point
  and not be bound in the body or scope, and its type must not mention the type parameters
  of the join point. It is then borrowed or trivial there, as the jumps in the scope are
  tail calls that lend it.

  In a lambda, a variable is not captured if fields of it are bound outside the lambda:
  substitution names the fields of a captured variable by those paths, and the closure would
  then capture both the variable and its fields. Nor is a persistent variable (`[let-glob]`)
  captured, as the body would count it where it counted the parameter.
*/
module compiler/lidar/passes/joinargs

import std/data/map
import std/data/set
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/passes/common

pub fun joinargs-program(prog: program): div program
  prog(defs = prog.defs.map(fn(d) d.with-body(ja-e(declared(d.body), set/empty(), def-scope(d), d.body))))

// the declared descriptions of the credits that join parameters and `let`s bind in a
// definition (its binders are fresh), and its persistent variables
struct declared
  credits: map<path,maybe<contents>>
  persistent: set<path>

fun declared(expr: vexpr): div declared
  Declared(credited(expr), let-globs(expr))

fun credited(expr: vexpr): div map<path,maybe<contents>>
  fun credits(ps: list<(path,mode,vtype)>): map<path,maybe<contents>>
    map/from-list(ps.flatmap(fn((x, _, t)) match t { VReuse(_, _, p) -> [(x, p)]; _ -> [] }))
  val here = match expr
    Join(_, _, ps) -> credits(ps)
    JoinRec(_, ds) -> ds.foldl(map/empty(), fn(acc, d) acc.union(credits(d.params)))
    Let(x, VReuse(_, _, p)) -> map/empty().set(x, p)
    _ -> map/empty()
  var acc := map/empty()
  descend-all(fn(_, e) { acc := acc.union(credited(e)); e }, expr)
  here.union(acc)

// the i-th arguments of the given jumps
fun column(jas: list<list<vval>>, i: int): list<vval>
  jas.flatmap(fn(vs) vs.drop(i).take(1))

fun all-var(vs: list<vval>, y: path): div bool
  vs.all(fn(v) v == Var(y))

fun same-desc(a: maybe<contents>, b: maybe<contents>): div bool
  match (a, b)
    (Just(c), Just(d)) -> c == d
    (Nothing, Nothing) -> True
    _ -> False

// `outer` are the paths bound outside the innermost lambda
fun ja-e(decl: declared, outer: set<path>, scope: common/scope, expr: vexpr): div vexpr
  // only the captures are in scope in the body of a lambda (`[lam]`): substitution must not
  // reuse the outer fields of a captured variable that the body destructures itself
  fun lam-scope(ps: list<(path,mode,vtype)>, e: vexpr): div common/scope
    val fvs = fv-e(e)
    scope-of(ps.map(fn((x, _, _)) x)).union(map/from-list(scope.list.filter(fn((k, _)) fvs.member(k))))
  fun capturable(y: path): bool
    !below-any(decl.persistent, y)
  // the descendants of a path follow it in the order of paths
  fun fields-outside(y: path): bool
    !outer.after-while(y, fn(z) z.within(y)).is-nil
  // a descendant of `y` is in scope: the body would bind it again when it reads the parameter
  fun read-in(sc: common/scope, y: path): bool
    !sc.after-while(y, fn(z) z.within(y)).is-nil
  match expr
    // a borrowed parameter that the entry jumps (from the scope and the other bodies of the
    // group) pass the same variable to, and the jumps in its body the parameter itself
    JoinRec(t, ds, e0) ->
      val ds1 = ds.map(fn(d) JoinDef(d.name, d.tvars, d.params, ja-e(decl, outer, scope-of(d.params.map(fn((x, _, _)) x)), d.body)))
      val e0' = ja-e(decl, outer, scope, e0)
      val bound = set/from-list(Cons(e0', ds1.map(fn(d) d.body)).flatmap(binders-e))
      fun invariant(tvs: list<tvar>, (x, m, t1): (path,mode,vtype), vs: list<vval>, ws: list<vval>): div maybe<path>
        match (m, vs)
          (Borrowed, Cons(Var(y), _)) ->
            if all-var(vs, y) && all-var(ws, x) && scope.lookup(y).is-just && !read-in(scope, y) && !bound.member(y)
               && !fields-outside(y) && capturable(y) && t1.ftv.all(fn(a) !tvs.any(fn(b) b == a))
              then Just(y) else Nothing
          _ -> Nothing
      fun ys-of(d: join-def): div list<maybe<path>>
        val entries = Cons(e0', ds1.filter(fn(d') !(d'.name == d.name)).map(fn(d') d'.body)).flatmap(fn(e) jump-args(d.name, e))
        val inner = jump-args(d.name, d.body)
        once(d.params.map-indexed(fn(i, p) invariant(d.tvars, p, column(entries, i), column(inner, i))))
      val yss = ds1.map(ys-of)
      fun uncaptured(e: vexpr): div vexpr
        zip(ds1, yss).foldr(e, fn((d, ys), b) subst-jump(d.name, fn(ts, vs) Jump(d.name, ts, kept(ys, vs)), b))
      val ds2 = zip(ds1, yss).map fn((d, ys))
        val (ps', body) = capture(scope, d.params, ys, d.body)
        JoinDef(d.name, d.tvars, ps', uncaptured(body))
      JoinRec(t, ds2, uncaptured(e0'))
    Join(j, tvs, ps, e1, e0) ->
      val e1' = ja-e(decl, outer, scope-of(ps.map(fn((x, _, _)) x)).union(scope), e1)
      val e0' = ja-e(decl, outer, scope, e0)
      val jas0 = jump-args(j, e0')
      val binders1 = binders-e(e1')
      val binders0 = binders-e(e0')
      // the reads of fields that every jump passes to an owned parameter
      val hoisted = ps.map-indexed(fn(i, p) (p, column(jas0, i))).flatmap fn(((_, m, _), vs))
        match (m, vs)
          (Owned, Cons(Var(y), _)) ->
            if !all-var(vs, y) || scope.lookup(y).is-just || binders1.any(fn(b) b == y) then []
            else match reads-of(y, e0')
              Cons((p, i), rs') ->
                if rs'.all(fn((p', i')) p' == p && i' == i) && (rs'.length + 1) == binders0.filter(fn(b) b == y).length && scope.lookup(p).is-just
                  then [(y, p, i)] else []
              Nil -> []
          _ -> []
      val e2' = unread(set/from-list(hoisted.map(fn((y, _, _)) y)), e0')
      val scope' = scope-of(hoisted.map(fn((y, _, _)) y)).union(scope)
      val bound = set/from-list(binders1 ++ binders-e(e2'))
      val jas = jump-args(j, e2')
      // for each parameter, the variable that every jump passes to it
      fun invariant((_, m, _): (path,mode,vtype), vs: list<vval>): div maybe<path>
        match (m, vs)
          (Owned, Cons(Var(y), _)) ->
            if all-var(vs, y) && scope'.lookup(y).is-just && !read-in(scope', y) && !bound.member(y) && !fields-outside(y) && capturable(y)
              then Just(y) else Nothing
          _ -> Nothing
      val ys = once(ps.map-indexed(fn(i, p) invariant(p, column(jas, i))))
      fun desc-of(v: vval): maybe<contents>
        match v
          Var(y) -> decl.credits.lookup(y).default(Nothing)
          _ -> Nothing
      fun is-no-reuse(v: vval): bool
        match v
          NoReuse -> True
          _ -> False
      fun in-scope(Contents(_, v, _): contents): div bool
        match v
          Just(w) -> fv-v(w).list.all(fn(z) scope'.lookup(z).is-just)
          Nothing -> True
      // the description of every credit that the jumps pass to a credit without one
      fun describe((x, m, t): (path,mode,vtype), vs: list<vval>): div (path,mode,vtype)
        match t
          VReuse(f, n, Nothing) -> match vs.filter(fn(v) !is-no-reuse(v)).map(desc-of)
            Cons(Just(d), qs) ->
              if qs.all(fn(q) same-desc(q, Just(d))) && in-scope(d) then (x, m, VReuse(f, n, Just(d))) else (x, m, t)
            _ -> (x, m, t)
          _ -> (x, m, t)
      val (ps', body) = capture(scope', ps.map-indexed(fn(i, p) describe(p, column(jas, i))), ys, e1')
      val join = Join(j, tvs, ps', body, subst-jump(j, fn(ts, vs) Jump(j, ts, kept(ys, vs)), e2'))
      hoisted.foldr(join, fn((y, p, i), b) Proj(Var(p), i, y, b))
    _ -> descend-e(fn(p) p, fn(v) lams-v(fn(ps, _, e) ja-e(decl, set/from-list(scope.keys), lam-scope(ps, e), e), v),
                   fn(xs, e) ja-e(decl, outer, bind-scope(expr, xs, scope), e), expr)

// the join body captures the variable `y` instead of each parameter with `Just(y)`, which
// the parameters no longer contain
fun capture(scope: common/scope, ps: list<(path,mode,vtype)>, ys: list<maybe<path>>, body: vexpr): div (list<(path,mode,vtype)>, vexpr)
  val ps' = kept(ys, ps)
  val sub : map<path,vval> = map/from-list(zip(ps, ys).flatmap(fn(((x, _, _), my)) match my { Just(y) -> [(x, Var(y))]; Nothing -> [] }))
  (ps', subst-e-in(scope-of(ps'.map(fn((x, _, _)) x)).union(scope), fn(p) value-at(sub, p), body))

// capture a variable for its first parameter only: the parameters hold separate references,
// and the paths that the body binds of them would be bound twice
fun once(ys: list<maybe<path>>): list<maybe<path>>
  fun go(seen: set<path>, zs: list<maybe<path>>): list<maybe<path>>
    match zs
      Cons(Just(y), zs') | !seen.member(y) -> Cons(Just(y), go(seen.add(y), zs'))
      Cons(_, zs') -> Cons(Nothing, go(seen, zs'))
      Nil -> Nil
  go(set/empty(), ys)

// the arguments of the parameters that are not captured
fun kept(ys: list<maybe<path>>, vs: list<a>): list<a>
  zip(vs, ys).filter(fn((_, y)) y.is-nothing).map(fst)

// the variable and field of each borrowed `[proj]` that binds `y`
fun reads-of(y: path, expr: vexpr): div list<(path,int)>
  val here = match expr
    Proj(Var(p), i, x) | x == y -> [(p, i)]
    _ -> []
  var acc := []
  descend-all(fn(_, e) { acc := acc ++ reads-of(y, e); e }, expr)
  here ++ acc

// remove the `[proj]`s that bind the variables `ys`
fun unread(ys: set<path>, expr: vexpr): div vexpr
  match expr
    Proj(_, _, x, e) | ys.member(x) -> unread(ys, e)
    _ -> map-all(fn(_, e) unread(ys, e), expr)

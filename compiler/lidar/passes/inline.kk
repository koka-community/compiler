//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Inlining of structural values (the last pass).

  A structural value (variables, pairs, injections, `()` and literals) is rebuilt from its
  children at no cost, so `let x = ret v` becomes `e[x := v]`, at any type and however often `x`
  is used: a destructuring of `x` is that of `v`, which selects its alternative. A descendant of `x` is the descendant of `v` at its steps
  (`value-at`). A name denotes the same value in the whole definition, so the substitution
  applies everywhere, including the descriptions that name `x` out of its scope.

  Afterwards the payload of a `box@r` names the same values as the description of `r`, so
  code generation compares them syntactically to omit the stores of unchanged fields. It runs
  after `joinargs`, so that a captured variable is inlined into the join body as well.

  In an enum alternative, a reused payload can name its old enum field instead of the
  equal constructor constant. Only variables still in scope are used; enum values carry no ownership. Descriptions
  and the checking rules stay unchanged.

  Bindings that keep a literal dereference named are retained, preserving its operand
  path without introducing a fresh root, and so are those of values that are duplicated as
  a whole (`[dup]` takes a variable). Existentials are not inlined: unpacking a known
  `pack` would substitute its types. Nor is a value that names a persistent variable
  (`[let-glob]`) or one below it: the variable that it is bound to is counted.
*/
module compiler/lidar/passes/inline

import std/data/map
import std/data/set
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// the structural values bound by lets
alias values = map<path,vval>

pub fun inline-program(prog: program): div (program, list<string>)
  val inlined = prog(defs = prog.defs.map(inline-def))
  val env = env-of(inlined)
  fun one(d: def): <qfail,div> vexpr
    match eval-m({ reuse-e(d.body) }, (env, def-gamma(d), map/empty()), ())
      Left(err) -> q-fail(err)
      Right(e) -> e
  per-body(one, inlined)

fun inline-def(d: def): div def
  val (all-vals, scruts, split-boxes) = values-e(d.body)
  fun variable(v: vval): bool
    match v
      Var -> True
      _ -> False
  // Keep a binding if substituting it would turn a variable dereference into
  // a literal dereference: its operand must remain a path, rather than become
  // a fresh root. The C compiler can still propagate the literal.
  val kept = set/from-list(scruts.list.flatmap(fn(x) match known(all-vals, x) { Just(v) | !variable(v) -> [root-of(x)]; _ -> [] }))
  // Taking a box removes its path from scope. Keep separate roots when inlining
  // would give another binder that same path: it may still be used after the take,
  // including as a capture of a join reached from the unique branch.
  fun resolved(x: path): div path
    match known(all-vals, x)
      Just(Var(y)) -> y
      _ -> x
  val taken = set/from-list(split-boxes.list.map(resolved))
  val aliases : map<path,set<path>> = binders-e(d.body).foldl(map/empty()) fn(m, x)
    val y = resolved(x)
    if taken.member(y) then m.set(y, m.lookup(y).default(set/empty()).add(x)) else m
  val separate = if taken.is-empty || all-vals.is-empty then set/empty()
                 else set/from-list(aliases.values.filter(fn(xs) xs.size > 1).flatmap(fn(xs) xs.list.map(root-of)))
  val globs = let-globs(d.body)
  val excluded = kept.union(separate)
  val vals : values = map/from-list(all-vals.list.filter(fn((x, v)) !excluded.member(x) && !fv-v(v).list.any(fn(y) below-any(globs, y))))
  fun sub(x: path): div maybe<vval>
    known(vals, x)
  val body = subst-e-in(def-scope(d), sub, inline-e(vals, d.body))
  match d
    DefFun(n, tvs, ps, q, r, _, inl, pa) -> DefFun(n, tvs, ps.map(fn((x, m, t)) (x, m, subst-vtype(sub, t))), q, subst-vtype(sub, r), body, inl, pa)
    DefVal(n, tvs, init, t, _) -> DefVal(n, tvs, init, subst-vtype(sub, t), body)

fun root-of(Path(n, _): path): path
  root(n)

// the value of a variable, in terms of variables that are not inlined
fun known(vals: values, x: path): div maybe<vval>
  value-at(vals, x).map(fn(v) resolve(vals, v))

fun resolve(vals: values, v: vval): div vval
  match v
    Var(y) -> known(vals, y).default(v)
    _ -> descend-v(fn(a) a, fn(w) resolve(vals, w), v)

fun structural(v: vval): div bool
  match v
    Var -> True
    Tuple(ws) -> ws.all(structural)
    Inj(_, _, w) -> structural(w)
    UnitV -> True
    Lit -> True
    _ -> False

fun values-e(expr: vexpr): div (values, set<path>, set<path>)
  val here = match expr
    Let(x, _, Ret(v)) -> if structural(v) then (map/empty().set(x, v), set/empty(), set/empty()) else (map/empty(), set/empty(), set/empty())
    Deref(Var(x)) -> (map/empty(), set/empty().add(x), set/empty())
    Dup(_, x) -> (map/empty(), set/empty().add(x), set/empty())
    UnboxRu(x) -> (map/empty(), set/empty(), set/empty().add(x))
    Lock(x) -> (map/empty(), set/empty(), set/empty().add(x))
    _ -> (map/empty(), set/empty(), set/empty())
  var acc := here
  fun add((v2, s2, b2): (values, set<path>, set<path>))
    val (v1, s1, b1) = acc
    acc := (v1.union(v2), s1.union(s2), b1.union(b2))
  descend-all(fn(_, e) { add(values-e(e)); e }, expr)
  acc

// remove the lets of the inlined values, and the forms that use them as a whole
fun inline-e(vals: values, expr: vexpr): div vexpr
  fun default()
    map-all(fn(_, e) inline-e(vals, e), expr)
  match expr
    Let(x, _, _, e) | vals.lookup(x).is-just -> inline-e(vals, e)
    Proj(Var(z), _, _, e) -> match known(vals, z)
      Just(Tuple) -> inline-e(vals, e)
      _ -> default()
    CaseV(Var(z), alts) -> match known(vals, z)
      Just(Inj(i)) -> match alts.filter(fn((j, _, _)) j == i)
        Cons((_, _, e), _) -> inline-e(vals, e)
        Nil -> default()
      _ -> default()
    _ -> default()

// The enum facts are local to a branch, unlike the structural lets above.
alias ir = <m-reader<(env,gamma,values)>,m-state<()>,qfail,div>

// In an alternative of a case on an enum, the enum is known.
fun reuse-e(expr: vexpr): ir vexpr
  val (env, g, facts) = ask()
  fun under(g': gamma, e: vexpr): ir vexpr
    local(fn(_) (env, g', facts), { reuse-e(e) })
  val enum-of = match expr
    CaseV(Var(z)) -> match run-q({ infer-var(g, z) })
      Right(V(t)) -> if enum-type(t) then Just((z, t)) else Nothing
      _ -> Nothing
    _ -> Nothing
  match (enum-of, expr)
    (Just((z, t)), CaseV(zv, alts)) ->
      fun alt((i, x, e): (int, path, vexpr)): ir (int, path, vexpr)
        val r = (env, g.set(x, V(VUnit)), facts.set(z, Inj(i, t, UnitV)))
        (i, x, local(fn(_) r, { reuse-e(e) }))
      CaseV(zv, alts.map(alt))
    _ -> descend-typed(env, g, reuse-v, under, expr)

fun enum-type(t: vtype): div bool
  match t
    VSum(ts) -> !ts.is-nil && ts.all(fn((_, s)) s == VUnit)
    _ -> False

fun reuse-v(v: vval): ir vval
  descend-v(reuse-a, reuse-v, v)

fun reuse-a(a: aval): ir aval
  match a
    BoxAt(r, v) ->
      val (_, g, facts) = ask()
      val v' = reuse-v(v)
      match infer-var(g, r)
        V(VReuse(_, _, Just(Contents(_, Just(old), _)))) -> BoxAt(r, restore(g, facts, old, v'))
        _ -> BoxAt(r, v')
    Lam(ps, r, e) ->
      val (env, g, _) = ask()
      val g' = lam-gamma(ps, e, g)
      Lam(ps, r, local(fn(_) (env, g', map/empty()), { reuse-e(e) }))
    _ -> descend-a(fn(p) p, reuse-a, reuse-v, a)

// Prefer the old field's variable only where the branch proves it equals the new constant.
// Description names may be out of scope, and must not become runtime uses.
fun restore(g: gamma, facts: values, old: vval, new: vval): div vval
  val proven = match old
    Var(x) -> match g.lookup(x)
      Just(V(t)) -> enum-type(t) && (match facts.lookup(x) { Just(f) -> f == new; Nothing -> False })
      _ -> False
    _ -> False
  if proven then old
  else match new
    Tuple(ws) ->
      val xs = list(0, ws.length - 1).map(fn(i) project(old, [SField(i, pos-field(i))]))
      if xs.all(is-just) then Tuple(zip(xs, ws).map(fn((x, w)) restore(g, facts, x.default(w), w))) else new
    _ -> new

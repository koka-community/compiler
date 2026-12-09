//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Compilation of pattern matching to one-level single-scrutinee matches.

  Rows without a refutable pattern in the column that is matched are copied into
  every branch, so the body of each guard becomes a join point: a local function
  that is only called in tail position. It is defined before the match, so the
  variables of the patterns of its row that it uses are passed as arguments (its
  parameters are fresh), and it captures the other free variables. It is
  polymorphic in the existentials of the patterns of its row, which are only
  unpacked before the jumps. Elaboration
  turns these into `Join` and `Jump`; `simplify` inlines those with a single jump.

  The rows after a guard that can fail are matched again wherever the guard ends
  up. If that duplicates tests, they become a join point of their own instead
  (`fallback`), which every failure of the rows before jumps to.

  Koka's test for a yield, `match yielding() { True -> e₃; False -> e₂ }`, is already a
  one-level match: it stays a match on `yielding()` (without the unused aliases of its
  patterns), which elaboration turns into `[if-yielding]`.
*/
module compiler/backend/typed/elab/match

import std/core/undiv
import std/data/set
import compiler/common/name
import compiler/common/name-prim
import compiler/common/unique
import compiler/kind/newtypes
import compiler/type/type
import compiler/type/typevar
import compiler/core/core
import compiler/core/corevar
import compiler/backend/typed/elab/common

alias bind = (t-name,t-name)
alias row = (list<bind>,list<pattern>,list<guard>)
alias mt = <unique,div,exn>

pub fun match-core(nt: newtypes, core: core): mt core
  core(defs = core.defs.map(fn(dg) match-def-group(nt, dg)))

fun match-def-group(nt: newtypes, dg: def-group): mt def-group
  match dg
    DefRec(defs) -> DefRec(defs.map(fn(d) match-def(nt, d)))
    DefNonRec(d) -> DefNonRec(match-def(nt, d))

fun match-def(nt: newtypes, d: def): mt def
  d(defExpr = match-expr(nt, d.defExpr))

fun match-expr(nt: newtypes, expr: expr): mt expr
  fun go(e: expr): mt expr
    match-expr(nt, e)
  match expr
    Lam(pars, eff, body) -> Lam(pars, eff, go(body))
    App(f, args) -> App(go(f), args.map(go))
    TypeLam(tvs, e) -> TypeLam(tvs, go(e))
    TypeApp(e, tps) -> TypeApp(go(e), tps)
    Let(dgs, body) -> Let(dgs.map(fn(dg) match-def-group(nt, dg)), go(body))
    Case(scruts, brs) -> match (scruts, match scruts { [scrut] -> yield-test(scrut, brs); _ -> Nothing })
      ([scrut], Just(ybrs)) -> Case([scrut], ybrs.map(fn(b) match-branch(nt, b)))
      _ ->
        val scruts' = scruts.map(go)
        val brs' = brs.map(fn(b) match-branch(nt, b))
        val tp = expr.type-of
        match-case(Menv(nt, tp, unreachable(tp)), scruts', brs')
    _ -> expr

pub fun is-expr-true(e: expr): bool
  match e
    Con(c) -> c.get-name == nameTrue
    _ -> False

// the branches of a test for a yield, with their patterns `True`, `False` or `_`
fun yield-test(scrut: expr, brs: list<branch>): div maybe<list<branch>>
  fun pat(e: expr, p: pattern): div maybe<pattern>
    match p
      PatVar(x, q) -> if free-locals(e).member(x) then Nothing else pat(e, q)
      PatCon(pattern = Nil) -> Just(p)
      PatWild -> Just(p)
      _ -> Nothing
  fun simple(b: branch): div maybe<branch>
    match b
      Branch([p], [Guard(t, e)]) | is-expr-true(t) -> pat(e, p).map(fn(p') Branch([p'], [Guard(t, e)]))
      _ -> Nothing
  match scrut
    App(f, []) | is-prim(nameYielding, f) ->
      val bs = brs.map(simple)
      if bs.all(is-just) then Just(bs.filter-map(id)) else Nothing
    _ -> Nothing

fun match-branch(nt: newtypes, Branch(pats, guards): branch): mt branch
  Branch(pats, guards.map(fn(Guard(t, e)) Guard(match-expr(nt, t), match-expr(nt, e))))

// the result type and the result when no row matches
struct menv
  nt: newtypes
  tp: type/ktype
  failure: expr

fun match-case(env: menv, scruts: list<expr>, brs: list<branch>): mt expr
  val bxs = scruts.map(scrut-var)
  val rows = brs.map(join-branch)
  val body = match-rows(env, bxs.map(snd), rows)
  make-let(bxs.flatmap(fst), body)

fun match-rows(env: menv, xs: list<t-name>, rows: list<(list<def-group>,row)>): mt expr
  fun with-joins(rs: list<(list<def-group>,row)>, e: expr): expr
    make-let(rs.flatmap(fst), e)
  fun can-fail((_, (_, _, guards)): (list<def-group>,row)): bool
    !guards.any(fn(g) is-expr-true(g.test))
  val tree = with-joins(rows, compile(env, xs, rows.map(snd)))
  match list(0, rows.length - 2).zip(rows.init).find(fn((_, r)) can-fail(r))
    Nothing -> tree
    Just((k, _)) ->
      val pre = rows.take(k + 1)
      val post = rows.drop(k + 1)
      val (jdef, jump) = close-join([], set/empty(), match-rows(env, xs, post.pretend-decreasing))
      val shared = with-joins(pre, make-let([jdef], compile(env(failure = jump), xs, pre.map(snd))))
      if tests(shared) < tests(tree) then shared else tree

fun tests(expr: expr): div int
  match expr
    Lam(_, _, e) -> tests(e)
    App(f, args) -> Cons(f, args).map(tests).sum
    TypeLam(_, e) -> tests(e)
    TypeApp(e, _) -> tests(e)
    Let(dgs, e) -> dgs.flatten.map(fn(d) tests(d.defExpr.pretend-decreasing)).sum + tests(e)
    Case(ss, brs) -> 1 + ss.map(tests).sum + brs.map(fn(b) b.guards.map(fn(g) tests(g.test.pretend-decreasing) + tests(g.body.pretend-decreasing)).sum).sum
    _ -> 0

fun unreachable(tp: type/ktype): expr
  Var(TName(name-unreachable, tp), InfoNone)

fun join-branch(Branch(pats, guards): branch): mt (list<def-group>,row)
  val exs = pats.flatmap(pat-existentials)
  val bound = pats.foldl(set/empty(), fn(s, p) s.union(p.bound-vars))
  val jgs = guards.map(fn(g) join-guard(exs, bound, g))
  (jgs.flatmap(fst), ([], pats, jgs.map(snd)))

fun join-guard(exs: list<type-var>, bound: set<t-name>, Guard(test, body): guard): mt (list<def-group>,guard)
  fun is-atom(e: expr): bool
    match e
      Var -> True
      ELit -> True
      Con -> True
      TypeApp(e', _) -> is-atom(e')
      App -> impossible-message(e).is-just   // `[unreachable]`
      _ -> False
  if is-atom(body) then ([], Guard(test, body))
  else
    val (jdef, jump) = close-join(exs, bound, body)
    ([jdef], Guard(test, jump))

// abstracts over the existentials `exists` that are free in the body, and over the variables
// `bound` by the patterns that it uses
fun close-join(exs: list<type-var>, bound: set<t-name>, body: expr): mt (def-group, expr)
  val j = unique-name("join")
  val ftvs = body.free-type-vars
  val tvs = exs.filter(fn(tv) ftvs.member(tv))
  val xs = free-locals(body).tnames-list.filter(fn(x) bound.member(x))
  val ps = xs.map(fn(x) fresh-var(x.tNameType))
  val lam = add-type-lambdas(tvs, Lam(ps, typeTotal, zip(xs, ps.map(fn(p) Var(p, InfoNone))) |-> body))
  (DefNonRec(make-def(j, lam)), App(make-type-app(Var(TName(j, lam.type-of), InfoNone), tvs.map(TVar)), xs.map(fn(x) Var(x, InfoNone))))

fun pat-existentials(pat: pattern): div list<type-var>
  match pat
    PatCon(pattern = ps, kexists = exs) -> exs ++ ps.flatmap(pat-existentials)
    PatVar(_, p) -> pat-existentials(p)
    _ -> []

fun scrut-var(e: expr): mt (list<def-group>, t-name)
  match e
    Var(x) -> ([], x)
    _ ->
      val x = fresh-var(e.type-of)
      ([DefNonRec(make-def(x.get-name, e))], x)

fun fresh-var(tp: type/ktype): mt t-name
  TName(unique-name("m"), tp)

fun compile(env: menv, xs: list<t-name>, rows: list<row>): mt expr
  match rows
    Nil -> env.failure
    Cons(_, rest) ->
      val rows' = rows.map(fn(r) strip-vars(xs, r))
      match rows'
        Cons((binds, pats, guards), _) -> match list(0, pats.length - 1).zip(pats).find(fn((_, p)) is-refutable(p))
          Nothing ->
            val fallback = compile(env, xs, rest)
            guard-chain(binds, guards, fallback)
          Just((i, _)) -> switch(env, xs, i, rows')
        Nil -> env.failure

// `strip-vars` appends bindings in pattern order, with outer nodes before their
// children. Preserve that order when their field getters become IR projections.
fun bind-defs(binds: list<bind>): mt list<def-group>
  binds.map(fn((y, x)) DefNonRec(make-def(y.get-name, Var(x, InfoNone))))

fun strip-vars(xs: list<t-name>, (binds, pats, guards): row): row
  fun strip(x: t-name, p: pattern): (list<bind>, pattern)
    match p
      PatVar(y, q) ->
        val (bs, q') = strip(x, q)
        (Cons((y, x), bs), q')
      _ -> ([], p)
  val bps = zip(xs, pats).map(fn((x, p)) strip(x, p))
  (binds ++ bps.flatmap(fst), bps.map(snd), guards)

fun is-refutable(p: pattern): bool
  match p
    PatWild -> False
    _ -> True

// Like Koka's C backend (`gen-guard`), a pattern variable is bound where it is first needed:
// before the test that uses it, or at the start of the body
fun guard-chain(binds: list<bind>, guards: list<guard>, fallback: expr): mt expr
  match guards
    Nil -> fallback
    Cons(Guard(test, body), gs) ->
      val (test-binds, body-binds, rest) = split-binds(binds, test, body)
      if is-expr-true(test) then make-let(bind-defs(body-binds), body)
      else make-let(bind-defs(test-binds),
                    Case([test], [Branch([patTrue], [Guard(exprTrue, make-let(bind-defs(body-binds), body))]),
                                  Branch([PatWild], [Guard(exprTrue, guard-chain(rest, gs, fallback))])]))

// the binds that a test uses, those that only its body uses, and those left for the next guard.
// Koka names every pattern (`@pat`), mostly without using it.
fun split-binds(binds: list<bind>, test: expr, body: expr): mt (list<bind>, list<bind>, list<bind>)
  val ft = free-locals(test)
  val fb = free-locals(body)
  val test-binds = binds.filter(fn((y, _)) ft.member(y))
  val rest = binds.filter(fn((y, _)) !ft.member(y))
  (test-binds, rest.filter(fn((y, _)) fb.member(y)), rest)

fun switch(env: menv, xs: list<t-name>, i: int, rows: list<row>): mt expr
  val x = xs[i].default(TName(name-unreachable, env.tp))
  val heads = rows.filter-map(fn((_, ps, _)) match ps[i] { Just(p) | is-refutable(p) -> Just(p); _ -> Nothing }).foldl([], fn(acc, p) if acc.any(fn(q) same-head(q, p)) then acc else acc ++ [p])
  val brs = heads.map(fn(p) specialize(env, xs, i, rows, p))
  val def = if complete(env.nt, heads) then [] else default-branch(env, xs, i, rows)
  Case([Var(x, InfoNone)], brs ++ def)

fun same-head(p1: pattern, p2: pattern): bool
  match (p1, p2)
    (PatCon(c1), PatCon(c2)) -> c1.get-name == c2.get-name
    (PatLit(l1), PatLit(l2)) -> l1 == l2
    _ -> False

fun replace-at(xs: list<a>, i: int, ys: list<a>): list<a>
  xs.take(i) ++ ys ++ xs.drop(i + 1)

fun specialize(env: menv, xs: list<t-name>, i: int, rows: list<row>, p: pattern): mt branch
  match p
    PatCon(c, _, repr, targs, exs, tres, info, skip) ->
      val ys = targs.map(fresh-var)
      val xs' = replace-at(xs, i, ys)
      // the branch binds the existentials of p
      fun rename-exs(q: pattern, (bs, ps, gs): row): mt row
        val s = new/sub(zip(pat-exists(q), exs).filter(fn((a, b)) a.tid != b.tid).map(fn((a, b)) (a, TVar(b))))
        (bs.map(fn((y, x)) (s |-> y, s |-> x)), s |-> ps, s |-> gs)
      fun spec-row((bs, ps, gs): row): mt maybe<row>
        match ps[i]
          Just(PatWild) -> Just((bs, replace-at(ps, i, list(1, ys.length).map(fn(_) PatWild)), gs))
          Just(q) | same-head(p, q) -> Just(rename-exs(q, (bs, replace-at(ps, i, sub-patterns(q)), gs)))
          _ -> Nothing
      val rows' = rows.filter-map(spec-row)
      val body = compile(env, xs', rows'.pretend-decreasing)
      Branch([PatCon(c, ys.map(fn(y) PatVar(y, PatWild)), repr, targs, exs, tres, info, skip)], [Guard(exprTrue, body)])
    PatLit ->
      val rows' = rows.filter-map fn((bs, ps, gs))
        match ps[i]
          Just(q) | !is-refutable(q) || same-head(p, q) -> Just((bs, drop-at(i, ps), gs))
          _ -> Nothing
      val body = compile(env, drop-at(i, xs), rows'.pretend-decreasing)
      Branch([p], [Guard(exprTrue, body)])
    _ -> impossible("compiler/backend/typed/elab/match/specialize: unexpected pattern")

// the constructors that are left out fail. They can be unreachable: the rows after a guard
// (the fallback of `match-rows`) need not be exhaustive, as they are only matched where it fails.
fun default-branch(env: menv, xs: list<t-name>, i: int, rows: list<row>): mt list<branch>
  val rows' = rows.filter-map fn((bs, ps, gs))
    match ps[i]
      Just(q) | !is-refutable(q) -> Just((bs, drop-at(i, ps), gs))
      _ -> Nothing
  val body = compile(env, drop-at(i, xs), rows'.pretend-decreasing)
  [Branch([PatWild], [Guard(exprTrue, body)])]

fun complete(nt: newtypes, heads: list<pattern>): bool
  match heads
    Cons(PatCon(info = info), _) -> match nt.lookup-any(info.typeName)
      Just(di) -> !di.is-open && heads.length == di.constrs.length
      Nothing -> False
    _ -> False

fun drop-at(i: int, xs: list<a>): list<a>
  xs.take(i) ++ xs.drop(i + 1)

fun pat-exists(p: pattern): list<type-var>
  match p
    PatCon(kexists = exs) -> exs
    _ -> []

fun sub-patterns(p: pattern): list<pattern>
  match p
    PatCon(pattern = ps) -> ps
    _ -> []

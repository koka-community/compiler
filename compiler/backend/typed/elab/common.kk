//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Internal names and structural queries shared by the Core-to-typed-IR passes.
module compiler/backend/typed/elab/common

import std/data/map
import std/data/set
import std/core/undiv
import compiler/common/name
import compiler/common/name-prim
import compiler/core/core

// marks an impossible alternative in Core; elaboration turns it into `[unreachable]`
pub val name-unreachable: name = new-hidden-name("typed-unreachable")

// the message of a call of `std/core/debug/impossible` with literal arguments, as the call
// prints it: elaboration turns the call into `[unreachable]` with this message
pub fun impossible-message(expr: expr): maybe<string>
  fun is-con(n: name, e: expr): bool
    match e
      Con(c) -> c.get-name == n
      TypeApp(e', _) -> is-con(n, e'.pretend-decreasing)
      _ -> False
  fun optional(e: expr): maybe<string>
    match e
      App(c, [ELit(LitString(msg))]) | is-con(nameOptional, c) -> Just(msg)
      _ | is-con(nameOptionalNone, e) -> Just("?")   // the default of `impossible`
      _ -> Nothing
  match expr
    App(f, [opt, ELit(LitString(file-line))]) | is-prim(nameImpossible, f) ->
      optional(opt).map(fn(msg) file-line ++ ": impossible:" ++ msg)
    _ -> Nothing

// `std/core/hnd/yielding-non-final`, which tests the yield flag like `yielding`
pub val name-yielding-non-final: name = nameCoreHnd.qualify("yielding-non-final".new-name)

pub fun is-join-name(x: name): bool
  x.hidden/starts-with("join")

pub fun is-value-expr(expr: expr): div bool
  match expr
    Var -> True
    ELit -> True
    Con -> True
    Lam -> True
    TypeLam(_, e) -> is-value-expr(e)
    TypeApp(e, _) -> is-value-expr(e)
    App(f, args) -> match identity-cast(expr)
      Just(arg) -> is-value-expr(arg.pretend-decreasing)
      Nothing -> is-con-expr(f) && args.all(is-value-expr)
    _ -> False

// The argument of `.open` or an identity external (`is-identity-fun`, also
// `.open(cast-ev1)`), which changes at most the effects in the type of its argument.
// `core/simplify` erases these applications for the other backends.
pub fun identity-cast(expr: expr): maybe<expr>
  match expr
    App(f, [arg]) | is-identity-fun(f) -> Just(arg)
    _ -> Nothing

// `.open` or an identity external (`inline "#1"`, such as `unsafe-total-cast` or
// `pretend-decreasing`), or one applied to another (`.open(cast-ev1)`): applied to one
// argument, it changes at most the effects in its type.
fun is-identity-fun(f: expr): bool
  match f
    TypeApp(Var(_, InfoExternal("#1")), _) -> True
    TypeApp(Var(g), _) -> g.get-name == nameEffectOpen
    App(g, [h]) -> is-identity-fun(g) && is-identity-fun(h)
    _ -> False

// a primitive, possibly under an identity external (such as `.open(yielding)`)
pub fun is-prim(n: name, f: expr): bool
  match f
    Var(g) -> g.get-name == n
    TypeApp(g, _) -> is-prim(n, g)
    _ -> match identity-cast(f)
      Just(g) -> is-prim(n, g.pretend-decreasing)
      Nothing -> False

pub fun is-con-expr(e: expr): bool
  match e
    Con -> True
    TypeApp(e', _) -> is-con-expr(e')
    _ -> False

// `core/ctail` plugs and extends a context in place (`kk_cctx_apply_linear` and
// `kk_cctx_extend_linear`) where it knows the context to be unique
pub fun is-linear-context-prim(f: expr): bool
  match f
    TypeApp(g, _) -> is-linear-context-prim(g)
    Var(g, InfoExternal(fmt)) | (g.get-name == nameCCtxApply || g.get-name == nameCCtxExtend) -> fmt.contains("_linear(")
    _ -> match identity-cast(f)
      Just(g) -> is-linear-context-prim(g.pretend-decreasing)
      Nothing -> False

// whether an expression tests the yield flag, outside of its lambdas (but in the bodies of its
// join points)
pub fun tests-yield(expr: expr): div bool
  fun bound(d: def): expr
    match d.defExpr
      Lam(_, _, body) | is-join-name(d.def-name) -> body
      e -> e
  match expr
    App(f, args) -> is-prim(nameYielding, f) || is-prim(name-yielding-non-final, f) || Cons(f, args).any(tests-yield)
    TypeLam(_, e) -> tests-yield(e)
    TypeApp(e, _) -> tests-yield(e)
    Let(dgs, e) -> tests-yield(e) || dgs.flatten.any(fn(d) tests-yield(bound(d)))
    Case(es, brs) -> es.any(tests-yield) || brs.any(fn(b) b.guards.any(fn(g) tests-yield(g.test) || tests-yield(g.body)))
    _ -> False

// The variables whose contexts are plugged or extended in place, directly or by a join point
// that they are passed to (pattern matching passes the free variables of a shared branch).
pub fun linear-contexts(expr: expr): div set<name>
  linear-in(map/empty(), expr)

// `js`: the positions of the parameters of each join point in scope that are linear
fun linear-in(js: map<name,list<int>>, expr: expr): div set<name>
  fun go(e: expr): div set<name>
    linear-in(js, e)
  match expr
    App(f, Cons(Var(x), args)) | is-linear-context-prim(f) -> set/unions(args.map(go)).add(x.get-name)
    App(Var(j), args) | js.contains(j.get-name) ->
      val is = js.lookup(j.get-name).default([])
      val passed = list(0, args.length - 1).zip(args).filter-map fn((i, a))
        match a
          Var(x) | is.any(fn(k) k == i) -> Just(x.get-name)
          _ -> Nothing
      set/unions(Cons(set/from-list(passed), args.map(go)))
    App(f, args) -> set/unions(Cons(f, args).map(go))
    Lam(_, _, e) -> go(e)
    TypeLam(_, e) -> go(e)
    TypeApp(e, _) -> go(e)
    Let(Nil, e) -> go(e)
    Let(Cons(DefNonRec(Def(j, _, Lam(pars, _, body))), dgs), e) | is-join-name(j) ->
      val linear = linear-in(js, body)
      val is = list(0, pars.length - 1).zip(pars).filter-map(fn((i, p)) if linear.member(p.get-name) then Just(i) else Nothing)
      pars.foldl(linear, fn(s, p) s.remove(p.get-name)).union(linear-in(js.set(j, is), Let(dgs, e)))
    Let(Cons(dg, dgs), e) -> set/unions(Cons(go(Let(dgs, e)), dg.flatten.map(fn(d) go(d.defExpr))))
    Case(es, brs) -> set/unions(es.map(go) ++ brs.flatmap(fn(b) b.guards.flatmap(fn(g) [go(g.test), go(g.body)])))
    _ -> set/empty()

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// The elaboration effect: a reader of its environment, a state, and failure.
module compiler/backend/typed/elab/monad

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/kind/newtypes
import compiler/type/type
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/build
import compiler/backend/typed/elab/type-info

// `holes`: the variables bound to the parts of a constructor context under construction:
// a value that contains the hole, or (`Nothing`) the address of the hole. They are not bound
// in the IR; their uses become parts of a `ctx` value.
// `result`: the type at which an expression in tail position is elaborated (`with-result`).
// `binders`: the types of the binders of locals, whose uses may have other effects, and
// which may be `V?` where the Koka type is `V` (a result that may be the dummy of a yield).
// `sigs`: the signatures of the globals, by their Koka names.
// `types`: the datatypes of the program and its imports.
// `externs`: the externals in scope. `trusted`: whether a `V?` is used as a `V` without a
// test for null (`coerce/extract-null`).
pub struct eenv
  nt: newtypes
  types: type-defs
  locals: name-set
  tvars: set<tvar>
  sigs: name-map<sig>
  holes: name-map<maybe<vval>>
  fields: name-map<(kont,vval)>
  result: vtype
  binders: name-map<vtype>
  externs: name-set
  trusted: bool

// `token`: the current effect token, if the expression is token-threaded (see "The effect
// token" in `syntax`). Elaboration follows the order of evaluation: a call takes the token,
// and a binder of the result of a call sets the next one.
// `sigs`: the signatures of the globals used so far, by their Koka names.
pub struct est
  uniq: int
  sigs: name-map<sig>
  notes: list<string>
  token: maybe<path>

pub alias elab = <m-reader<eenv>,m-state<est>,qfail,div,exn>

pub fun env(): elab eenv
  ask()

pub fun with-locals(xs: list<name>, action: () -> elab a): elab a
  local(fn(e: eenv) e(locals = xs.foldl(e.locals, fn(s, x) s.add(x)),
                fields = xs.foldl(e.fields, fn(m, x) m.remove(x)),
                binders = xs.foldl(e.binders, fn(m, x) m.remove(x))), action)

// locals with the types of their binders
pub fun with-typed-locals(xs: list<(name,vtype)>, action: () -> elab a): elab a
  with-locals(xs.map(fst), { local(fn(e: eenv) e(binders = map/from-list(xs).union(e.binders)), action) })

// Pattern-field getters are emitted at each use, rather than eagerly at the
// match. `paths` subsequently reuses already established canonical components.
pub fun with-fields(fs: list<(name,(kont,vval))>, action: () -> elab a): elab a
  with-locals(fs.map(fst), { local(fn(e: eenv) e(fields = map/from-list(fs).union(e.fields)), action) })

pub fun with-hole(x: name, v: maybe<vval>, action: () -> elab a): elab a
  local(fn(e: eenv) e(holes = e.holes.set(x, v)), action)

// the result type of the expressions in tail position
pub fun with-result(t: vtype, action: () -> elab a): elab a
  local(fn(e: eenv) e(result = t), action)

pub fun result(): elab vtype
  asks(fn(e) e.result)

pub fun with-tvars(tvs: list<tvar>, action: () -> elab a): elab a
  local(fn(e: eenv) e(tvars = tvs.foldl(e.tvars, fn(s, tv) s.add(tv))), action)

pub fun fresh-name(s: string): elab name
  state(fn(st: est) (new-hidden-name(s ++ st.uniq.show), st(uniq = st.uniq + 1)))

// the IR variable of a Koka local
pub fun root-of(n: name): path
  root(n)

pub fun fresh(s: string): elab path
  root-of(fresh-name(s))

pub fun record-sig(n: name, s: sig): elab ()
  modify(fn(st: est) if st.sigs.contains(n) then st else st(sigs = st.sigs.set(n, s)))

pub fun note(msg: string): elab ()
  modify(fn(st: est) st(notes = st.notes ++ [msg]))

pub fun vt(tp: type/ktype): elab vtype
  elab-type(env().nt, tp)

pub fun current-token(): elab maybe<path>
  gets(fn(st: est) st.token)

pub fun set-token(k: maybe<path>): elab ()
  modify(fn(st: est) st(token = k))

// The current token, which the caller consumes. Code without a token takes one only inside a
// `[total]` region (`region`).
pub fun take-token(): elab (kont, vval)
  match current-token()
    Just(k) ->
      set-token(Nothing)
      (id, Var(k))
    Nothing -> q-fail("a token is needed in code without one")

// the token argument of a call, if the callee takes one (`take-token`)
pub fun take-token-if(b: bool): elab (kont, list<vval>)
  if b then
    val (k, v) = take-token()
    (k, [v])
  else (id, [])

// an elaboration with the current token `k`, after which the token is what it was before
pub fun token-in(k: maybe<path>, action: () -> elab a): elab a
  val old = current-token()
  set-token(k)
  val x = action()
  set-token(old)
  x

// An expression at the type `result` that takes a token: in code without one, it is a
// `[total]` region, whose body has a token and its result type with a token.
pub fun region(action: () -> elab vexpr): elab vexpr
  match current-token()
    Just -> action()
    Nothing ->
      val k = fresh("k")
      val r = result()
      Total(k, token-in(Just(k), { with-result(with-token(r), action) }))

// a branch, which starts with the current token, as do the other branches
pub fun branch(action: () -> elab a): elab a
  token-in(current-token(), action)

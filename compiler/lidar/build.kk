//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Builders for typed IR expressions and values.
module compiler/lidar/build

import compiler/lidar/syntax
import compiler/lidar/types

// A continuation that wraps an expression (upstream's `K`: a one-letter alias would be a type variable).
pub alias kont = (vexpr) -> vexpr

pub fun compose(ks: list<kont>): kont
  fn(e) ks.foldr(e, fn(f, acc) f(acc))

// The dummy of a yield with the token `k` at the type `W`, the result of a token-threaded
// function: `ret (null, k) : V? ⊗ KCtx`, where `W` is `V? ⊗ KCtx` or `V ⊗ KCtx`, cast to `W`
// if that is not `V? ⊗ KCtx`.
pub fun yielded-with(w: vtype, k: vval): div vexpr
  val v = un-null(un-token(w).default(w))
  val u = with-token(or-null(v))
  val dummy = Ret(Tuple([Null(v), k]))
  if alpha-eq(w, u) then dummy else CastEv(u, w, dummy)

// `ret v` for `v : U` at a type `W` with `|U| = |W|`: `[some]` adds a `?` at the top (beside the
// token of a pair `(v', k)`), and `[cast-ev]` the rest; `Nothing` if the `?` cannot be added
pub fun cast-ret(u: vtype, w: vtype, v: vval): div maybe<vexpr>
  if alpha-eq(u, w) then Just(Ret(v))
  elif u.yields || !w.yields then Just(CastEv(u, w, Ret(v)))
  else match (un-token(u), v)
    (Nothing, _) -> cast-ret(or-null(u), w, Some(v))
    (Just(u0), Tuple([v0, k])) -> cast-ret(with-token(or-null(u0)), w, Tuple([Some(v0), k]))
    _ -> Nothing

// the dummy of a yield, as `yielded-with` builds it
pub fun is-yielded(e: vexpr): bool
  fun dummy(v: vval): bool
    match v
      Null -> True
      Tuple([Null, _]) -> True
      _ -> False
  match e
    Ret(v) -> dummy(v)
    CastEv(_, _, Ret(v)) -> dummy(v)
    _ -> False

// the product of values (`prod-v`)
pub fun prod-val(vs: list<vval>): vval
  match vs
    Nil -> UnitV
    [v] -> v
    _ -> Tuple(vs)

// the values of the fields of a constructor `fields`, followed by those of its padding
pub fun pad-fields(fields: list<vtype>, vs: list<vval>): list<vval>
  fun zero(t: vtype): vval
    match t
      VRaw(RFloat64) -> Lit(LitFloat(0.0))
      _ -> Lit(LitChar(0.char))
  vs ++ fields.drop(vs.length).map(zero)

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Boxing representations and builders shared by the elaborations into the IR. A raw value is
// boxed by itself and any other value as a shape, and closures take and return boxed values.
// Upstream's `MonadFail` builders raise `qfail`.
module compiler/lidar/elab/representation

import std/core/undiv
import std/data/map
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/layout
import compiler/lidar/traversal
import compiler/lidar/env

// a value at a type variable: `a*`
pub fun var-v(v: tvar): vtype
  VPtr(AVar(v))

// The index of an alternative is its position among the constructors. Filtering alternatives
// preserves their indices.
fun sum-alts(ts: list<atype>): list<(int,atype)>
  ts.map-indexed(fn(i, t) (i, t))

pub fun sum-of(ts: list<atype>): atype
  match ts
    [a] -> a
    _ -> ASum(sum-alts(ts))

// the boxed type that instantiates a type variable for a Koka type argument of type `V` (Koka's
// `box`); a closure there takes and returns `boxrep`s of its types (Koka's `boxedFunType`).
// `rep` is idempotent (`rep (VPtr (rep t)) == rep t`), so that
// `list<() -> a>[a := rep float64]` is `list<rep (() -> float64)>` without a deep coercion.
pub fun rep(t: vtype): div atype
  match t
    VPtr(a) -> box-fun-a(a)
    _ -> box-a(t)

// the representation of a value of type `V` at a type variable
pub fun boxrep(t: vtype): div vtype
  VPtr(rep(t))

// A result that may yield stays one (`boxrep(W)?`), and the token stays a token
// (`(boxrep(V), KCtx) -> boxrep(W)? ⊗ KCtx`).
fun box-fun-a(a: atype): div atype
  fun box-res(r: vtype): div vtype
    match un-token(r)
      Nothing -> under-null(boxrep, r)
      Just(r0) -> with-token(under-null(boxrep, r0))
  match a
    AFun(ps, r) -> AFun(ps.map(fn((m, p)) (m, if p.is-token then p else boxrep(p))), box-res(r))
    AForall(tvs, b) -> AForall(tvs, box-fun-a(b))
    _ -> a

// Koka's `box`: a raw value is boxed by itself, any other value as a shape, and a product of a
// single raw value or enumeration (`scalar-field`) like that field
pub fun box-a(t: vtype): div atype
  match t
    VSum([(_, s)]) -> box-a(s)
    VRaw(r) -> AScalar(r)
    _ -> match scalar-field(t)
      Just(s) -> box-a(s)
      Nothing -> shape-a(t)

// the only field of a product of a raw value or an enumeration and units, which Koka boxes like
// that field: as `Scalar raw`, or as the shape of the enumeration
pub fun scalar-field(t: vtype): maybe<vtype>
  match (t, t.leaves)
    (VSum, _) -> Nothing
    (VRaw, _) -> Nothing
    (_, [s as VRaw]) -> Just(s)
    (_, [s]) | s.is-enum -> Just(s)
    _ -> Nothing

// the shape of a boxed value: a flat sum of its leaves, by position
fun shape-a(t: vtype): atype
  sum-of(shape-leaves(t))

// the constructors of the leaves of a value sum (`shape-leaves`): those of a nested sum are its own
pub fun leaf-cons(ts: list<(sum-con,vtype)>): list<sum-con>
  ts.flatmap fn((c, s))
    match s
      VSum(us as Cons) -> leaf-cons(us.pretend-decreasing)
      _ -> [c]

// the alternatives of a value, where those of nested sums are spliced in, in order
pub fun shape-leaves(t: vtype): list<atype>
  match t
    VUnit -> [AUnit]
    VSum([(_, s)]) -> shape-leaves(s)
    VSum(ts as Cons) -> ts.flatmap(fn((_, s)) shape-leaves(s.pretend-decreasing))
    _ -> [ABox(t)]

pub fun tapp(v: vval, tys: list<atype>): vval
  if tys.is-nil then v else TyApp(v, tys)

pub fun inj-a(ss: list<atype>, i: int, v: aval): aval
  match ss
    [_] | i == 0 -> v
    _ -> InjA(i, sum-of(ss), v)

// a case on each alternative of a boxed sum `a`; the branch gets the alternative, a variable at a
// boxed type that it may only destructure. `cons` are the constructors of the alternatives.
pub fun case-sum(cons: list<sum-con>, shapes: list<atype>, a: path, branch: (int, path) -> <qfail|e> vexpr): <qfail|e> vexpr
  match shapes
    Nil -> q-fail("empty case")
    [_] -> branch(0, a)
    _ ->
      val alts = zip(list(0, shapes.length - 1), cons).map fn((i, c))
        val y = child(a, SInjA(i, c))
        (i, y, branch(i, y))
      CaseA(a, alts, Nothing)

// the value of type `t` whose only field (`scalar-field`) is `w`; the existentials of `t` do not
// occur in its fields, which are units apart from `w`
pub fun with-field(t: vtype, w: vval): div vval
  fun unit-of(s: vtype): div vval
    match s
      VProd(fs) -> Tuple(fs.map(fn((_, x)) unit-of(x)))
      VExists(tvs, b) -> Pack(s, tvs.map(fn(_) at-any), unit-of(b))
      _ -> UnitV
  match t
    VProd(fs) ->
      val k = leaf-field(fs)
      Tuple(fs.map-indexed(fn(j, (_, s)) if j == k then with-field(s, w) else unit-of(s)))
    VExists(tvs, b) -> Pack(t, tvs.map(fn(_) at-any), with-field(b, w))
    _ -> w

// the field of a product that holds its only leaf (`scalar-field`)
pub fun leaf-field(fs: list<(field,vtype)>): int
  fs.take-while(fn((_, s)) s.leaves.is-nil).length

// the position of the first leaf of each alternative
pub fun leaf-starts(ts: list<(sum-con,vtype)>): list<int>
  ts.foldl([0], fn(acc, (_, s)) Cons(acc.head.default(0) + shape-leaves(s).length, acc)).reverse

// the shape of a type that is not a sum of several alternatives
pub fun box-leaf(t: vtype, v: vval): aval
  match t
    VUnit -> UnitA
    _ -> Box(v)

pub fun is-multi-sum(t: vtype): bool
  match t
    VSum(ts) -> ts.length > 1
    _ -> False

pub fun ptr-a(t: vtype): div atype
  match t
    VPtr(a) -> a
    _ -> box-a(t)

// Two function types with the same number of parameters: the type variables bound by each,
// and their parameters and results. Upstream's 6-tuple; Koka's tuples stop at 5.
pub struct fun-types
  tvars1: list<tvar>
  tvars2: list<tvar>
  params1: list<(mode,vtype)>
  res1: vtype
  params2: list<(mode,vtype)>
  res2: vtype

// functions with the same number of parameters, apart from their tokens
pub fun fun-pair(a: atype, b: atype): div maybe<fun-types>
  fun arity(ps: list<(mode,vtype)>): int
    token-param(ps).fst.length
  match (a, b)
    (AFun(ps, r), AFun(qs, s)) | arity(ps) == arity(qs) -> Just(FunTypes([], [], ps, r, qs, s))
    (AFun(ps, r), AForall(bs, AFun(qs, s))) | arity(ps) == arity(qs) -> Just(FunTypes(bs, [], ps, r, qs, s))
    (AForall(as1, AFun(ps, r)), AForall(bs, b')) | as1.length == bs.length
      -> match atype/inst(bs, as1.map(AVar), b')
           AFun(qs, s) | arity(ps) == arity(qs) -> Just(FunTypes(as1, as1, ps, r, qs, s))
           _ -> Nothing
    _ -> Nothing

// a top-level function applied to all its type arguments; as a closure its parameters are owned
pub fun known-fun(v: vval, tys: list<atype>): maybe<(name,list<atype>)>
  match v
    TyApp(w, tys') -> known-fun(w, tys' ++ tys)
    Ptr(AForall(tvs), Fun(f)) | tvs.length == tys.length -> Just((f, tys))
    Ptr(AFun, Fun(f)) | tys.is-nil -> Just((f, tys))
    _ -> Nothing

// The value of the constructor with index i of the datatype `T⟨B̄⟩`, given its fields `v` (a
// value of its field types, padded) and the types of their existentials: an injection into
// a value sum, or a pointer to the rolled injection of its shape (`Box`, or `1` without
// fields) into the unrolling of `T⟨B̄⟩`, also of a lazy one.
pub fun con-value(tdefs: type-defs, tname: name, args: list<atype>, i: int, ex-sub: sub, v: vval): <div,qfail> vval
  fun pack(t: vtype): vval
    match t
      VExists(tvs) -> Pack(t, tvs.map(fn(tv) ex-sub.lookup(tv).default(at-any)), v)
      _ -> v
  fun shape-val(a: atype): qfail aval
    match a
      ABox(t) -> Box(pack(t))
      AUnit -> UnitA
      _ -> q-fail("the alternative " ++ i.show ++ " of " ++ tname.show ++ " is not a shape")
  fun alt(ts: list<(int,atype)>): maybe<atype>
    ts.lookup(fn(j) j == i)
  fun inj(a: atype): qfail aval
    match a
      ALazy(l as ASum(ls), s as ASum(ss)) -> match (alt(ls), alt(ss))
        (Just(b), _) -> InjLazy(Delay, a, InjA(i, l, shape-val(b)))
        (_, Just(b)) -> InjLazy(Whnf, a, InjA(i, s, shape-val(b)))
        _ -> q-fail("no alternative " ++ i.show ++ " in " ++ tname.show)
      ASum(ts) -> match alt(ts)
        Just(b) -> InjA(i, a, shape-val(b))
        Nothing -> q-fail("no alternative " ++ i.show ++ " in " ++ tname.show)
      ALazy -> q-fail("no alternative " ++ i.show ++ " in " ++ tname.show)
      _ -> shape-val(a)
  match tdefs.lookup(tname)
    Just(d) | d.params.length == args.length -> match d.body
      BodyValue(b) -> match vtype/inst(d.params, args, b)
        t as VSum(ts) | d.labels.length > 1 && !ts.drop(i).is-nil -> match ts.drop(i)
          Cons((_, s), _) -> Inj(i, t, pack(s))
          Nil -> pack(t)
        t -> pack(t)
      BodyRef(b) ->
        val t = ACon(tname, args)
        val w = inj(atype/inst(d.params, args, b))
        Ptr(t, Roll(t, w))
      _ -> q-fail("constructing a value of the datatype " ++ tname.show ++ ", which has no constructors")
    _ -> q-fail("unknown datatype " ++ tname.show)

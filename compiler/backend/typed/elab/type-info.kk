//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Koka-to-IR type translation and constructor metadata.
// Failures are `qfail`, where upstream returns `Tr a = Either String a`.
module compiler/backend/typed/elab/type-info

import std/core/undiv
import std/data/map
import compiler/common/name
import compiler/common/name-prim
import compiler/common/syntax
import compiler/kind/kind
import compiler/kind/newtypes
import compiler/type/type
import compiler/type/typevar
import compiler/core/core
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/pretty
import compiler/lidar/layout
import compiler/lidar/elab/representation

pub alias tr = <div,exn,qfail>

pub fun tvar-star(tv: type-var): bool
  tv.kind.has-kind-star-result

fun star-ids(tvs: list<type-var>): list<tvar>
  tvs.filter(tvar-star).map(fn(tv) tv.tid)

// The calling convention of function types. Effects are erased, so a function type inside a
// type argument (`list<(int) -> int>`) is `Uniform`: it takes the token and may return null
// whatever its effect, as it equals the instance of an effect-polymorphic one
// (`list<(a) -> e a>` at `e := total`). Elsewhere it is `Direct`, chosen by its effect.
type conv
  Direct
  Uniform

pub fun elab-type(nt: newtypes, tp: type/ktype): tr vtype
  elab-type-c(Direct, nt, tp)

fun elab-type-c(c: conv, nt: newtypes, tp: type/ktype): tr vtype
  match tp
    TSyn(_, _, t) -> elab-type-c(c, nt, t)
    TVar(tv) | tvar-star(tv) -> var-v(tv.tid)
    TFun -> VPtr(elab-fun-type-c(c, nt, tp))
    TForAll(tvs, rho) | !tvs.any(tvar-star) -> elab-type-c(c, nt, rho)
    TForAll(tvs, rho) ->
      val t = elab-type-c(c, nt, rho)
      val ids = tvs.map(fn(tv) tv.tid)
      if !t.ftv.any(fn(v) ids.any(fn(i) i == v)) then t
      else match t
        VPtr(a) -> VPtr(forall-a(star-ids(tvs), a))
        _ -> q-fail("quantification over a non-pointer type: " ++ t.ppr)
    TCon(tc) -> elab-con(nt, tc.name, [])
    TApp(TCon(tc), args) -> elab-con(nt, tc.name, args)
    TApp(TSyn(_, _, t), args) -> elab-type(nt, TApp(t, args))
    TApp(TVar(tv), args) | tvar-star(tv) -> VPtr(AApp(tv.tid, elab-args-k(nt, tv.kind.extract-kind-fun.fst, args)))
    _ -> q-fail("unsupported type: " ++ tp.show)

// an argument of a higher kind: a type constructor, possibly partially applied
fun elab-higher(nt: newtypes, tp: type/ktype): tr atype
  match tp
    TSyn(_, _, t) -> elab-higher(nt, t)
    TVar(tv) | tvar-star(tv) -> AVar(tv.tid)
    TCon(tc) -> elab-con-higher(nt, tc.name, [])
    TApp(TCon(tc), args) -> elab-con-higher(nt, tc.name, args)
    TApp(TSyn(_, _, t), args) -> elab-higher(nt, TApp(t, args))
    TApp(TVar(tv), args) | tvar-star(tv) -> AApp(tv.tid, elab-args-k(nt, tv.kind.extract-kind-fun.fst, args))
    _ -> q-fail("unsupported type constructor: " ++ tp.show)

// The result of a function whose calls may yield, as Koka's monadic translation decides
// (`is-mon-effect`), may be the dummy of a yield (`W?`). A function whose effect is more than
// `div` (`needs-token`, which every effect that may yield needs) takes the effect token as its
// last parameter and returns it as the last field of its result (`with-token`).
// Inside a type argument, every function type takes the token and may return null (`conv`).
pub fun elab-fun-type(nt: newtypes, tp: type/ktype): tr atype
  elab-fun-type-c(Direct, nt, tp)

fun elab-fun-type-c(c: conv, nt: newtypes, tp: type/ktype): tr atype
  match tp
    TSyn(_, _, t) -> elab-fun-type-c(c, nt, t)
    TForAll(tvs, rho) -> forall-a(star-ids(tvs), elab-fun-type-c(c, nt, rho))
    TFun(pars, eff, res) ->
      val token = c.is-uniform || needs-token(eff)
      val may-null = c.is-uniform || is-mon-effect(eff)
      val ps = pars.map(fn((_, t)) (Owned, elab-type-c(c, nt, t)))
      val r = elab-type-c(c, nt, res)
      val r1 = if may-null then or-null(r) else r
      AFun(if token then ps ++ [(Owned, VToken)] else ps, if token then with-token(r1) else r1)
    _ -> match elab-type-c(c, nt, tp)
      VPtr(a) -> a
      t -> q-fail("quantification over a non-pointer type: " ++ t.ppr)

// Whether a function with the effect `eff` takes the effect token: its effect is open, or has
// a label other than `div`.
pub fun needs-token(eff: type/ktype): <div,exn> bool
  fun is-div(l: type/ktype): bool
    match expand-syn(l)
      TCon(tc) -> tc.name == nameTpDiv
      _ -> False
  val (ls, tl) = extract-effect-extend(eff)
  !is-effect-empty(tl) || !ls.all(is-div)

pub fun elab-scheme(nt: newtypes, tp: type/ktype): tr (list<tvar>, vtype)
  match tp
    TSyn(_, _, t) -> elab-scheme(nt, t)
    TForAll(tvs, rho) -> (star-ids(tvs), elab-type(nt, rho))
    _ -> ([], elab-type(nt, tp))

pub fun data-info-of(nt: newtypes, n: name): <qfail> data-info
  match nt.lookup-any(n)
    Just(info) -> info
    Nothing -> q-fail("unknown datatype: " ++ n.show)

fun elab-con(nt: newtypes, n: name, args: list<type/ktype>): tr vtype
  match args
    [a, b] | n == nameTpCCtxx -> VCtx(MaybeEmpty, elab-arg(nt, kindStar, a), elab-arg(nt, kindStar, b))
    [] | n == nameTpAny -> VPtr(AAny)
    _ -> match (args, prim-type(n))
      ([], Just(p)) -> VPtr(APrim(p))
      _ ->
        val info = data-info-of(nt, n)
        val vargs = elab-args(nt, info.params, args)
        if is-value-info(info) then value-body(nt, info, vargs) else VPtr(ACon(n, vargs))

// the datatypes that are builtin IR types
pub fun prim-type(n: name): maybe<prim>
  if n == nameTpInt then Just(PInt)
  elif n == nameTpString then Just(PString)
  else Nothing

// a partially applied value type is a type lambda over the boxed representation of its body
fun elab-con-higher(nt: newtypes, n: name, args: list<type/ktype>): tr atype
  val info = data-info-of(nt, n)
  val vargs = elab-args(nt, info.params, args)
  val rest = star-ids(info.params).drop(vargs.length)
  if !is-value-info(info) then ACon(n, vargs)
  else ALam(rest, rep(value-body(nt, info, vargs ++ rest.map(AVar))))

pub fun elab-args(nt: newtypes, tvs: list<type-var>, args: list<type/ktype>): tr list<atype>
  elab-args-k(nt, tvs.map(fn(tv) tv.kind), args)

fun elab-args-k(nt: newtypes, kinds: list<kind>, args: list<type/ktype>): tr list<atype>
  zip(kinds, args).filter(fn((k, _)) k.has-kind-star-result).map(fn((k, arg)) elab-arg(nt, k, arg))

fun elab-arg(nt: newtypes, k: kind, arg: type/ktype): tr atype
  if k == kindStar then rep(elab-type-c(Uniform, nt, arg)) else elab-higher(nt, arg)

// The arguments of a type application of a value of type `forall tvs. body`. A type variable
// that no type argument in `body` contains is instantiated at the `Direct` convention, as its
// instance only replaces it outside type arguments: `id<(int) -> int>` takes the function as it is.
pub fun elab-inst-args(nt: newtypes, tvs: list<type-var>, body: type/ktype, args: list<type/ktype>): tr list<atype>
  val nested = in-args(body)
  zip(tvs, args).filter(fn((tv, _)) tv.kind.has-kind-star-result).map fn((tv, arg))
    if tv.kind == kindStar && !nested.any(fn(n) n.tid == tv.tid) then rep(elab-type(nt, arg))
    else elab-arg(nt, tv.kind, arg)

// the type variables that occur in type arguments of a type
fun in-args(tp: type/ktype): div list<type-var>
  match tp
    TSyn(_, _, t) -> in-args(t)
    TForAll(_, t) -> in-args(t)
    TFun(pars, _, res) -> pars.flatmap(fn((_, t)) in-args(t)) ++ in-args(res)
    TApp(t, args) -> in-args(t) ++ args.flatmap(fn(a) a.free-type-vars.list)
    _ -> []

pub fun is-value-info(info: data-info): bool
  info.def.datadef/is-value || info.name == nameTpUnit

pub fun value-body(nt: newtypes, info: data-info, vargs: list<atype>): tr vtype
  match info.constrs
    [] -> VRaw(raw-type(info.name))
    [ci] -> con-value-fields(nt, vargs, ci)
    cis -> VSum(cis.map(fn(ci) (SumCon(ci.name), con-value-fields(nt, vargs, ci))))

// Koka's C type of a Koka type (as `backend/c/from-core` declares externals)
pub fun k-type(tp: type/ktype): compiler/lidar/syntax/ktype
  match tp
    TForAll(_, t) -> k-type(t)
    TFun -> KFun
    TApp(t, _) -> k-type(t)
    TVar -> KBox
    TSyn(_, _, t) -> k-type(t)
    TCon(tc) -> KCon(tc.name)

// the value datatype that a Koka type names, if any (`lbl-decls`)
pub fun value-decl(nt: newtypes, tp: type/ktype): maybe<name>
  match tp
    TSyn(_, _, t) -> value-decl(nt, t)
    TApp(t, _) -> value-decl(nt, t)
    TCon(tc) -> match nt.lookup-any(tc.name)
      Just(info) | is-value-info(info) -> Just(tc.name)
      _ -> Nothing
    _ -> Nothing

// the primitive value types, which have no constructors; a `marker` is an `int32` (as in Koka)
fun raw-type(n: name): <qfail> raw-type
  if n == nameTpChar then RChar
  elif n == nameTpSSizeT then RInt(IntType(Signed, WSize))
  elif n == nameTpIntPtrT then RInt(IntType(Signed, WPtr))
  elif n == nameTpFloat then RFloat64
  elif n == nameTpFloat32 then RFloat32
  elif n == nameTpFloat16 then RFloat32
  elif n == nameTpInt64 then RInt(IntType(Signed, W64))
  elif n == nameTpInt32 || n == nameTpMarker then RInt(IntType(Signed, W32))
  elif n == nameTpInt16 then RInt(IntType(Signed, W16))
  elif n == nameTpInt8 then RInt(IntType(Signed, W8))
  elif n == nameTpByte then RInt(IntType(Unsigned, W8))
  else q-fail("unknown raw type " ++ n.show)

fun con-value-fields(nt: newtypes, vargs: list<atype>, ci: con-info): tr vtype
  exists-v(con-exs(ci), con-fields(nt, vargs, ci))

fun exists-v(tvs: list<tvar>, t: vtype): vtype
  if tvs.is-nil then t else VExists(tvs, t)

fun con-fields(nt: newtypes, vargs: list<atype>, ci: con-info): tr vtype
  prod-fields(zip(con-field-names(ci), con-field-types(nt, vargs, ci)))

// The fields of a constructor. A thunk is padded after its fields if its block would be
// smaller than that of an indirection `Box(τ*)`, so that `[memoize]` can write one over it.
// A unit payload needs an 8-byte padding field; other small payloads need only a
// 4-byte char. `pad-fields` supplies zero values for these fields.
pub fun con-field-types(nt: newtypes, vargs: list<atype>, ci: con-info): tr list<vtype>
  val fs = scheme-field-types(nt, vargs, ci.typeScheme)
  val c = layout(prod-v(fs))
  if ci.coninfo/is-lazy && !fs.is-nil && block-size(c) < block-size(CBox) then
    fs ++ [match c { CUnit -> vt-float; _ -> vt-char }]
  else fs

// the names of the fields of a constructor in the source, followed by that of its padding (as
// `con-field-types`)
pub fun con-field-names(ci: con-info): list<field>
  list(0, ci.params.length - 1).zip(ci.params).map(fn((i, (n, _))) if n.is-nil then pos-field(i) else Field(n))
  ++ [Field("padding".new-name)]

pub fun scheme-field-types(nt: newtypes, vargs: list<atype>, scheme: type/ktype): tr list<vtype>
  val (_, fields, params, _) = con-scheme(scheme)
  val s = map/from-list(zip(params.map(fn(tv) tv.tid), vargs))
  fields.map(fn(f) s.subst(elab-type(nt, f)))

fun con-scheme(scheme: type/ktype): div (list<type-var>, list<type/ktype>, list<type-var>, list<type-var>)
  val (tvs, rho) = split-scheme(scheme)
  val (fields, res) = match rho
    TFun(ps, _, r) -> (ps.map(snd), r)
    r -> ([], r)
  val params = result-args(res).filter-map fn(t)
    match t
      TVar(tv) | tvar-star(tv) -> Just(tv)
      _ -> Nothing
  val exs = tvs.filter(fn(tv) tvar-star(tv) && !params.any(fn(p) p.tid == tv.tid))
  (tvs, fields, params, exs)

fun split-scheme(tp: type/ktype): (list<type-var>, type/ktype)
  match tp
    TForAll(tvs, t) -> (tvs, expand-syn(t))
    TSyn(_, _, t) -> split-scheme(t)
    _ -> ([], expand-syn(tp))

fun result-args(tp: type/ktype): list<type/ktype>
  match expand-syn(tp)
    TApp(_, args) -> args
    _ -> []

pub fun con-exs(ci: con-info): div list<tvar>
  val (_, _, _, exs) = con-scheme(ci.typeScheme)
  exs.map(fn(tv) tv.tid)

pub fun con-shape(nt: newtypes, vargs: list<atype>, ci: con-info): tr atype
  if ci.params.is-nil then AUnit else ABox(con-value-fields(nt, vargs, ci))

// a lazy datatype has an indirection among its constructors
pub fun is-lazy-info(info: data-info): bool
  lazy-indirect-index(info).is-just

// the index of the indirection of a lazy datatype
pub fun lazy-indirect-index(info: data-info): maybe<int>
  list(0, info.constrs.length - 1).zip(info.constrs).find(fn((_, c)) is-lazy-indirect-con-name(c.name)).map(fst)

pub fun con-count(info: data-info): int
  info.constrs.length

pub fun con-index(info: data-info, cname: name): <qfail> int
  match list(0, info.constrs.length - 1).zip(info.constrs).find(fn((_, c)) c.name == cname)
    Just((i, _)) -> i
    Nothing -> q-fail("unknown constructor: " ++ cname.show)

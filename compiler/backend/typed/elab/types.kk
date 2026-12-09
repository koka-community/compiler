//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Assemble the typed IR definitions of named Koka datatypes.
module compiler/backend/typed/elab/types

import std/data/map
import compiler/common/name
import compiler/common/syntax
import compiler/kind/newtypes
import compiler/type/type
import compiler/lidar/syntax
import compiler/lidar/env
import compiler/lidar/elab/representation
import compiler/backend/typed/elab/type-info

// The body of a datatype. Only that of a reference datatype is part of the typing rules; the
// others are metadata for C generation (see `type-def`).
fun type-body(nt: newtypes, info: data-info): tr type-body
  if is-value-info(info) then BodyValue(value-body(nt, info, param-args(info)))
  elif info.def.datadef/is-open then BodyOpen
  elif info.constrs.is-nil then BodyAbstract
  else BodyRef(ref-shape(info, info.constrs.map(fn(ci) con-shape(nt, param-args(info), ci))))

// The unrolling of a reference datatype, given the shapes of its constructors: their sum by
// position, or for a lazy datatype the lazy sum `L ~> S` of its thunks (the lazy constructors) and
// its strict alternatives.
fun ref-shape(info: data-info, shapes: list<atype>): atype
  fun side(lz: bool): list<(int,atype)>
    list(0, shapes.length - 1).zip(zip(info.constrs, shapes)).filter-map fn((tag, (ci, s)))
      if ci.coninfo/is-lazy == lz then Just((tag, s)) else Nothing
  if is-lazy-info(info) then ALazy(ASum(side(True)), ASum(side(False)))
  else sum-of(shapes)

fun param-args(info: data-info): list<atype>
  info.params.filter(tvar-star).map(fn(tv) AVar(tv.tid))

// the definitions, and the errors in those of lazy types
pub fun type-defs(nt: newtypes): <div,exn> (type-defs, list<string>)
  val defs = nt.list.filter(fn((_, info)) prim-type(info.name).is-nothing).map fn((_, info))
    (info, run-q({ type-def(nt, info) }))
  (map/from-list(defs.filter-map(fn((_, r)) match r { Right(d) -> Just((d.name, d)); _ -> Nothing })),
   defs.filter-map(fn((info, r)) match r { Left(err) | info.di/is-lazy -> Just(info.name.show ++ ": " ++ err); _ -> Nothing }))

fun type-def(nt: newtypes, info: data-info): tr type-def
  val body = type-body(nt, info)
  if is-lazy-info(info) then lazy-def(nt, info)
  val params = info.params.filter(tvar-star).map(fn(tv) tv.tid)
  // the constructors of an open datatype are signatures
  val labels = match body
    BodyOpen -> []
    _ -> info.constrs.map(fn(ci) con-label(nt, param-args(info), ci))
  TypeDef(info.name, params, body, labels)

fun con-label(nt: newtypes, vargs: list<atype>, ci: con-info): tr con-label
  val fields = if ci.params.is-nil then [] else con-field-types(nt, vargs, ci)
  val decls = ci.params.map(fn((_, t)) value-decl(nt, t)) ++ list(1, fields.length).map(fn(_) Nothing)   // no padding is declared
  ConLabel(ci.name, con-field-names(ci).take(fields.length), decls.take(fields.length))

// A lazy type `L ~> S` has strict constructors, which come before its lazy ones (the thunks,
// among them the indirection), and every thunk is a box with a block, which evaluation locks.
fun lazy-def(nt: newtypes, info: data-info): tr ()
  val cons = list(0, info.constrs.length - 1).zip(info.constrs)
  val lazies = cons.filter(fn((_, ci)) ci.coninfo/is-lazy)
  val stricts = cons.filter(fn((_, ci)) !ci.coninfo/is-lazy)
  if stricts.is-nil then q-fail("a lazy type without strict constructors")
  val max-strict = stricts.map(fst).foldl(0, max)
  val min-lazy = lazies.map(fst).foldl(lazies.head.map(fst).default(0), min)
  if !(max-strict < min-lazy) then q-fail("the strict constructors of a lazy type must come before its lazy ones")
  lazies.foreach fn((_, ci))
    match con-shape(nt, param-args(info), ci)
      ABox(s) -> if try-q({ reuse-size(s) }).is-nothing then q-fail("the lazy constructor " ++ ci.name.show ++ " has no fields")
      _ -> q-fail("the lazy constructor " ++ ci.name.show ++ " has no fields")

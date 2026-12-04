//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// The global environment of a typed IR program, queries on it and on types that need no
// typing context, the lazy metadata, and the effects of typed IR consumers.
// Upstream's `Q a = Either String a` is the `qfail` effect, and its monad `M r s` (a reader,
// a state and failure) is `<m-reader<r>,m-state<s>,qfail>`: `liftE` is not needed, since a
// query raises `qfail` in either.
module compiler/lidar/env

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/pretty
import compiler/lidar/layout

// The failure of a typed IR query, with its message.
pub effect qfail
  final ctl q-fail(msg: string): a

// Run a query: upstream's `Either String` result.
pub fun run-q(action: () -> <qfail|e> a): e either<string,a>
  with final ctl q-fail(msg) Left(msg)
  Right(action())

// A query whose failure is ignored, as upstream's `Right x <- q` guards.
pub fun try-q(action: () -> <qfail|e> a): e maybe<a>
  with final ctl q-fail(_) Nothing
  Just(action())

// The environment of a typed IR consumer.
pub effect m-reader<r>
  fun ask(): r

// The state of a typed IR consumer.
pub effect m-state<s>
  fun get(): s
  fun put(x: s): ()

pub fun asks(f: r -> <m-reader<r>|e> a): <m-reader<r>|e> a
  f(ask())

pub fun gets(f: s -> <m-state<s>|e> a): <m-state<s>|e> a
  f(get())

pub fun modify(f: s -> <m-state<s>|e> s): <m-state<s>|e> ()
  put(f(get()))

pub fun state(f: s -> <m-state<s>|e> (a, s)): <m-state<s>|e> a
  val (x, s') = f(get())
  put(s')
  x

// Run `action` with the environment changed by `f`. It replaces the evidence of the
// enclosing reader, so the evidence vector keeps its shape.
pub fun local(f: r -> r, action: () -> <m-reader<r>|e> a): <m-reader<r>|e> a
  val r = f(ask())
  with override fun ask() r
  action()

pub fun run-m(action: () -> <m-reader<r>,m-state<s>,qfail|e> a, r: r, s: s): e either<string,(a,s)>
  var st := s
  with final ctl q-fail(msg) Left(msg)
  with fun ask() r
  with handler
    return(x) Right((x, st))
    fun get() st
    fun put(x) st := x
  action()

pub fun eval-m(action: () -> <m-reader<r>,m-state<s>,qfail|e> a, r: r, s: s): e either<string,a>
  match run-m(action, r, s)
    Left(msg) -> Left(msg)
    Right((x, _)) -> Right(x)

pub struct env
  types: type-defs
  sigs: sigs
  externs: externs

pub fun env-of(prog: program): env
  Env(prog.types, prog.sigs, prog.externs)

// The metadata of lazy types that elaboration (`Elab.Lazy`) passes to `Passes.Lazy`:
// the `lazy-C` functions with the tag of their constructor, the size of its cell and its
// fields (with the padding, see `Elab.TypeInfo.conFieldTypes`), the
// `lazy-eval-locked` functions, and the tag of the indirection ι of each lazy type.
pub struct lazies
  cons: name-map<(int,int,list<vtype>)>
  locked: name-set
  indirect: name-map<int>

// Upstream shows the whole signature with its derived `Show`; only its kind is shown here.
fun sig-kind(sig: sig): string
  match sig
    SigFun -> "SigFun"
    SigVal -> "SigVal"
    SigCon -> "SigCon"

pub fun fun-sig(env: env, f: name, tys: list<atype>): <div,qfail> (list<vtype>, vtype)
  match env.sigs.lookup(f)
    Just(SigFun(tvs, ps, _, r, _)) | tvs.length == tys.length
      -> (ps.map(fn((_, p)) vtype/inst(tvs, tys, p)), vtype/inst(tvs, tys, r))
    Just(sig) -> q-fail("call of " ++ f.show ++ " with " ++ tys.length.show ++ " type arguments: " ++ sig.sig-kind)
    Nothing -> q-fail("unknown function: " ++ f.show)

// `A[B̄/ā]` for a datatype `T⟨B̄⟩` with `data T⟨ā⟩ := A ∈ Σ`
pub fun data-body(env: env, t: atype): <div,qfail> atype
  match t
    ACon(n, args) -> match env.types.lookup(n)
                       Just(TypeDef(_, tvs, BodyRef(body))) | tvs.length == args.length
                         -> atype/inst(tvs, args, body)
                       Just -> q-fail("cannot unroll abstract type " ++ n.show)
                       Nothing -> q-fail("unknown type " ++ n.show)
    _ -> q-fail("unroll of " ++ A(t).ppr)

// The constructor shape of a pointer, unfolding named types but not their
// payloads. Opaque representations supply no such evidence. Guard alias
// unfolding as well: a recursive name alone has no known representation.
pub fun pointer-shape(env: env, t: ty): div maybe<atype>
  fun shape(seen: name-set, a: atype): div maybe<atype>
    if a.is-shape then Just(a)
    else match a
      ACon(n) | !seen.member(n) && env.types.lookup(n).is-just ->
        match try-q(fn() data-body(env, a))
          Just(b) -> shape(seen.add(n), b)
          Nothing -> Nothing
      _ -> Nothing
  match t
    V(VPtr(a)) -> shape(names/empty, a)
    A(a) -> shape(names/empty, a)
    _ -> Nothing

// the thunks and the strict alternatives of a lazy datatype `T⟨B̄⟩`, `data T⟨ā⟩ := L ~> S`
pub fun lazy-sides(env: env, t: atype): <div,qfail> (list<(int,atype)>, list<(int,atype)>)
  match data-body(env, t)
    ALazy(ASum(l), ASum(s)) -> (l, s)
    _ -> q-fail("not a lazy type: " ++ A(t).ppr)

// the fields of an open constructor at an instance `T⟨B̄⟩` of its type
pub fun open-fields(env: env, c: name, t: atype): <div,qfail> list<vtype>
  match (env.sigs.lookup(c), t)
    (Just(SigCon(tvs, fs, n)), ACon(m, args)) | n == m && tvs.length == args.length -> fs.map(fn(f) vtype/inst(tvs, args, f))
    (Just(SigCon), _) -> q-fail("open constructor " ++ c.show ++ " does not match " ++ A(t).ppr)
    _ -> q-fail("unknown open constructor " ++ c.show)

// the contents `V` of a box `Box V`
pub fun box-contents(t: atype): <div,qfail> vtype
  match t
    ABox(v) -> v
    _ -> q-fail("not a box: " ++ t.ppr)

// The size `|V|` of a box block. Heap contents cannot contain linear resources.
pub fun reuse-size(v: vtype): <div,qfail> int
  no-heap-credit(v)
  v.layout.block-size

// Credits and cells cannot be stored in a heap block (`Types.containsLinear`).
pub fun no-heap-credit(t: vtype): <div,qfail> ()
  if V(t).contains-linear then q-fail("cannot store reuse credits or cells in a heap block")

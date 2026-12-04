//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Type matching for instantiation and coercion during elaboration.
// Upstream's `TypeMatch` class (`match`, `matchWith`) is a set of overloads; `match` is a
// keyword here, so they are `type-match` and `type-match-with`.
module compiler/lidar/elab/type-match

import std/data/map
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/types

// a failed match: upstream's `Nothing` in the `Maybe` monad
effect no-match
  final ctl no-match(): a

fun matching(action: () -> <div,no-match> sub): div maybe<sub>
  with final ctl no-match() Nothing
  Just(action())

pub fun vtype/type-match(tvs: list<tvar>, pat: vtype, t: vtype): div maybe<sub>
  vtype/type-match-with(tvs, map/empty(), pat, t)

pub fun atype/type-match(tvs: list<tvar>, pat: atype, t: atype): div maybe<sub>
  atype/type-match-with(tvs, map/empty(), pat, t)

pub fun ty/type-match(tvs: list<tvar>, pat: ty, t: ty): div maybe<sub>
  ty/type-match-with(tvs, map/empty(), pat, t)

pub fun vtype/type-match-with(tvs: list<tvar>, sub: sub, pat: vtype, t: vtype): div maybe<sub>
  matching { match-v(tvs, sub, pat, t) }

pub fun atype/type-match-with(tvs: list<tvar>, sub: sub, pat: atype, t: atype): div maybe<sub>
  matching { match-a(tvs, sub, pat, t) }

pub fun ty/type-match-with(tvs: list<tvar>, sub: sub, pat: ty, t: ty): div maybe<sub>
  match (pat, t)
    (A(a), A(b)) -> atype/type-match-with(tvs, sub, a, b)
    (V(a), V(b)) -> vtype/type-match-with(tvs, sub, a, b)
    _ -> Nothing

fun match-vs(tvs: list<tvar>, sub: sub, ps: list<vtype>, ts: list<vtype>): <div,no-match> sub
  zip(ps, ts).foldl(sub, fn(sb, (p, s)) match-v(tvs, sb, p, s))

fun match-v(tvs: list<tvar>, sub: sub, pat: vtype, t: vtype): <div,no-match> sub
  match (pat, t)
    (VPtr(p), VPtr(s)) -> match-a(tvs, sub, p, s)
    (VSum(ps), VSum(ts)) | ps.length == ts.length -> match-vs(tvs, sub, ps.map(snd), ts.map(snd))
    (VProd(ps), VProd(ts)) | ps.length == ts.length -> match-vs(tvs, sub, ps.map(snd), ts.map(snd))
    (VCtx(f, p, q), VCtx(g, s, u)) | f == g -> match-a(tvs, match-a(tvs, sub, p, s), q, u)
    (VCell(n, p), VCell(m, s)) | n == m -> match-a(tvs, sub, p, s)
    (VOrNull(p), VOrNull(s)) -> match-v(tvs, sub, p, s)
    (VExists(as1, p), VExists(bs, s)) | as1.length == bs.length
      -> match-v(tvs, sub, p, vtype/inst(bs, as1.map(AVar), s))
    _ -> if pat == t then sub else no-match()

fun match-a(tvs: list<tvar>, sub: sub, pat: atype, t: atype): <div,no-match> sub
  fun bind(v: tvar, s: atype): <div,no-match> sub
    match sub.lookup(v)
      Nothing -> sub.set(v, s)
      Just(s') -> if alpha-eq(s, s') then sub else no-match()
  fun match-as(sb: sub, ps: list<atype>, ts: list<atype>): <div,no-match> sub
    if ps.length == ts.length then zip(ps, ts).foldl(sb, fn(sb', (p, s)) match-a(tvs, sb', p, s))
    else no-match()
  fun same(): <div,no-match> sub
    if pat == t then sub else no-match()
  fun bound(v: tvar): bool
    tvs.any(fn(w) w == v)
  match pat
    AVar(v) | v.bound -> bind(v, t)
    AApp(v, ps) | v.bound -> match sub.lookup(v)
      Just(f) -> if alpha-eq(apply-a(f, ps.map(fn(p) atype/subst(sub, p))), t) then sub else no-match()
      Nothing -> match t
        ACon(n, ts) | ts.length >= ps.length ->
          val (hs, rest) = ts.split(ts.length - ps.length)
          match-as(bind(v, ACon(n, hs)), ps, rest)
        AApp(w, ts) | ts.length >= ps.length ->
          val (hs, rest) = ts.split(ts.length - ps.length)
          match-as(bind(v, apply-a(AVar(w), hs)), ps, rest)
        _ -> no-match()
    AApp(v, ps) -> match t
      AApp(w, ts) | v == w -> match-as(sub, ps, ts)
      _ -> no-match()
    ACon(n, ps) -> match t
      ACon(m, ts) | n == m -> match-as(sub, ps, ts)
      _ -> no-match()
    ABox(p) -> match t
      ABox(s) -> match-v(tvs, sub, p, s)
      _ -> no-match()
    AScalar(p) -> match t
      AScalar(s) | p == s -> sub
      _ -> no-match()
    ASum(ps) -> match t
      ASum(ts) | ps.map(fst) == ts.map(fst) -> match-as(sub, ps.map(snd), ts.map(snd))
      _ -> no-match()
    AFun(ps, r) -> match t
      AFun(qs, s) | ps.length == qs.length -> match-vs(tvs, sub, ps.map(snd) ++ [r], qs.map(snd) ++ [s])
      _ -> no-match()
    AForall(as1, p) -> match t
      AForall(bs, s) | as1.length == bs.length -> match-a(tvs, sub, p, atype/inst(bs, as1.map(AVar), s))
      _ -> no-match()
    ALam(as1, p) -> match t
      ALam(bs, s) | as1.length == bs.length -> match-a(tvs, sub, p, atype/inst(bs, as1.map(AVar), s))
      _ -> no-match()
    ALazy(l, p) -> match t
      ALazy(k, s) -> match-a(tvs, match-a(tvs, sub, l, k), p, s)
      _ -> no-match()
    AVar -> same()
    AUnit -> same()
    AAny -> same()
    APrim -> same()

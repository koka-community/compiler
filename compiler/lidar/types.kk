//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Substitution, free type variables and alpha-equivalence of IR types, and the type queries that
// the passes share. Upstream's `Types` class (`subst`, `ftv`, `alphaEq`) is a set of overloads
// on `vtype`, `atype` and `ty`.
module compiler/lidar/types

import std/data/map
import compiler/common/name
import compiler/lidar/syntax

pub alias sub = map<tvar, atype>

fun delete-all(s: sub, tvs: list<tvar>): sub
  tvs.foldr(s, fn(tv, m) m.remove(tv))

fun lookup-or(s: sub, v: tvar, def: atype): atype
  match s.lookup(v)
    Just(a) -> a
    Nothing -> def

// substitution, free variables and alpha-equivalence

pub fun vtype/subst(s: sub, t: vtype): div vtype
  match t
    VPtr(a) -> VPtr(atype/subst(s, a))
    VSum(ts) -> VSum(ts.map(fn((c, x)) (c, vtype/subst(s, x))))
    VProd(fs) -> VProd(fs.map(fn((f, x)) (f, vtype/subst(s, x))))
    VExists(tvs, b) -> VExists(tvs, vtype/subst(s.delete-all(tvs), b))
    VUnit -> t
    VRaw -> t
    VReuse(f, n, p) -> VReuse(f, n, p.map(fn(c) subst-contents(s, c)))
    VCtx(f, a, b) -> VCtx(f, atype/subst(s, a), atype/subst(s, b))
    VCell(n, a) -> VCell(n, atype/subst(s, a))
    VOrNull(b) -> VOrNull(vtype/subst(s, b))
    VToken -> t

pub fun atype/subst(s: sub, a: atype): div atype
  match a
    AVar(v) -> s.lookup-or(v, a)
    AApp(v, ts) -> apply-a(s.lookup-or(v, AVar(v)), ts.map(fn(t) atype/subst(s, t)))
    ACon(n, ts) -> ACon(n, ts.map(fn(t) atype/subst(s, t)))
    AAny -> a
    APrim -> a
    ABox(t) -> ABox(vtype/subst(s, t))
    AScalar -> a
    ASum(ts) -> ASum(ts.map(fn((i, t)) (i, atype/subst(s, t))))
    AFun(ps, r) -> AFun(ps.map(fn((m, p)) (m, vtype/subst(s, p))), vtype/subst(s, r))
    AForall(tvs, b) -> AForall(tvs, atype/subst(s.delete-all(tvs), b))
    ALam(tvs, b) -> ALam(tvs, atype/subst(s.delete-all(tvs), b))
    ALazy(l, b) -> ALazy(atype/subst(s, l), atype/subst(s, b))
    AUnit -> AUnit

pub fun ty/subst(s: sub, t: ty): div ty
  match t
    A(a) -> A(atype/subst(s, a))
    V(v) -> V(vtype/subst(s, v))

pub fun ty/ftv(t: ty): div list<tvar>
  match t
    A(a) -> a.ftv
    V(v) -> v.ftv

pub fun ty/alpha-eq(t1: ty, t2: ty): div bool
  match (t1, t2)
    (A(a), A(b)) -> alpha-eq(a, b)
    (V(a), V(b)) -> alpha-eq(a, b)
    _ -> False

// instantiate type variables
pub fun vtype/inst(tvs: list<tvar>, tys: list<atype>, t: vtype): div vtype
  vtype/subst(map/from-list(zip(tvs, tys)), t)

pub fun atype/inst(tvs: list<tvar>, tys: list<atype>, t: atype): div atype
  atype/subst(map/from-list(zip(tvs, tys)), t)

pub fun ty/inst(tvs: list<tvar>, tys: list<atype>, t: ty): div ty
  ty/subst(map/from-list(zip(tvs, tys)), t)

// Transform descriptions without changing the runtime type of a credit.
pub fun map-reuse-contents(f: (maybe<contents>) -> maybe<contents>, t: vtype): div vtype
  traverse-reuse-contents(f, t)

pub fun traverse-reuse-contents(f: (maybe<contents>) -> <div|e> maybe<contents>, t: vtype): <div|e> vtype
  match t
    VPtr(a) -> VPtr(traverse-reuse-contents-a(f, a))
    VSum(ts) -> VSum(ts.map(fn((c, s)) (c, traverse-reuse-contents(f, s))))
    VProd(fs) -> VProd(fs.map(fn((fl, s)) (fl, traverse-reuse-contents(f, s))))
    VExists(vs, b) -> VExists(vs, traverse-reuse-contents(f, b))
    VReuse(fl, n, p) -> VReuse(fl, n, f(p))
    VCtx(fl, a, b) -> { val a' = traverse-reuse-contents-a(f, a); VCtx(fl, a', traverse-reuse-contents-a(f, b)) }
    VCell(n, a) -> VCell(n, traverse-reuse-contents-a(f, a))
    VOrNull(b) -> VOrNull(traverse-reuse-contents(f, b))
    VToken -> t
    VUnit -> t
    VRaw -> t

fun traverse-reuse-contents-a(f: (maybe<contents>) -> <div|e> maybe<contents>, a: atype): <div|e> atype
  match a
    ABox(t) -> ABox(traverse-reuse-contents(f, t))
    AScalar -> a
    ASum(ts) -> ASum(ts.map(fn((i, t)) (i, traverse-reuse-contents-a(f, t))))
    AFun(ps, r) -> { val ps' = ps.map(fn((m, t)) (m, traverse-reuse-contents(f, t))); AFun(ps', traverse-reuse-contents(f, r)) }
    AForall(vs, b) -> AForall(vs, traverse-reuse-contents-a(f, b))
    AApp(v, ts) -> AApp(v, ts.map(fn(t) traverse-reuse-contents-a(f, t)))
    ACon(n, ts) -> ACon(n, ts.map(fn(t) traverse-reuse-contents-a(f, t)))
    ALam(vs, b) -> ALam(vs, traverse-reuse-contents-a(f, b))
    ALazy(l, b) -> { val l' = traverse-reuse-contents-a(f, l); ALazy(l', traverse-reuse-contents-a(f, b)) }
    AUnit -> a
    AAny -> a
    APrim -> a
    AVar -> a

pub fun forall-a(tvs: list<tvar>, a: atype): atype
  match tvs
    Nil -> a
    _ -> AForall(tvs, a)

// the product of fields named by their position (`prodFields`)
pub fun prod-v(ts: list<vtype>): vtype
  prod-fields(ts.map-indexed(fn(i, t) (pos-field(i), t)))

// the product of fields; one field is not wrapped
pub fun prod-fields(fs: list<(field,vtype)>): vtype
  match fs
    Nil -> VUnit
    [(_, t)] -> t
    _ -> VProd(fs)

// the top type `any` of `[up]`, which also instantiates unconstrained type variables
pub val at-any: atype = AAny

pub val vt-int: vtype = VPtr(APrim(PInt))
pub val vt-string: vtype = VPtr(APrim(PString))
pub val vt-char: vtype = VRaw(RChar)
pub val vt-float: vtype = VRaw(RFloat64)

// type application, with β-reduction of type lambdas
pub fun apply-a(f: atype, ts: list<atype>): div atype
  match ts
    Nil -> f
    _ -> match f
      AVar(v) -> AApp(v, ts)
      AApp(v, ss) -> AApp(v, ss ++ ts)
      ACon(n, ss) -> ACon(n, ss ++ ts)
      ALam(vs, b) | vs.length == ts.length -> atype/inst(vs, ts, b)
                  | vs.length > ts.length -> ALam(vs.drop(ts.length), atype/inst(vs.take(ts.length), ts, b))
      _ -> AApp(-1, ts)

pub fun vtype/ftv(t: vtype): div list<tvar>
  match t
    VPtr(a) -> a.ftv
    VSum(ts) -> ts.flatmap(fn((_, s)) s.ftv)
    VProd(fs) -> fs.flatmap(fn((_, s)) s.ftv)
    VExists(vs, b) -> b.ftv.filter(fn(v) !vs.any(fn(w) w == v))
    VUnit -> []
    VRaw -> []
    VReuse(_, _, p) -> match p { Just(c) -> ftv-contents(c); Nothing -> [] }
    VCtx(_, a, b) -> a.ftv ++ b.ftv
    VCell(_, a) -> a.ftv
    VOrNull(b) -> b.ftv
    VToken -> []

pub fun atype/ftv(a: atype): div list<tvar>
  match a
    AVar(v) -> [v]
    AApp(v, ts) -> Cons(v, ts.flatmap(atype/ftv))
    ACon(_, ts) -> ts.flatmap(atype/ftv)
    AAny -> []
    APrim -> []
    ABox(t) -> t.ftv
    AScalar -> []
    ASum(ts) -> ts.flatmap(fn((_, t)) t.ftv)
    AFun(ps, r) -> ps.flatmap(fn((_, p)) p.ftv) ++ r.ftv
    AForall(vs, b) -> b.ftv.filter(fn(v) !vs.any(fn(w) w == v))
    ALam(vs, b) -> b.ftv.filter(fn(v) !vs.any(fn(w) w == v))
    ALazy(l, b) -> l.ftv ++ b.ftv
    AUnit -> []

pub fun is-ptr(t: vtype): bool
  match t
    VPtr -> True
    _ -> False

pub fun vtype/alpha-eq(s: vtype, t: vtype): div bool
  match (s, t)
    (VPtr(a), VPtr(b)) -> alpha-eq(a, b)
    (VSum(ss), VSum(ts)) -> eq-vs(ss.map(snd), ts.map(snd))
    (VProd(fs), VProd(gs)) -> eq-vs(fs.map(snd), gs.map(snd))
    (VExists(as1, a), VExists(bs, b)) | as1.length == bs.length -> alpha-eq(a, vtype/inst(bs, as1.map(AVar), b))
    (VReuse(f, n, p), VReuse(g, m, q)) -> f == g && n == m && eq-contents-maybe(p, q)
    (VCtx(f, a, b), VCtx(g, c, d)) -> f == g && alpha-eq(a, c) && alpha-eq(b, d)
    (VCell(n, a), VCell(m, b)) -> n == m && alpha-eq(a, b)
    (VOrNull(a), VOrNull(b)) -> alpha-eq(a.un-null, b.un-null)
    _ -> s == t

// Contents are descriptions, so only their structural forms need type substitution.
fun subst-contents(s: sub, Contents(k, p, t): contents): div contents
  fun go(v: vval): div vval
    match v
      Inj(i, x, w) -> Inj(i, vtype/subst(s, x), go(w))
      Tuple(xs) -> Tuple(xs.map(go))
      Pack(x, ts, w) -> Pack(vtype/subst(s, x), ts.map(fn(a) atype/subst(s, a)), go(w))
      TyApp(w, ts) -> TyApp(go(w), ts.map(fn(a) atype/subst(s, a)))
      Up(w) -> Up(go(w))
      _ -> v
  Contents(k, p.map(go), vtype/subst(s, t))

fun ftv-contents(Contents(_, p, t): contents): div list<tvar>
  fun go(v: vval): div list<tvar>
    match v
      Inj(_, s, x) -> s.ftv ++ go(x)
      Tuple(xs) -> xs.flatmap(go)
      Pack(s, ts, x) -> s.ftv ++ ts.flatmap(atype/ftv) ++ go(x)
      TyApp(x, ts) -> go(x) ++ ts.flatmap(atype/ftv)
      Up(x) -> go(x)
      _ -> []
  (match p { Just(v) -> go(v); Nothing -> [] }) ++ t.ftv

fun eq-contents-maybe(p0: maybe<contents>, q0: maybe<contents>): div bool
  match (p0, q0)
    (Nothing, Nothing) -> True
    (Just(Contents(k, p, s)), Just(Contents(l, q, t))) ->
      val same-desc = match (p, q)
                        (Nothing, _) -> q.is-nothing
                        (Just(p'), Just(q')) -> eq-contents(p', q')
                        (Just, Nothing) -> False
      k == l && alpha-eq(s, t) && same-desc
    _ -> False

// descriptions are equal up to their normal form (`collapse`)
fun eq-contents(p0: vval, q0: vval): div bool
  fun go(p: vval, q: vval): div bool
    match (p, q)
      (Inj(i, t, x), Inj(j, u, y)) -> i == j && alpha-eq(t, u) && go(x, y)
      (Tuple(xs), Tuple(ys)) -> xs.length == ys.length && zip(xs, ys).all(fn((a, b)) go(a, b))
      (Pack(t, ts, x), Pack(u, us, y)) -> alpha-eq(t, u) && eq-as(ts, us) && go(x, y)
      (TyApp(x, ts), TyApp(y, us)) -> go(x, y) && eq-as(ts, us)
      (Up(x), Up(y)) -> go(x, y)
      _ -> p == q
  go(p0.collapse, q0.collapse)

// The normal form of a description: a value built from the children of a variable is that
// variable, as in `(z.f₀, ..., z.fₙ₋₁) = z` and `injᵢ z.injᵢ = z`.
pub fun collapse(v: vval): div vval
  fun parent-at(s: step, w: vval): maybe<path>
    match w
      Var(Path(x, ss)) | !ss.is-nil -> match ss.last
        Just(l) | l == s -> Just(Path(x, ss.init))
        _ -> Nothing
      _ -> Nothing
  match v
    Tuple(ws) ->
      val ws' = ws.map(collapse)
      val parents = ws'.map-indexed(fn(i, w) parent-at(SField(i, pos-field(i)), w))
      val found = parents.flatmap(fn(m) match m { Just(x) -> [x]; Nothing -> [] })
      if found.length != parents.length then Tuple(ws')
      else match found
        Cons(x, xs) | xs.all(fn(y) y == x) -> Var(x)
        _ -> Tuple(ws')
    Inj(i, t, w) ->
      val w' = w.collapse
      match parent-at(SInjV(i, tag-con(i)), w')
        Just(x) -> Var(x)
        Nothing -> Inj(i, t, w')
    Pack(t, ts, w) ->
      val w' = w.collapse
      match parent-at(SPack, w')
        Just(x) -> Var(x)
        Nothing -> Pack(t, ts, w')
    TyApp(w, ts) -> TyApp(w.collapse, ts)
    Up(w) -> Up(w.collapse)
    _ -> v

fun eq-vs(ss: list<vtype>, ts: list<vtype>): div bool
  ss.length == ts.length && zip(ss, ts).all(fn((a, b)) alpha-eq(a, b))

fun eq-as(ss: list<atype>, ts: list<atype>): div bool
  ss.length == ts.length && zip(ss, ts).all(fn((a, b)) alpha-eq(a, b))

pub fun atype/alpha-eq(s: atype, t: atype): div bool
  match (s, t)
    (ACon(n, ss), ACon(m, ts)) -> n == m && eq-as(ss, ts)
    (AApp(v, ss), AApp(w, ts)) -> v == w && eq-as(ss, ts)
    (ABox(a), ABox(b)) -> alpha-eq(a, b)
    (AScalar(a), AScalar(b)) -> a == b
    (ASum(ss), ASum(ts)) -> ss.map(fst) == ts.map(fst) && eq-as(ss.map(snd), ts.map(snd))
    (AFun(ps, r), AFun(qs, r')) -> eq-vs(ps.map(snd), qs.map(snd)) && alpha-eq(r, r')
    (AForall(as1, a), AForall(bs, b)) | as1.length == bs.length -> alpha-eq(a, atype/inst(bs, as1.map(AVar), b))
    (ALam(as1, a), ALam(bs, b)) | as1.length == bs.length -> alpha-eq(a, atype/inst(bs, as1.map(AVar), b))
    (ALazy(l, a), ALazy(k, b)) -> alpha-eq(l, k) && alpha-eq(a, b)
    _ -> s == t

// The duplication rule: a variable of type `t` may be duplicated
pub fun check-dup-type(t: ty): either<string, ()>
  match t
    V(VReuse) -> Left("dup of a reuse credit")
    V(VCell) -> Left("dup of a cell")
    V(VToken) -> Left("dup of a token")
    _ -> Right(())

// Boxed sum alternatives must have a tag determined by their construction: sums are flat and
// their tags are increasing.
pub fun is-shape(a: atype): bool
  fun is-alt(t: atype): bool
    match t
      AUnit -> True
      ABox -> True
      _ -> False
  match a
    ASum(ts) -> !ts.is-nil && ts.all(fn((i, t)) i >= 0 && t.is-alt)
                && zip(ts, ts.drop(1)).all(fn(((i, _), (j, _))) i < j)
    _ -> a.is-alt

// Credits, cells and tokens have ownership but no reference count: duplication cannot create
// another owner, so they are not stored in a heap block or captured by a closure.
pub fun contains-linear(t: ty): div bool
  match t
    V(v) -> match v
      VPtr(a) -> contains-linear(A(a))
      VProd(fs) -> fs.any(fn((_, s)) contains-linear(V(s)))
      VSum(ts) -> ts.any(fn((_, s)) contains-linear(V(s)))
      VExists(_, b) -> contains-linear(V(b))
      VUnit -> False
      VRaw -> False
      VReuse -> True
      VCtx -> False
      VCell -> True
      VToken -> True
      VOrNull(b) -> contains-linear(V(b))
    A(a) -> match a
      ABox(v) -> contains-linear(V(v))
      AScalar -> False
      ASum(ts) -> ts.any(fn((_, s)) contains-linear(A(s)))
      AForall(_, b) -> contains-linear(A(b))
      ALam(_, b) -> contains-linear(A(b))
      ALazy(l, b) -> contains-linear(A(l)) || contains-linear(A(b))
      ACon(_, ts) -> ts.any(fn(s) contains-linear(A(s)))
      AApp(_, ts) -> ts.any(fn(s) contains-linear(A(s)))
      AVar -> False
      AFun -> False
      AUnit -> False
      AAny -> False
      APrim -> False

// `V?` contains no credits or cells, and no heap block contains a `V?` (see "Nullable values"
// in `Syntax`)
pub fun well-null(ty: ty): div bool
  match ty
    V(t) -> well-null-v(t)
    A(a) -> well-null-a(a)

fun well-null-v(t: vtype): div bool
  match t
    VOrNull(b) -> !contains-linear(V(b)) && well-null-v(b)
    VPtr(a) -> well-null-a(a)
    VSum(ts) -> ts.all(fn((_, s)) well-null-v(s))
    VProd(fs) -> fs.all(fn((_, s)) well-null-v(s))
    VExists(_, b) -> well-null-v(b)
    VReuse(_, _, p) -> match p { Just(Contents(_, _, s)) -> well-null-v(s); Nothing -> True }
    VCtx(_, a, b) -> well-null-a(a) && well-null-a(b)
    VCell(_, a) -> well-null-a(a)
    VToken -> True
    VUnit -> True
    VRaw -> True

fun well-null-a(a: atype): div bool
  match a
    ABox(v) -> no-null(v) && well-null-v(v)
    AFun(ps, r) -> ps.all(fn((_, p)) well-null-v(p)) && well-null-v(r)
    ASum(ts) -> ts.all(fn((_, s)) well-null-a(s))
    AForall(_, b) -> well-null-a(b)
    ALam(_, b) -> well-null-a(b)
    ALazy(l, b) -> well-null-a(l) && well-null-a(b)
    ACon(_, ts) -> ts.all(well-null-a)
    AApp(_, ts) -> ts.all(well-null-a)
    AScalar -> True
    AVar -> True
    AUnit -> True
    AAny -> True
    APrim -> True

// the unboxed parts of the contents of a block
fun no-null(v: vtype): div bool
  match v
    VOrNull -> False
    VSum(ts) -> ts.all(fn((_, s)) no-null(s))
    VProd(fs) -> fs.all(fn((_, s)) no-null(s))
    VExists(_, b) -> no-null(b)
    _ -> True

// `V?`, where `V??` is `V?`
pub fun or-null(t: vtype): vtype
  match t
    VOrNull -> t
    _ -> VOrNull(t)

// the type `V` of `V?`, or the type itself
pub fun un-null(t: vtype): div vtype
  match t
    VOrNull(s) -> s.un-null
    _ -> t

// a function applied to `V` in `V?`, or to the type itself
pub fun under-null(f: (vtype) -> e vtype, t: vtype): e vtype
  match t
    VOrNull(s) -> or-null(f(s))
    _ -> f(t)

// Whether a result may be the dummy of a yield: `V?`, or `V? ⊗ KCtx` (see "Effect yields" in
// `Syntax`).
pub fun yields(t: vtype): bool
  match t.un-token.default(t)
    VOrNull -> True
    _ -> False

// `|V|`: the type without any `?` or token (a token is 𝟙, and a token field of a product
// or a token parameter of a function is left out), also under boxes, type arguments and
// function types (`[cast-ev]`)
pub fun erase-ev(t: vtype): div vtype
  match t
    VOrNull(v) -> v.erase-ev
    VToken -> VUnit
    VPtr(a) -> VPtr(erase-a(a))
    VSum(ts) -> VSum(ts.map(fn((c, s)) (c, s.erase-ev)))
    VProd(fs) -> prod-fields(fs.filter(fn((_, s)) !s.is-token).map(fn((f, s)) (f, s.erase-ev)))
    VExists(vs, b) -> VExists(vs, b.erase-ev)
    VReuse(fl, n, p) -> VReuse(fl, n, p.map(fn(Contents(k, v, s)) Contents(k, v, s.erase-ev)))
    VCtx(fl, a, b) -> VCtx(fl, erase-a(a), erase-a(b))
    VCell(n, a) -> VCell(n, erase-a(a))
    VUnit -> t
    VRaw -> t

fun erase-a(a: atype): div atype
  match a
    ABox(v) -> ABox(v.erase-ev)
    ASum(ts) -> ASum(ts.map(fn((i, s)) (i, erase-a(s))))
    AFun(ps, r) -> AFun(ps.filter(fn((_, p)) !p.is-token).map(fn((m, p)) (m, p.erase-ev)), r.erase-ev)
    AForall(vs, b) -> AForall(vs, erase-a(b))
    AApp(v, ts) -> AApp(v, ts.map(erase-a))
    ACon(n, ts) -> ACon(n, ts.map(erase-a))
    ALam(vs, b) -> ALam(vs, erase-a(b))
    ALazy(l, b) -> ALazy(erase-a(l), erase-a(b))
    AScalar -> a
    AUnit -> a
    AVar -> a
    AAny -> a
    APrim -> a

// the effect token
pub fun is-token(t: vtype): bool
  match t
    VToken -> True
    _ -> False

// whether a value of a type holds a token (not behind a pointer)
pub fun holds-token(t: vtype): div bool
  match t
    VToken -> True
    VProd(fs) -> fs.any(fn((_, s)) s.holds-token)
    VSum(ts) -> ts.any(fn((_, s)) s.holds-token)
    VExists(_, b) -> b.holds-token
    _ -> False

// the result `V` of a token-threaded function as `V ⊗ KCtx`
pub fun with-token(v: vtype): vtype
  prod-v([v, VToken])

// the result `V` of `V ⊗ KCtx`, if it is one
pub fun un-token(t: vtype): maybe<vtype>
  match t
    VProd([(_, v), (_, VToken)]) -> Just(v)
    _ -> Nothing

// the parameters of a function without its token, and whether it has one
pub fun token-param(ps: list<(a,vtype)>): (list<(a,vtype)>, bool)
  match ps.reverse
    Cons((_, VToken), rest) -> (rest.reverse, True)
    _ -> (ps, False)

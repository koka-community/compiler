//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Coercions between the IR types that elaboration gives a Koka value at its uses.
module compiler/backend/typed/elab/coerce

import std/data/map
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/pretty
import compiler/lidar/elab/type-match
import compiler/lidar/elab/representation
import compiler/backend/typed/elab/monad

fun cmp-k(k1: kont, k2: kont): kont
  fn(e) k1(k2(e))

fun null-body(t: vtype): maybe<vtype>
  match t
    VOrNull(b) -> Just(b)
    _ -> Nothing

// a pointer to a value `w : A`, generalized at `(∀ā. A)*`
pub fun gen-val(t: vtype, w: aval): elab (kont, vval)
  match t
    VPtr(AForall(_, a)) -> gen-ptr(t, Ptr(a, w))
    VPtr(a) -> gen-ptr(t, Ptr(a, w))
    _ -> q-fail("not a pointer type: " ++ t.ppr)

// a pointer `v : A*`, generalized at `(∀ā. A)*`
pub fun gen-ptr(t: vtype, v: vval): elab (kont, vval)
  match t
    VPtr(AForall(tvs, _)) ->
      val x = fresh("l")
      (fn(e) Let(x, t, Gen(tvs, Ret(v)), e), Var(x))
    _ -> (id, v)

// A value is injected into `W?` by `[some]`. A value `V?` (a result that Koka does not test)
// is used as a `V` after a test for null (`extract-null`), and as a `W?` by a test that maps
// its V. A function used where its results may yield (`adds-null`) is cast (`[cast-ev]`), not
// eta-expanded: it does not yield, so the tests of its callers take the non-yielding branch.
pub fun coerce(from: vtype, to: vtype, v: vval): elab (kont, vval)
  val to-null = null-body(to)
  val from-null = null-body(from)
  if alpha-eq(from, to) then (id, v)
  elif to-null.is-just && !is-null(from) then
    val (k, v') = coerce(from, to-null.default(to), v)
    (k, Some(v'))
  elif from-null.is-just && !is-null(to) then
    val f = from-null.default(from)
    val (k1, w) = extract-null(f, v)
    val (k2, u) = coerce(f, to, w)
    (cmp-k(k1, k2), u)
  elif from-null.is-just && to-null.is-just && !adds-null(from, to) then
    map-null(from-null.default(from), to-null.default(to), v)
  elif adds-null(from, to) then cast-v(from, to, v)
  elif !is-ptr(from) && alpha-eq(to, boxrep(from)) then box-v(from, v)
  elif !is-ptr(to) && alpha-eq(from, boxrep(to)) then unbox-v(to, v)
  else
    val pair = match (from, to)
      (VPtr(a), VPtr(b)) -> fun-pair(a, b)
      _ -> Nothing
    match pair
      Just(FunTypes(tvs, itvs, ps, r, qs, s)) -> wrap-fun(tvs, itvs, ps, r, qs, s, v)
      Nothing ->
        val poly = match from
          VPtr(AForall(tvs, a)) -> type-match(tvs, a, ptr-a(to)).map(fn(s) (tvs, a, s))
          _ -> Nothing
        match poly
          Just((tvs, a, s)) -> inst-poly(tvs, a, s, v, to)
          Nothing -> q-fail("cannot coerce " ++ from.ppr ++ " to " ++ to.ppr)

// a sum is boxed by a case on it (and on its nested sums), and each alternative builds the whole
// boxed value at once, so that no variable is bound at a boxed type
fun box-v(t: vtype, v: vval): elab (kont, vval)
  if is-multi-sum(t) then
    val r = fresh("b")
    val ba = box-a(t)
    val body = leaf-av(t, v, fn(i, a) Ret(Ptr(ba, inj-a(shape-leaves(t), i, a))))
    (fn(e) Let(r, VPtr(ba), body, e), Var(r))
  else match t
    VRaw(r) -> (id, Ptr(AScalar(r), Scalar(v)))
    _ -> match scalar-field(t)
      Just(s) ->
        val (k1, w) = field-of(t, v)
        val (k2, b) = box-v(s, w)
        (cmp-k(k1, k2), b)
      Nothing -> (id, Ptr(box-a(t), box-leaf(t, v)))

// the only field `w` of `v : t` (`scalar-field`)
fun field-of(t: vtype, v: vval): elab (kont, vval)
  match t
    VProd(fs) ->
      val x = fresh("f")
      val i = leaf-field(fs)
      val fi = match fs[i]
        Just((_, fi)) -> fi
        Nothing -> q-fail("field-of: no leaf field")
      val (k, w) = field-of(fi, Var(x))
      (fn(e) Proj(v, i, x, k(e)), w)
    VExists(tvs, b) ->
      val x = fresh("f")
      val (k, w) = field-of(b, Var(x))
      (fn(e) Unpack(v, tvs, x, k(e)), w)
    _ -> (id, v)

// the boxed leaf of `v : t` and its position in `shape-leaves(t)`, given to the continuation in
// every alternative
fun leaf-av(t: vtype, v: vval, k: (int, aval) -> elab vexpr): elab vexpr
  match t
    VSum(ts) | is-multi-sum(t) ->
      val alts = list(0, ts.length - 1).zip(zip(leaf-starts(ts), ts)).map fn((i, (start, (c, ti))))
        val y = match v
          Var(z) -> child(z, SInjV(i, c))
          _ -> fresh("y")
        val body = leaf-av(ti, Var(y), fn(j, a) k(j + start, a))
        (i, y, body)
      CaseV(v, alts)
    _ -> k(0, box-leaf(t, v))

fun unbox-v(t: vtype, v: vval): elab (kont, vval)
  val a = fresh("u")
  val (k, w) = unbox-av(t, a)
  (fn(e) Deref(v, a, k(e)), w)

fun unbox-av(t: vtype, a: path): elab (kont, vval)
  fun unbox(is-raw: bool): elab (kont, vval)
    val x = fresh("x")
    (fn(e) if is-raw then Unscalar(a, x, e) else Unbox(a, x, e), Var(x))
  match scalar-field(t)
    Just(s) ->
      val (k, w) = unbox-av(s, a)
      (k, with-field(t, w))
    Nothing -> match t
      VUnit -> (id, UnitV)
      VSum(ts) | is-multi-sum(t) ->
        val r = fresh("s")
        val body = case-sum(leaf-cons(ts), shape-leaves(t), a, fn(j, y) { val (k, w) = unbox-leaf(t, j, y); k(Ret(w)) })
        (fn(e) Let(r, t, body, e), Var(r))
      VRaw -> unbox(True)
      _ -> unbox(False)

// the value of type `t` whose leaf at position `j` is `y`
fun unbox-leaf(t: vtype, j: int, y: path): elab (kont, vval)
  match t
    VSum(ts) | is-multi-sum(t) ->
      val (i, start) = list(0, ts.length - 1).zip(leaf-starts(ts)).filter(fn((_, s)) s <= j).last.default((0, 0))
      val ti = match ts[i]
        Just((_, ti)) -> ti
        Nothing -> q-fail("unbox-leaf: no alternative")
      val (k, w) = unbox-leaf(ti, j - start, y)
      (k, Inj(i, t, w))
    _ -> unbox-av(t, y)

// whether two types differ only in their `?`s and tokens, but not in a token at the top, so
// that `[cast-ev]` relates them
fun castable(from: vtype, to: vtype): div bool
  alpha-eq(erase-ev(from), erase-ev(to)) && holds-token(from) == holds-token(to)

// `to` is `from` with `?`s and tokens added to the results of functions (`V` to `V? ⊗ KCtx`),
// where function parameters are contravariant and all other types are compared as they are
fun adds-null(from: vtype, to: vtype): div bool
  fun adds-a(a: atype, b: atype): div bool
    match (a, b)
      (AFun(ps, r), AFun(qs, s)) ->
        val (ps0, pk) = token-param(ps)
        val (qs0, qk) = token-param(qs)
        (qk || !pk) && ps0.length == qs0.length && zip(ps0, qs0).all(fn(((m, p), (n, q))) m == n && adds-null(q, p)) && adds-null(r, s)
      (AForall(as1, a1), AForall(bs, b1)) -> as1.length == bs.length && adds-a(a1, atype/inst(bs, as1.map(AVar), b1))
      _ -> False
  if alpha-eq(from, to) then True
  else match (un-token(to), un-token(from))
    (Just(t), Nothing) -> adds-null(from, t)
    (Just(t), Just(f)) -> adds-null(f, t)
    _ -> match (from, to)
      (_, VOrNull(t)) | !is-null(from) -> adds-null(from, t)
      (VOrNull(f), VOrNull(t)) -> adds-null(f, t)
      (VPtr(a), VPtr(b)) -> adds-a(a, b)
      _ -> False

// The V of `v : V?`, which is not null as Koka does not test it: `let x : V = is-null v of
// { null -> unreachable; y -> ret y }`. In the definitions that pass on a dummy where Koka
// expects a value (`trusted`), it is cast instead.
fun extract-null(f: vtype, v: vval): elab (kont, vval)
  if env().trusted then cast-v(or-null(f), f, v)
  else
    val x = fresh("x")
    val y = fresh("y")
    (fn(e) Let(x, f, IsNull(v, Unreachable(Nothing, f), (y, Ret(Var(y)))), e), Var(x))

// `v : V?` at `W?`: the null is the null of W, and the V is coerced to W
fun map-null(f: vtype, t: vtype, v: vval): elab (kont, vval)
  val x = fresh("x")
  val y = fresh("y")
  val (k, w) = coerce(f, t, Var(y))
  (fn(e) Let(x, or-null(t), IsNull(v, Ret(Null(t)), (y, k(Ret(Some(w))))), e), Var(x))

// `v` at the type `to` (`[cast-ev]`)
fun cast-v(from: vtype, to: vtype, v: vval): elab (kont, vval)
  val x = fresh("c")
  (fn(e) Let(x, to, CastEv(from, to, Ret(v)), e), Var(x))

// The value `v` of a generic type instantiated at `from`, at its Koka instance `to`. The IR
// has no effects, so the `?`s and tokens of `from` follow the effect variables of the generic type, while
// `to` follows their instances. Where these differ only in `?`s and tokens (an effect variable
// instantiated at a total effect), a function value is wrapped (`wrapped`), whose results are
// tested for null, and a value that holds functions under a type constructor, as in
// `list<(int, KCtx) -> int? ⊗ KCtx>` at `list<(int) -> int>`, is cast (`[cast-ev]`): this
// trusts Koka's typing. A `V?` at a `V` is tested for null (`extract-null`).
pub fun coerce-inst(from: vtype, to: vtype, v: vval): elab (kont, vval)
  match from
    VOrNull(f) | !is-null(to) ->
      val (k1, w) = extract-null(f, v)
      val (k2, u) = coerce-inst(f, to, w)
      (cmp-k(k1, k2), u)
    _ ->
      if !alpha-eq(from, to) && castable(from, to) && !wrapped(from, to) then cast-v(from, to, v)
      else coerce(from, to, v)

// A function value whose type differs only in `?`s and tokens, but not as `adds-null`, is
// wrapped (`wrap-fun`), so that its results are tested for null rather than cast
pub fun wrapped(from: vtype, to: vtype): div bool
  match (from, to)
    (VPtr(a), VPtr(b)) -> fun-pair(a, b).is-just && !adds-null(from, to)
    _ -> False

fun is-null(t: vtype): bool
  match t
    VOrNull -> True
    _ -> False

// The expression `e : from` at the type `to`. Where both may be the dummy of a yield, a
// result `U? ⊗ KCtx` is tested for a yield (`[if-yielding]` on its token), its U is
// extracted (`[is-null]`), and the yielding branch is the dummy (`yielded-with`).
// Otherwise, Koka does not test the result: it knows that it cannot yield (such as the
// result of an effect-polymorphic function at a total effect, of a `deref`, or of a call
// through `unsafe-total-cast`, which makes it look total), or the code tests the flag itself
// (`std/core/hnd`, and its `local-var` and `finally` where they are inlined: there the result
// may be a dummy, which elaboration passes on at `V?` to `prompt-local-var` or
// `finally-prompt`). A result that differs from `to` only in `?`s and tokens is then cast
// (`[cast-ev]`), except that its `?` at the top is removed by a test for null (`checked`),
// added by `[some]`, and a function value is wrapped (`wrapped`). A coercion (such as an unboxing) would inspect a dummy, so it is tested,
// and the yielding branch passes on a dummy of the type `to` (cast from `to?`), as Koka does.
//
// The token of a token-threaded `to` is that of `from`, or the current token (`take-token`)
// if `from` has none. A `from` with a token is coerced only to a `to` with one: code without
// a token calls a function that takes one in a `[total]` region (`region`), whose result
// has a token.
pub fun coerce-expr(from: vtype, to: vtype, e: vexpr): elab vexpr
  coerce-result(False, from, to, e)

// `coerce-expr` of a call that always yields (a yield primitive of `std/core/hnd`, which
// returns the dummy with the flag set): if its result is tested for a yield, the branch that
// does not yield is `unreachable`.
pub fun coerce-yielded(from: vtype, to: vtype, e: vexpr): elab vexpr
  coerce-result(True, from, to, e)

fun coerce-result(always: bool, from: vtype, to: vtype, e: vexpr): elab vexpr
  val tt = un-token(to)
  val ft = un-token(from)
  if alpha-eq(from, to) then e
  elif tt.is-just && ft.is-nothing then
    val (kt, k) = take-token()
    kt(coerce-to(from, tt.default(to), e, fn(v) Ret(Tuple([v, k]))))
  elif castable(from, to) && yields(from) && !yields(to) then checked(from, to, e)
  elif castable(from, to) && (yields(from) || !yields(to)) && !wrapped(from, to) then CastEv(from, to, e)
  elif ft.is-just && tt.is-just then tested(always, ft.default(from), tt.default(to), to, e)
  else coerce-to(from, to, e, Ret)

// `e : U?` or `U? ⊗ KCtx`, which Koka does not test, at `to`: its U is extracted by a test for
// null, which fails only if Koka's typing is wrong (cast instead where `trusted`)
fun checked(from: vtype, to: vtype, e: vexpr): elab vexpr
  if env().trusted then CastEv(from, to, e) else checked-null(from, to, e)

fun checked-null(from: vtype, to: vtype, e: vexpr): elab vexpr
  val r = fresh("r")
  val y = fresh("y")
  val from' = match un-token(from)
    Just(f) -> with-token(un-null(f))
    Nothing -> un-null(from)
  val body = match un-token(from)
    Just ->
      val r0 = fresh("r")
      val k = fresh("k")
      Proj(Var(r), 0, r0, Proj(Var(r), 1, k, IsNull(Var(r0), Unreachable(Nothing, from'), (y, Ret(Tuple([Var(y), Var(k)]))))))
    Nothing -> IsNull(Var(r), Unreachable(Nothing, from'), (y, Ret(Var(y))))
  coerce-expr(from', to, Let(r, from, e, body))

// `e : from`, which is not the dummy, at `to`, given the tail `ret` of a value
fun coerce-to(from: vtype, to: vtype, e: vexpr, ret: (vval) -> vexpr): elab vexpr
  val r = fresh("r")
  val (k, v) = coerce(from, to, Var(r))
  Let(r, from, e, k(ret(v)))

// `e : from₀ ⊗ KCtx` at `to₀ ⊗ KCtx` (`to`), tested for a yield if `from₀` may be the dummy
// (whose branch that does not yield is `unreachable` if `e` always yields)
fun tested(always: bool, from0: vtype, to0: vtype, to: vtype, e: vexpr): elab vexpr
  val r = fresh("r")
  val r0 = fresh("r")
  val k = fresh("k")
  val (k1, w) = extract(from0, r0, to)
  val (k2, v) = coerce(un-null(from0), to0, w)
  fun value(t: path): vexpr
    k1(k2(Ret(Tuple([v, Var(t)]))))
  val test = if yields(from0) then
               val k3 = fresh("k")
               val k2' = fresh("k")
               IfYielding(Var(k), (k3, yielded-with(to, Var(k3))), (k2', if always then Unreachable(Nothing, to) else value(k2')))
             else value(k)
  Let(r, with-token(from0), e, Proj(Var(r), 0, r0, Proj(Var(r), 1, k, test)))

// the value of `r : u` after a test for a yield, extracted if `u` is `V?` (in an expression of
// type `full`)
fun extract(u: vtype, r: path, full: vtype): elab (kont, vval)
  match u
    VOrNull ->
      val y = fresh("y")
      (fn(body) IsNull(Var(r), Unreachable(Nothing, full), (y, body)), Var(y))
    _ -> (id, Var(r))

fun inst-poly(tvs: list<tvar>, a: atype, s: sub, v: vval, to: vtype): elab (kont, vval)
  coerce(VPtr(atype/subst(s, a)), to, TyApp(v, tvs.map(fn(tv) s.lookup(tv).default(at-any))))

// A function `v` with the parameters `ps` as one with the parameters `qs`. The token of the
// wrapper is that of `v`; without one, the result of `v` gets the token of the wrapper, or
// the call of `v` is a `[total]` region (`region`).
fun wrap-fun(tvs: list<tvar>, itvs: list<tvar>, ps: list<(mode,vtype)>, r: vtype, qs: list<(mode,vtype)>, s: vtype, v: vval): elab (kont, vval)
  val ys = qs.map(fn(_) fresh("w"))
  val (qs0, qk) = token-param(qs)
  val (ps0, pk) = token-param(ps)
  val token = if qk then ys.last else Nothing
  val kargs = zip(zip(qs0, ps0), ys).map(fn((((_, q), (_, p)), y)) coerce-inst(q, p, Var(y)))
  val body = token-in(token) {
    with-result(s) {
      fun call()
        val (kt, targs) = take-token-if(pk)
        val c = apply-fun(AFun(ps, r), tapp(v, itvs.map(AVar)), kargs.map(snd) ++ targs)
        val expect = result()
        compose(kargs.map(fst))(kt(coerce-expr(r, expect, c)))
      if pk then region(call) else call()
    }
  }
  val lam = Lam(zip(ys, qs).map(fn((y, (m, q))) (y, m, q)), s, body)
  gen-val(VPtr(forall-a(tvs, AFun(qs, s))), lam)

// Immediately applied coercion adapters need no closure, unless the adapter is a `[total]`
// region in token-threaded code. Bind arguments outside
// the lambda's scope first, so its parameters cannot capture names in later arguments.
// A top-level function is called directly rather than through its static closure. Any
// other function value of type `a` is bound first, so that the closure that `[app]`
// consumes is a child of a variable, which can be duplicated (`[dup]` is on pointers).
pub fun apply-fun(a: atype, f: vval, args: list<vval>): elab vexpr
  match f
    Ptr(_, Lam(ps, _, body)) ->
      if current-token().is-just && has-region(body) then apply-closure(a, f, args) else inline-fun(ps, body, args)
    _ -> match known-fun(f, [])
      Just((g, tys)) -> Call(g, tys, args)
      Nothing -> apply-closure(a, f, args)

fun inline-fun(ps: list<(path,mode,vtype)>, body: vexpr, args: list<vval>): elab vexpr
  val xs = args.map(fn(_) fresh("arg"))
  fun bind((x, t, v): (path, vtype, vval)): kont
    fn(e) Let(x, t, Ret(v), e)
  val actuals = zip(xs, zip(ps, args)).map(fn((x, ((_, _, t), v))) (x, t, v))
  val formals = zip(ps, xs).map(fn(((p, _, t), x)) (p, t, Var(x)))
  compose(actuals.map(bind) ++ formals.map(bind))(body)

fun apply-closure(a: atype, fv: vval, args: list<vval>): elab vexpr
  val s = fresh("f")
  val g = child(s, SDeref)
  Let(s, VPtr(a), Ret(fv), Deref(Var(s), g, App(g, args)))

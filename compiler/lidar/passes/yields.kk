//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Fewer tests for a yield (after `simplify`, before Perceus).

  Elaboration tests the result of every call that may yield where it needs it, which is
  correct but often tests twice, or tests a value that cannot be a dummy. A test of the
  result `r : U? ⊗ KCtx` of `e₁` binds its fields and tests the token (`[if-yielding]`):

    T(e₁; k₃.e₃; k₂.e₂)  ≜  let r = e₁ in let r₀ = r.0 in let k = r.1 in
                            if-yielding k of { yield k₃ -> e₃; k₂ -> e₂ }

  Each rule preserves the types:

  - A bound expression whose results are all `(v, k)` with v not the dummy, and that calls
    nothing that may yield, cannot yield, so it needs no test. (A call whose result is cast
    without a test, such as one under a type abstraction that Koka tests only afterwards, may
    leave the flag set although the results are not the dummy.)

      T(K[ret (v, k')]; k₃.e₃; k₂.e₂)   ~>   let r = K[ret (v, k')] in ... e₂[k₂ := k]

  - A coercion `c` of the result `q` of a call, tested inside the bound expression of another
    test, moves into the continuation, so that one test remains:

      T(K[T(e; j₃.ret (null, j₃); j₂.c)]; k₃.e₃; k₂.e₂)
        ~>   T(K[e]; j₃.e₃[k₃ := j₃]; j₂.let r = c in let r₀ = r.0 in let k = r.1 in e₂[k₂ := k])

    where `c` only uses `q` and its token `j₂`, and cannot yield (as in the first rule).

  - A bound expression whose results are all `some` needs no null test:

      let x : V? = K[ret (some v)] in is-null x of { null -> e₃; x.some -> e₂ }
        ~>   let x : V = K[ret v] in e₂[x.some := x]

    and likewise for `x : V? ⊗ KCtx`, results `(some v, k)`, and the null test of `x.0`.

  - A value that is unboxed only to be boxed again is the boxed value itself (`reboxed`):

      let r : U = e in let x = (let ptr d = r in let box y = d in ret y) in B[box x]
        ~>   let r : U = e in B[r]
*/
module compiler/lidar/passes/yields

import std/data/set
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/passes/common

pub fun yields-program(prog: program): div program
  fun result(d: def): vtype
    match d
      DefFun(res = t) -> t
      DefVal(vtype = t) -> t
  prog(defs = prog.defs.map(fn(d) d.with-body(y-e(result(d), d.body))))

// A test of the result `r : U` of `e` for a yield, as elaboration builds it: the fields `r.0`
// and `r.1` are bound, and the token `r.1` is tested.
struct test
  res: path
  ttype: vtype
  texpr: vexpr
  tval: path
  token: path
  yielding: (path, vexpr)
  cont: (path, vexpr)

fun test-of(expr: vexpr): maybe<test>
  match expr
    Let(r, u, e, Proj(Var(r1), 0, r0, Proj(Var(r2), 1, k, IfYielding(Var(k'), y, c))))
      | r1 == r && r2 == r && k' == k -> Just(Test(r, u, e, r0, k, y, c))
    _ -> Nothing

// the test, or its body `b` in place of the test
fun from-test(t: test): vexpr
  with-fields(t, IfYielding(Var(t.token), t.yielding, t.cont))

fun with-fields(t: test, b: vexpr): vexpr
  Let(t.res, t.ttype, t.texpr, Proj(Var(t.res), 0, t.tval, Proj(Var(t.res), 1, t.token, b)))

// an expression with its result type `w`
fun y-e(w: vtype, expr: vexpr): div vexpr
  fun plain(): div vexpr
    match test-of(expr)
      Just(t) ->
        val te = y-e(t.ttype, t.texpr)
        val (k3, e3) = t.yielding
        val ty = (k3, y-e(w, e3))
        val (k2, e2) = t.cont
        test(w, t(texpr = te, yielding = ty, cont = (k2, y-e(w, e2))))
      Nothing -> match expr
        Let(x, t, e1, e2) -> { val e1' = y-e(t, e1); non-null(Let(x, t, e1', y-e(w, e2))) }
        CastEv(u, t, e) -> CastEv(u, t, y-e(u, e))
        Total(k, e) -> Total(k, y-e(with-token(w), e))
        Gen(tvs, e) -> match w
          VPtr(AForall(bs, a)) -> Gen(tvs, y-e(VPtr(atype/inst(bs, tvs.map(AVar), a)), e))
          _ -> expr
        _ -> descend-e(fn(p) p, y-v, fn(_, e) y-e(w, e), expr)
  match expr
    Let(r, u, e, Let(x, _, c, body)) -> match reboxed(r, u, x, c, body)
      Just(boxed-as) -> y-e(w, Let(r, u, e, boxed-as(r)))
      Nothing -> plain()
    _ -> plain()

fun y-v(v: vval): div vval
  lams-v(fn(_, r, e) y-e(r, e), v)

// a test whose subexpressions are done
fun test(w: vtype, t: test): div vexpr
  val (k2, e2) = t.cont
  val (k3, e3) = t.yielding
  if cannot-yield(t.texpr) then non-null(with-fields(t, rename-path(k2, t.token, e2)))
  else match coerced(t)
    Just((inner, c)) -> if !cannot-yield(c) then from-test(t) else
      val (j2, _) = inner.cont
      val (j3, _) = inner.yielding
      val x = t.res
      test(w, inner(yielding = (j3, rename-path(k3, j3, e3)),
                    cont = (j2, non-null(Let(x, t.ttype, c, Proj(Var(x), 0, t.tval, Proj(Var(x), 1, t.token, rename-path(k2, t.token, e2))))))))
    Nothing -> from-test(t)

// An expression that cannot yield: its results are not the dummy, and it calls nothing that
// may yield (`may-yield`).
fun cannot-yield(expr: vexpr): div bool
  fun valid(v: vval): maybe<vval>
    match v
      Null -> Nothing
      Tuple([Null, _]) -> Nothing   // with the token
      _ -> Just(v)
  !may-yield(expr) && unwrap(valid, Just, expr).is-just

// `let x : V? = e₁ in is-null x of { null -> e₃; x.some -> e₂ }`, where the results of e₁ are
// all `some`, as `let x : V = e₁' in e₂[x.some := x]`, and likewise for `x : V? ⊗ KCtx` and
// the null test of `x.0`
fun non-null(expr: vexpr): div vexpr
  fun some-val(v: vval): maybe<vval>
    match v
      Some(w) -> Just(w)
      Tuple([Some(w), k]) -> Just(Tuple([w, k]))
      _ -> Nothing
  fun non-null-type(s: vtype): maybe<vtype>
    match s
      VOrNull(u) -> Just(u)
      VProd([(f, VOrNull(u)), tok]) -> Just(VProd([(f, u), tok]))
      _ -> Nothing
  fun null-test(x: path, t: vtype, body: vexpr): maybe<(vtype, (vexpr) -> vexpr, path, (path, vexpr))>
    match (t, body)
      (VOrNull(u), IsNull(Var(x'), _, alt)) | x' == x -> Just((u, fn(b) b, x, alt))
      (VProd([(f, VOrNull(u)), tok]), Proj(Var(x1), 0, x0, Proj(Var(x2), 1, k, IsNull(Var(x0'), _, alt))))
        | x1 == x && x2 == x && x0' == x0 -> Just((VProd([(f, u), tok]), fn(b) Proj(Var(x), 0, x0, Proj(Var(x), 1, k, b)), x0, alt))
      _ -> Nothing
  match expr
    Let(x, t, e1, body) -> match null-test(x, t, body)
      Just((t', fields, x0, (y, e2))) ->
        if !fv-e(e2).list.all(fn(z) z.within(y) || !(z.within(x0) || x0.within(z))) then expr
        else match unwrap(some-val, non-null-type, e1)
          Just(e1') -> Let(x, t', e1', fields(rename-path(y, x0, e2)))
          Nothing -> expr
      Nothing -> expr
    _ -> expr

// Whether an expression calls something that may yield: a test, or a cast that removes the `?`
// of a result without a test (such as of a call that Koka tests only after an enclosing type
// abstraction). The flag may then be set although the results are not the dummy. Lambdas do
// not run here.
fun may-yield(expr: vexpr): div bool
  match expr
    IfYielding -> True
    CastEv(u) | yields(u) -> True
    _ -> expr.subexprs.any(may-yield)

// The results of an expression unwrapped by `val`, and the types of its `unreachable`s by `ty`.
// Jumps go to join points within the expression (a bound expression has no joins in scope),
// whose bodies are unwrapped as well.
fun unwrap(fval: (vval) -> maybe<vval>, ty: (vtype) -> maybe<vtype>, expr: vexpr): div maybe<vexpr>
  fun go(e: vexpr): div maybe<vexpr>
    unwrap(fval, ty, e)
  fun all-of(es: list<vexpr>): div maybe<list<vexpr>>
    match es
      Nil -> Just(Nil)
      Cons(e, rest) -> match go(e)
        Just(e') -> all-of(rest).map(fn(rs) Cons(e', rs))
        Nothing -> Nothing
  match expr
    Ret(v) -> fval(v).map(Ret)
    Unreachable(msg, t) -> ty(t).map(fn(t') Unreachable(msg, t'))
    Jump -> Just(expr)
    Let(x, t, e1, e2) -> go(e2).map(fn(e2') Let(x, t, e1, e2'))
    LetGlob(x, g, ts, e) -> go(e).map(fn(e') LetGlob(x, g, ts, e'))
    Join(j, tvs, ps, e1, e2) -> match go(e1)
      Just(e1') -> go(e2).map(fn(e2') Join(j, tvs, ps, e1', e2'))
      Nothing -> Nothing
    CaseLit(v, alts, dflt) -> match all-of(alts.map(snd))
      Just(es) -> go(dflt).map(fn(d') CaseLit(v, zip(alts.map(fst), es), d'))
      Nothing -> Nothing
    IfYielding(v, (k3, e3), (k2, e2)) -> match go(e3)
      Just(e3') -> go(e2).map(fn(e2') IfYielding(v, (k3, e3'), (k2, e2')))
      Nothing -> Nothing
    _ -> match destruct-a-of(expr)
      Just(ds) -> all-of(ds.alts.map(snd)).map(fn(es) (ds.build)(ds.scrut, es))
      Nothing -> match destruct-v-of(expr)
        Just(ds) -> all-of(ds.alts.map(snd)).map(fn(es) (ds.build)(ds.scrut, es))
        Nothing -> Nothing

// The test of a result inside the bound expression of the test `t`, whose yielding branch
// passes on the dummy and whose continuation `c` only uses the result and its token: the
// inner test with `K[e]` as its bound expression, and `c`. The yielding branch of `t` does
// not use the result of `t`.
fun coerced(t: test): div maybe<(test, vexpr)>
  fun dummy-token(d: vexpr): list<vval>
    match d
      Ret(Tuple([_, k])) -> [k]
      CastEv(_, _, Ret(Tuple([_, k]))) -> [k]
      _ -> [UnitV]
  fun one-alt(ds: destruct<a>): maybe<vexpr>
    match ds.alts
      [(_, b)] -> Just(b)
      _ -> Nothing
  fun inside(expr: vexpr): div maybe<(test, vexpr)>
    fun under(k: (vexpr) -> vexpr, b: vexpr): div maybe<(test, vexpr)>
      inside(b).map(fn((i, c)) (i(texpr = k(i.texpr)), c))
    val direct = match test-of(expr)
      Just(i) ->
        val (j3, d) = i.yielding
        val (j2, c) = i.cont
        if d.is-yielded && dummy-token(d).all(fn(v) v == Var(j3)) && fv-e(c).list.all(fn(z) z.within(i.res) || z == j2)
          then Just((i, c)) else Nothing
      Nothing -> Nothing
    match direct
      Just -> direct
      Nothing -> match expr
        Let(y, s, a, b) -> under(fn(b') Let(y, s, a, b'), b)
        LetGlob(y, g, ts, b) -> under(fn(b') LetGlob(y, g, ts, b'), b)
        _ -> match destruct-a-of(expr)
          Just(ds) -> match one-alt(ds)
            Just(b) -> under(fn(b') (ds.build)(ds.scrut, [b']), b)
            Nothing -> Nothing
          Nothing -> match destruct-v-of(expr)
            Just(ds) -> match one-alt(ds)
              Just(b) -> match expr
                // the type of the result must not mention the unpacked type variables
                Unpack(_, tvs) -> match under(fn(b') (ds.build)(ds.scrut, [b']), b)
                  Just(res) -> if res.fst.ttype.ftv.any(fn(v) tvs.any(fn(u) u == v)) then Nothing else Just(res)
                  Nothing -> Nothing
                _ -> under(fn(b') (ds.build)(ds.scrut, [b']), b)
              Nothing -> Nothing
            Nothing -> Nothing
  if fv-e(t.yielding.snd).list.any(fn(z) z.within(t.res)) then Nothing else inside(t.texpr)

// Where `c` unboxes `r : U` to `x`, and `body` uses `x` only boxed: `body` with a variable
// `z : U` for `box x`.
fun reboxed(r: path, u: vtype, x: path, c: vexpr, body: vexpr): div maybe<(path) -> div vexpr>
  fun boxed-as(z: path): div vexpr
    reboxed-e(x, u, z, body)
  match c
    Deref(Var(r'), d, Unbox(d', y, Ret(Var(y')))) | r' == r && d' == d && y' == y ->
      if fv-e(boxed-as(r)).list.any(fn(z) z.within(x)) then Nothing else Just(boxed-as)
    _ -> Nothing

// `box x` at type `u` replaced by `z`
fun reboxed-e(x: path, u: vtype, z: path, b: vexpr): div vexpr
  descend-e(fn(p) p, fn(v) reboxed-v(x, u, z, v), fn(_, e) reboxed-e(x, u, z, e), b)

fun reboxed-v(x: path, u: vtype, z: path, v: vval): div vval
  match v
    Ptr(a, Box(Var(x'))) | x' == x -> if vtype/alpha-eq(VPtr(a), u) then Var(z) else descend-v(fn(w) reboxed-a(x, u, z, w), fn(w) reboxed-v(x, u, z, w), v)
    _ -> descend-v(fn(w) reboxed-a(x, u, z, w), fn(w) reboxed-v(x, u, z, w), v)

fun reboxed-a(x: path, u: vtype, z: path, a: aval): div aval
  match a
    Lam(ps, t, b) -> Lam(ps, t, reboxed-e(x, u, z, b))
    _ -> descend-a(fn(p) p, fn(w) reboxed-a(x, u, z, w), fn(w) reboxed-v(x, u, z, w), a)

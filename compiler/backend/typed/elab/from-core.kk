//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Elaboration of Koka's Core (after `elab/match`) into the typed IR.
module compiler/backend/typed/elab/from-core

import std/core/undiv
import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-prim
import compiler/common/name-collections
import compiler/common/syntax
import compiler/kind/newtypes
import compiler/type/type
import compiler/type/typevar
import compiler/core/core
import compiler/core/corevar
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/pretty
import compiler/lidar/elab/type-match
import compiler/lidar/elab/representation
import compiler/backend/typed/elab/type-info
import compiler/backend/typed/elab/types
import compiler/backend/typed/elab/monad
import compiler/backend/typed/elab/coerce
import compiler/backend/typed/elab/lazy
import compiler/backend/typed/elab/common

alias ksig = (type/ktype, bool, list<mode>, lidar/syntax/fip)

fun cmp-k(k1: kont, k2: kont): kont
  fn(e) k1(k2(e))

fun zip-index(xs: list<a>): list<(int,a)>
  list(0, xs.length - 1).zip(xs)

// programs

pub fun elab-program(nt: newtypes, ffi: foreign, imports: list<core>, core: core): <div,exn> (program, list<string>, list<string>)
  val all = Cons(core, imports)
  val cdefs = core.defs.flatten.filter(fn(d) !is-left-out(d)).map(close-def)
  val externs = externs-of(all)
  val exts = set/from-list(externs.keys)
  val isigs = map/from-list(import-sigs(all).list.filter-map(fn((n, (tp, is-fun, modes, fip))) match run-q({ type-sig(nt, exts.member(n), n, tp, is-fun) }) { Right(s) -> Just((n, with-modes-and-fip(modes, fip, s))); Left -> Nothing }))
  val (tdefs, tdef-errs) = type-defs(nt)
  val env0 = Eenv(nt, tdefs, set/empty(), set/empty(), isigs, map/empty(), map/empty(), VUnit, map/empty(), exts, False)
  // Koka's annotation, with the small functions `inline`: as the C backend, which defines
  // them in the header (`backend/c/from-core/gen-top-group`)
  val small = set/from-list(core.defs.filter-map(fn(dg) match dg { DefNonRec(d) -> (if d.is-inlineable(5) then Just(d.def-name) else Nothing); _ -> Nothing }))
  fun inline-of(d: core/core/def): div lidar/syntax/def-inline
    match d.kinline
      common/syntax/InlineAuto | small.member(d.def-name) -> lidar/syntax/InlineAlways
      inl -> elab-inline(inl)
  fun run((gsigs, ds, errs, gnotes): (name-map<sig>, list<lidar/syntax/def>, list<string>, list<string>), d: core/core/def)
    fun label(msg: string): div string
      d.def-name.show ++ ": " ++ msg
    val inl = inline-of(d)
    match run-m({ elab-def(inl, d) }, env0(trusted = trusted-nulls.any(fn(t) t == d.def-name)), Est(0, gsigs, [], Nothing))
      Right(((d', s), st)) -> (st.sigs.set(d.def-name, s), ds ++ [d'], errs, gnotes ++ st.notes.map(label))
      Left(err) -> (gsigs, ds, errs ++ [label(err)], gnotes)
  val (gsigs, ds, errs, gnotes) = cdefs.foldl((map/empty(), [], tdef-errs, []), run)
  (Program(core.coreName, tdefs, gsigs, externs, ffi, ds), errs, gnotes)

fun elab-inline(inl: common/syntax/def-inline): lidar/syntax/def-inline
  match inl
    common/syntax/InlineNever -> lidar/syntax/InlineNever
    common/syntax/InlineAlways -> lidar/syntax/InlineAlways
    common/syntax/InlineAuto -> lidar/syntax/InlineAuto

// The definitions that use a dummy as a value: `protect-prompt` puts its result `res`, which
// is a dummy after `yield-capture` cleared the flag of a final yield, into `Finalize(res)` to
// run the finalizers.
val trusted-nulls: list<name> = [hnd-name("protect-prompt")]

fun hnd-name(s: string): name
  nameCoreHnd.qualify(s.new-name)

// the externals of a module and its imports
fun externs-of(cores: list<core>): div name-map<extern-def>
  fun koka-fun-type(tp: type/ktype): div (list<(name,type/ktype)>, type/ktype)
    match tp
      TForAll(_, t) -> koka-fun-type(t)
      TSyn(_, _, t) -> koka-fun-type(t)
      TFun(ps, _, r) -> (ps, r)
      _ -> ([], tp)
  fun entry(x: external): div maybe<(name,extern-def)>
    match x
      External(n, tp, _, fmt) ->
        val (ps, r) = koka-fun-type(tp)
        Just((n, ExternDef(fmt, ps.map(fn((pn, t)) (pn, k-type(t))), k-type(r))))
      _ -> Nothing
  map/from-list(cores.flatmap(fn(c) c.externals.filter-map(entry)))

// Koka leaves the type variables that nothing constrains free: they become `any`
fun close-def(d: core/core/def): <div,exn> core/core/def
  new/sub(d.free-type-vars.list.filter(tvar-star).map(fn(tv) (tv, typeAny))) |-> d

// Koka's accessors of the fields of its abstract `cctx` would expose the hole. A context is
// abstract in the IR, so they are left out. So is the definition of `@open`, declared at
// `a -> e2 b`: it is only applied, and its applications are elaborated as their argument
// (`identity-cast`).
fun is-left-out(d: core/core/def): bool
  Cons(nameEffectOpen, ["res", "holeptr"].map(fn(f) new-locally-qualified("std/core/types", "cctx", f))).any(fn(n) n == d.def-name)

fun lidar-def-body(d: lidar/syntax/def): vexpr
  match d
    DefFun(body = b) -> b
    DefVal(body = b) -> b

fun with-def-body(d: lidar/syntax/def, b: vexpr): lidar/syntax/def
  match d
    DefFun(n, tvs, args, q, r, _, inl, ps) -> DefFun(n, tvs, args, q, r, b, inl, ps)
    DefVal(n, tvs, ini, t, _) -> DefVal(n, tvs, ini, t, b)

// `inl`: whether a function is inlined
fun elab-def(inl: lidar/syntax/def-inline, d: core/core/def): elab (lidar/syntax/def, sig)
  val (d', s) = match (split-lam(d.defExpr), d.sort.is-defFun)
    (Just((_, pars, body)), True) -> elab-fun-def(inl, d, pars, body)
    (Nothing, True) -> q-fail("function definition is not a lambda")
    _ -> elab-val-def(d)
  val body = whnf-tests(lidar-def-body(d'))
  (with-def-body(d', body), s)

fun elab-fun-def(inl: lidar/syntax/def-inline, d: core/core/def, pars: list<t-name>, body: expr): elab (lidar/syntax/def, sig)
  val (tvs, args, res) = fun-sig(d.def-name, d.defExpr.type-of)
  val (k, token) = token-binder(args)
  val body' = with-tvars(tvs) { with-typed-locals(zip(pars, args).map(fn((p, (_, t))) (p.get-name, t))) { token-in(token) { elab-expr-at(res, body) } } }
  val params = with-param-modes(def-modes(d), args)
  val args' = zip(pars, params).map(fn((p, (m, t))) (root-of(p.get-name), m, t)) ++ k
  (DefFun(d.def-name, tvs, args', Owned, res, body', inl, all-passes), SigFun(tvs, params, Owned, res, def-fip(d.sort)))

// the token parameter of a function with the parameters `ps`, if it has one, and the token in
// its body
fun token-binder(ps: list<(mode,vtype)>): elab (list<(path,mode,vtype)>, maybe<path>)
  if token-param(ps).snd then
    val k = fresh("k")
    ([(k, Owned, VToken)], Just(k))
  else ([], Nothing)

fun elab-val-def(d: core/core/def): elab (lidar/syntax/def, sig)
  val (tvs, t) = elab-scheme(env().nt, d.defExpr.type-of)
  val body = with-tvars(tvs) { token-in(Nothing) { elab-expr-at(t, strip-type-lam(d.defExpr)) } }
  (DefVal(d.def-name, tvs, AtLoad, t, body), SigVal(tvs, t))

fun import-sigs(cores: list<core>): <div,exn> name-map<ksig>
  map/from-list(cores.flatmap(fn(c) c.defs.flatten.map(fn(d) (d.def-name, (d.ktype, d.sort.is-defFun, def-modes(d), def-fip(d.sort)))))
                ++ cores.flatmap(fn(c) c.externals.filter-map(extern-ksig)))

fun extern-ksig(x: external): maybe<(name,ksig)>
  match x
    External(n, tp, params, _, _, fipt) -> Just((n, (tp, True, params.map(fn(p) param-mode(p, False)), elab-fip(fipt))))
    _ -> Nothing

fun def-fip(sort: def-sort): lidar/syntax/fip
  match sort
    DefFun(_, fipt) -> elab-fip(fipt)
    _ -> lidar/syntax/NoFip(False)

fun elab-fip(fipt: fip-t): lidar/syntax/fip
  fun alloc(n: common/syntax/fip-alloc): lidar/syntax/fip-alloc
    match n
      common/syntax/AllocAtMost(i) -> lidar/syntax/AllocAtMost(i)
      common/syntax/AllocFinitely -> lidar/syntax/AllocFinitely
      common/syntax/AllocUnlimited -> lidar/syntax/AllocUnlimited
  match fipt
    common/syntax/Fip(n) -> lidar/syntax/Fip(alloc(n))
    common/syntax/Fbip(n, t) -> lidar/syntax/Fbip(alloc(n), t)
    common/syntax/NoFip(t) -> lidar/syntax/NoFip(t)

// The parameter modes of a function: borrowed as Koka infers, and unique for a context that
// the body plugs or extends in place.
fun def-modes(d: core/core/def): div list<mode>
  match d.sort
    DefFun(pinfos) -> match split-lam(d.defExpr)
      Just((_, pars, body)) ->
        val linear = linear-contexts(body)
        zip(pars, pinfos ++ list(1, pars.length).map(fn(_) Own)).map(fn((x, p)) param-mode(p, linear.member(x.get-name)))
      Nothing -> pinfos.map(fn(p) param-mode(p, False))
    _ -> []

fun param-mode(p: param-info, linear: bool): mode
  match p
    Borrow -> Borrowed
    _ -> if linear then Unique else Owned

// Preserve the same calling convention and annotation for definitions and imported call sites.
fun with-modes-and-fip(modes: list<mode>, fip: lidar/syntax/fip, s: sig): sig
  match s
    SigFun(tvs, ps, q, r) -> SigFun(tvs, with-param-modes(modes, ps), q, r, fip)
    _ -> s

fun with-param-modes(modes: list<mode>, ps: list<(mode,vtype)>): list<(mode,vtype)>
  zip-index(ps).map(fn((i, (_, t))) (modes[i].default(Owned), t))

fun type-sig(nt: newtypes, is-ext: bool, n: name, tp: type/ktype, is-fun: bool): tr sig
  if is-fun then
    val (tvs, args, res) = fun-sig-of(nt, is-ext, n, tp)
    SigFun(tvs, args, Owned, res, lidar/syntax/NoFip(False))
  else
    val (tvs, t) = elab-scheme(nt, tp)
    SigVal(tvs, t)

// The IR type of the function `n` (an external if `is-ext`) of the Koka type `tp`:
//
// * The tests of the yield flag, `yielding()` and `yielding-non-final()`, take the token like
//   an effectful external (Koka types them total), so that they are ordered after the calls
//   whose yields they test.
// * Only the yield primitives among the externals return the dummy of a yield: the result of
//   any other external is not `V?`, so its uses need no test for null.
// * The prompt functions of `std/core/hnd` take the result of an action, which may be the
//   dummy of a yield that they test for, at `V?` (`null-params`).
fun fun-type-of(nt: newtypes, is-ext: bool, n: name, tp: type/ktype): tr atype
  fun no-null(r: vtype): div vtype
    match un-token(r)
      Just(r0) -> with-token(un-null(r0))
      Nothing -> un-null(r)
  fun adjust(a: atype): div atype
    match a
      AForall(tvs, b) -> AForall(tvs, adjust(b))
      AFun(ps, r) ->
        val (ps', r') = if is-flag-test(n) && !token-param(ps).snd then (ps ++ [(Owned, VToken)], with-token(r)) else (ps, r)
        val np = null-params(n)
        AFun(zip-index(ps').map(fn((i, (m, t))) (m, if np.any(fn(j) j == i) then or-null(t) else t)),
             if is-ext && !yield-prims.any(fn(y) y == n) then no-null(r') else r')
      _ -> a
  adjust(elab-fun-type(nt, tp))

fun is-flag-test(n: name): bool
  n == nameYielding || n == name-yielding-non-final

// the externals that return the dummy of a yield: they always yield
val yield-prims: list<name> = ["yield-extend", "yield-cont", "keep-yielding-final", "yield-to-prim", "yield-to-final", "unsafe-reyield-prim"].map(hnd-name)

// the positions of the parameters of a prompt function that take the result of an action
fun null-params(n: name): list<int>
  val table = [("prompt", [5]),               // result
               ("prompt-local-var", [1]),     // res
               ("finally-prompt", [1]),       // res
               ("initially-prompt", [1]),     // res
               ("protect-prompt", [1]),       // res
               ("yield-bind", [0]),           // x
               ("yield-bind2", [0])]          // x
  match table.find(fn((s, _)) hnd-name(s) == n)
    Just((_, is)) -> is
    Nothing -> []

fun fun-sig-of(nt: newtypes, is-ext: bool, n: name, tp: type/ktype): tr (list<tvar>, list<(mode,vtype)>, vtype)
  match fun-type-of(nt, is-ext, n, tp)
    AForall(tvs, AFun(args, res)) -> (tvs, args, res)
    AFun(args, res) -> ([], args, res)
    _ -> q-fail("expecting a function signature")

fun split-lam(expr: expr): maybe<(list<type-var>, list<t-name>, expr)>
  match expr
    TypeLam(tvs, Lam(pars, _, body)) -> Just((tvs, pars, body))
    Lam(pars, _, body) -> Just(([], pars, body))
    _ -> Nothing

fun strip-type-lam(e: expr): expr
  match e
    TypeLam(_, e') -> e'
    _ -> e

fun fun-sig(n: name, tp: type/ktype): elab (list<tvar>, list<(mode,vtype)>, vtype)
  fun-sig-of(env().nt, False, n, tp)

// expressions

// An expression at the type `t`, which its expressions in tail position take (`result`): the
// result of each is coerced there, so that a result that may be the dummy of a yield (`W?`)
// is tested where it is coerced.
fun elab-expr-at(t: vtype, e: expr): elab vexpr
  with-result(t) { elab-tail(e) }

// an expression in tail position, at the type `result` (including the bodies of join points)
fun elab-tail(expr: expr): elab vexpr
  match expr
    Let(Nil, body) -> elab-tail(body)
    Let(Cons(DefNonRec(d), _), _) | is-join-name(d.def-name) ->
      if tests-yield(expr) then region({ elab-join(expr) }) else elab-join(expr)
    _ -> elab-join(expr)

// In code without a token, a test for a yield is a `[total]` region (`region`), and so is a
// scope of join points that contains one, as a region cannot jump to a join point outside.
fun elab-join(expr: expr): elab vexpr
  match expr
    Let(Cons(DefNonRec(Def(j, _, lam)), dgs), body) | is-join-name(j) && split-lam(lam).is-just -> match split-lam(lam)
      Just((tvs, pars, e1)) ->
        val linear = linear-contexts(e1)
        val tvs' = tvs.filter(tvar-star).map(fn(tv) tv.tid)
        val (k, token) = join-token()
        val (ps, e1') = with-tvars(tvs') {
          val ps = pars.map(fn(p) (root-of(p.get-name), param-mode(Own, linear.member(p.get-name)), vt(p.tNameType)))
          (ps ++ k, with-typed-locals(zip(pars, ps).map(fn((p, (_, _, t))) (p.get-name, t))) { token-in(token) { elab-tail(e1) } })
        }
        Join(j, tvs', ps, e1', elab-tail(Let(dgs, body)))
      Nothing -> impossible("compiler/backend/typed/elab/from-core/elab-join")
    _ -> elab-join-rest(expr)

fun elab-join-rest(expr: expr): elab vexpr
  val jump = match expr
    App(f, args) -> match (split-type-app(f), split-fun-type(f.type-of))
      ((Just((TName(j, tp), _)), tys), Just((pars, _, _))) | is-join-name(j) -> Just((j, tp, tys, pars, args))
      _ -> Nothing
    _ -> Nothing
  match jump
    Just((j, tp, tys, pars, args)) ->
      val tys' = inst-args(tp, tys)
      val kvs = zip(pars, args).map(fn(((_, ptp), arg)) elab-val-at(vt(ptp), arg))
      val (_, token) = join-token()
      val (kt, tv) = take-token-if(token.is-just)
      compose(kvs.map(fst))(kt(Jump(j, tys', kvs.map(snd) ++ tv)))
    Nothing -> match expr
      // `memoize-target(x, size, scan-size)` only informs Koka's C backend
      Let(Cons(DefNonRec(Def(defExpr = App(f, _))), dgs), body) | is-prim(nameLazyMemoizeTarget, f) -> elab-tail(Let(dgs, body))
      Let(Cons(DefNonRec(d), dgs), body) -> elab-let(d, Let(dgs, body))
      Let(Cons(DefRec(defs), _), _) -> q-fail("local recursive definition: " ++ defs.map(fn(d) d.def-name.show).join(","))
      TypeLam(tvs, e) | !tvs.any(tvar-star) -> elab-tail(e)
      TypeLam(tvs, e) -> if !is-value-expr(expr) then at-result(expr.type-of, elab-gen(tvs.filter(tvar-star).map(fn(tv) tv.tid), e, expr.type-of)) else elab-tail-yield(expr)
      _ -> elab-tail-yield(expr)

fun elab-tail-yield(expr: expr): elab vexpr
  match yield-test(expr)
    Just((e2, e3)) -> region {
      val (kt, k) = take-token()
      kt(test-yield(k, { elab-tail(e3) }, { elab-tail(e2) }))
    }
    Nothing -> elab-tail-rest(expr)

fun elab-tail-rest(expr: expr): elab vexpr
  match expr
    Case([scrut], brs) -> elab-case(scrut, brs)
    Var(TName(x, _)) | x == name-unreachable -> Unreachable(Nothing, result())
    _ -> match impossible-message(expr)
      Just(msg) -> Unreachable(Just(msg), result())
      Nothing -> match expr
        Case -> q-fail("case with multiple scrutinees after matching")
        _ ->
          // an identity external changes only effects: the tails of its argument are coerced to `result`
          val cast = identity-cast(expr)
          if cast.map(fn(g) !is-value-expr(g)).default(False) then elab-tail(cast.default(expr))
          else match expr
            App(f, args) | !is-con-app(f) && cast.is-nothing && raw-literal(expr).is-nothing -> elab-app(f, args, expr.type-of)
            _ ->
              val (k, v, t) = elab-val-t(expr)
              k(ret-at(t, v))

// In a token-threaded expression, every join point takes the token, as the last parameter
// (and its jumps pass it). The binder and the token in the body of a join point.
fun join-token(): elab (list<(path,mode,vtype)>, maybe<path>)
  if un-token(result()).is-just then token-binder([(Owned, VToken)]) else ([], Nothing)

// a value of type `t` at the type `result`, with the current token if that is token-threaded
fun ret-at(t: vtype, v: vval): elab vexpr
  val r = result()
  match un-token(r)
    Just(r0) ->
      val (k, w) = coerce(t, r0, v)
      val (kt, tok) = take-token()
      k(kt(Ret(Tuple([w, tok]))))
    Nothing ->
      val (k, w) = coerce(t, r, v)
      k(Ret(w))

// an expression of the Koka type `tp` at the type `result`
fun at-result(tp: type/ktype, e: vexpr): elab vexpr
  coerce-expr(vt(tp), result(), e)

// Koka's test for a yield, `match yielding() { True -> e₃; False -> e₂ }`: `e₂` and `e₃`. It is
// an `[if-yielding]` on the current token (`test-yield`).
fun yield-test(expr: expr): div maybe<(expr, expr)>
  fun branch-of(c: name, brs: list<core/core/branch>): div maybe<expr>
    val by-name = brs.filter-map fn(b)
      match b
        Branch([PatCon(pc)], [Guard(_, e)]) | pc.get-name == c -> Just(e)
        _ -> Nothing
    val wild = brs.filter-map fn(b)
      match b
        Branch([PatWild], [Guard(_, e)]) -> Just(e)
        _ -> Nothing
    (by-name ++ wild).head
  match expr
    Let(Nil, e) -> yield-test(e)
    Case([App(f, [])], brs) | is-prim(nameYielding, f) -> match (branch-of(nameFalse, brs), branch-of(nameTrue, brs))
      (Just(e2), Just(e3)) -> Just((e2, e3))
      _ -> Nothing
    _ -> Nothing

// The parts of a context under construction are not bound: their uses become parts of the
// `ctx` value (see `elab-ctx`). Koka's test for a yield after `val x = e₁` (whose yielding
// branch does not use `x`) is an `[if-yielding]` that extracts `x` (`let-yield`), if `e₁` may be
// the dummy; otherwise it tests a yield of an earlier call (as in `val y = f(); evv-set(w);
// if yielding() …`), and is elaborated where it occurs (`yield-test`).
fun elab-let(d: core/core/def, body: expr): elab vexpr
  val en = env()
  val x = d.def-name
  // Match binds a pattern variable where the source first needs it (`match/guard-chain`):
  // the field is read there, once. Its binder stays a child of the box (`[fst]`, `[snd]`); a `let`
  // would bind an owned root and acquire a reference.
  val field-alias = match d.defExpr
    Var(TName(y, _)) -> en.fields.contains(y)
    _ -> False
  if is-field-addr(en, d.defExpr) then with-hole(x, Nothing) { elab-tail(body) }
  elif has-hole(en, d.defExpr) then
    val (k, v) = elab-val(d.defExpr)
    k(with-hole(x, Just(v)) { elab-tail(body) })
  elif field-alias then
    val t = vt(d.ktype)
    val (k, v) = elab-val-at(t, d.defExpr)
    k(with-fields([(x, (id, v))]) { elab-tail(body) })
  else
    val t = vt(d.ktype)
    val dummy = may-be-dummy(d.defExpr)
    val ytest = match (if dummy then yield-test(body) else Nothing)
      Just((e2, e3)) -> if free-vars(e3).tnames-list.any(fn(tn) tn.get-name == x) then Nothing else Just((e2, e3))
      Nothing -> Nothing
    match ytest
      Just((e2, e3)) -> region({ let-yield(d, t, e2, e3) })
      _ ->
        val (k, t') = bind-expr(root-of(x), t, d.defExpr)
        k(with-typed-locals([(x, t')]) { elab-tail(body) })

// `val x = e₁` followed by a test for a yield: the result `r : t? ⊗ KCtx` of `e₁` is tested on
// its token `r.1` (`[if-yielding]`), and the non-yielding branch extracts `x` from `r.0`
// (`[is-null]`). Each branch continues with its new token.
fun let-yield(d: core/core/def, t: vtype, e2: expr, e3: expr): elab vexpr
  val u = with-token(or-null(t))
  val x = d.def-name
  val e1' = elab-expr-at(u, d.defExpr)
  val r = fresh("r")
  val r0 = fresh("r")
  val k = fresh("k")
  val w = result()
  val test = test-yield(Var(k), { elab-tail(e3) }, { IsNull(Var(r0), Unreachable(Nothing, w), (root-of(x), with-typed-locals([(x, t)]) { elab-tail(e2) })) })
  Let(r, u, e1', Proj(Var(r), 0, r0, Proj(Var(r), 1, k, test)))

// `[if-yielding]` on the token `k`, with the yielding branch `m3` and the other branch `m2`,
// each of which continues with its new token
fun test-yield(k: vval, m3: () -> elab vexpr, m2: () -> elab vexpr): elab vexpr
  fun br(m: () -> elab vexpr): elab (path, vexpr)
    val k' = fresh("k")
    val e = token-in(Just(k'), m)
    (k', e)
  val b3 = br(m3)
  val b2 = br(m2)
  IfYielding(k, b3, b2)

// `let x : t = e in □`, and the type of x. In a token-threaded expression, an `e` that calls
// something that takes a token (`uses-token`) is elaborated at `t ⊗ KCtx`, whose token is the
// next one; any other `e` does not see the token. In code without a token, such an `e` is one
// `[total]` region (`region`). An `e` that may be the dummy of a yield,
// which Koka does not test (`may-be-dummy`), is elaborated at `t?`: its uses test it for null,
// unless they pass it on (to a prompt function of `std/core/hnd`).
fun bind-expr(x: path, t0: vtype, expr: expr): elab (kont, vtype)
  val token = current-token()
  val dummy = may-be-dummy(expr)
  val t = if dummy then or-null(t0) else t0
  val en = env()
  val uses = uses-token(en, expr)
  if token.is-just && uses then
    val tt = with-token(t)
    val e = elab-expr-at(tt, expr)
    val p = fresh("p")
    val k = fresh("k")
    set-token(Just(k))
    (fn(body) Let(p, tt, e, Proj(Var(p), 0, x, Proj(Var(p), 1, k, body))), t)
  else
    val e = token-in(Nothing) { with-result(t) { if uses then region({ elab-tail(expr) }) else elab-tail(expr) } }
    (fn(body) Let(x, t, e, body), t)

// Whether an expression may be the dummy of a yield, as one of its tails calls a function
// whose result may be (`V?`), overapproximated as the type of the function is generic. A local
// function bound at `F?` (as its definition may be the dummy) is called at `F` when it is not.
// An identity cast of a value is a value (`elab-val`).
fun may-be-dummy(expr: expr): elab bool
  fun result-a(a: atype): div bool
    match a
      AForall(_, b) -> result-a(b)
      AFun(_, r) -> yields(r)
      _ -> False
  fun result-yields(t: vtype): div bool
    match un-null(t)
      VPtr(a) -> result-a(a)
      _ -> False
  match expr
    App(f, args) -> match identity-cast(expr)
      Just(g) -> if is-value-expr(g) then False else may-be-dummy(g.pretend-decreasing)
      Nothing -> match identity-cast(f)
        Just(g) -> may-be-dummy(App(g, args).pretend-decreasing)
        Nothing ->
          if is-con-app(f) then False
          else match split-type-app(f)
            (Just((TName(j, _), _)), _) | is-join-name(j) -> False
            _ ->
              if [nameCCtxEmpty, nameCCtxCreate, nameCCtxExtend, nameCCtxApply, nameCCtxCompose].any(fn(n) is-prim(n, f)) then False
              else
                val e = env()
                match split-type-app(f)
                  (Just((TName(g, _), _)), _) | e.locals.member(g) && e.binders.contains(g) -> result-yields(e.binders.lookup(g).default(VUnit))
                  (Just((TName(g, _), _)), _) | !e.locals.member(g) && e.sigs.contains(g) -> match e.sigs.lookup(g)
                    Just(SigFun(res = r)) -> yields(r)
                    Just(SigVal(_, t)) -> result-yields(t)
                    _ -> False
                  _ -> result-yields(vt(f.type-of))   // also a local bound in the expression
    Let(dgs, body) ->
      val joins = dgs.flatten.filter-map fn(d)
        if is-join-name(d.def-name) then split-lam(d.defExpr).map(fn((_, _, e)) e) else Nothing
      Cons(body, joins).map(fn(e) may-be-dummy(e.pretend-decreasing)).any(id)
    Case(_, brs) -> brs.flatmap(fn(br) br.guards.map(fn(g) g.body)).map(fn(e) may-be-dummy(e.pretend-decreasing)).any(id)
    TypeLam(_, e) -> may-be-dummy(e)
    _ -> False

// Whether an expression (outside of its lambdas, but including the bodies of its join points,
// which `match-core` types as total) calls a function that takes a token, overapproximated: a
// function is also taken at its generic type (an effect-polymorphic function at a total
// instance takes a token), and one under an identity cast (`.open`, `unsafe-total`) at both
// of its types, as elaboration calls it at its own (`elab-app`), as is a function returned by
// a call of a global (`own-result`). The tests of the yield flag
// take a token too (`fun-type-of`), as does a function whose elaborated type takes one although
// its Koka type is total here: a global value (a handler at `∀e. … -> e r`, used at a total
// effect) or a local bound at such a type (or at `F?`). An identity cast of a value calls nothing.
fun uses-token(en: eenv, expr: expr): <div,exn> bool
  fun calls(tp: type/ktype): <div,exn> bool
    match expand-syn(tp)
      TForAll(_, t) -> calls(t)
      TFun(_, eff, _) -> needs-token(eff)
      _ -> False
  fun generic(f: expr): div list<type/ktype>
    match split-type-app(f)
      (Just((TName(_, gtp), _)), _) -> [gtp]
      _ -> []
  fun result-of(tp: type/ktype): div maybe<type/ktype>
    match expand-syn(tp)
      TForAll(_, t) -> result-of(t)
      TFun(_, _, r) -> Just(r)
      _ -> Nothing
  // a function returned by a call of a global is called at its generic type (`own-result`)
  fun generic-result(f: expr): div list<type/ktype>
    match f
      App(g, _) -> generic(g).filter-map(result-of)
      _ -> []
  fun takes-a(a: atype): div bool
    match a
      AForall(_, b) -> takes-a(b)
      AFun(ps, _) -> token-param(ps).snd
      _ -> False
  fun takes(t: vtype): div bool
    match un-null(t)
      VPtr(a) -> takes-a(a)
      _ -> False
  fun elaborated(f: expr): div bool
    match split-type-app(f)
      (Just((TName(g, _), _)), _) ->
        if en.locals.member(g) then en.binders.lookup(g).map(takes).default(False)
        else match en.sigs.lookup(g)
          Just(SigFun(params = ps)) -> token-param(ps).snd
          Just(SigVal(_, t)) -> takes(t)
          _ -> False
      _ -> False
  fun bound(d: core/core/def): <div,exn> bool
    match split-lam(d.defExpr)
      Just((_, _, body)) | is-join-name(d.def-name) -> uses-token(en, body)
      _ -> uses-token(en, d.defExpr)
  match expr
    App(f, args) ->
      val icast = identity-cast(expr)
      if icast.map(is-value-expr).default(False) then False
      else
        val fcast = identity-cast(f)
        val tys = Cons(f.type-of, generic(f)) ++ fcast.map(fn(g) Cons(g.type-of, generic(g))).default([]) ++ generic-result(f)
        tys.any(calls) || is-prim(nameYielding, f) || is-prim(name-yielding-non-final, f)
          || Cons(f, fcast.map(fn(g) [g]).default([])).any(elaborated) || Cons(f, args).any(fn(e) uses-token(en, e))
    TypeApp(e, _) -> uses-token(en, e)
    TypeLam(_, e) -> uses-token(en, e)
    Let(dgs, e) -> uses-token(en, e) || dgs.flatten.any(bound)
    Case(scs, brs) -> scs.any(fn(e) uses-token(en, e)) || brs.any(fn(br) br.guards.any(fn(g) uses-token(en, g.test) || uses-token(en, g.body)))
    _ -> False

// A type abstraction over an expression that is not a value. Its result may be the dummy of a
// yield (`tlam-yield1`), which has no type `(∀ā. A)*?`: it is passed on by a cast (`trusted`).
fun elab-gen(tvs: list<tvar>, e: expr, tp: type/ktype): elab vexpr
  match vt(tp)
    VPtr(AForall(tvs', a)) ->
      val a' = atype/inst(tvs, tvs'.map(AVar), a)
      val body = with-tvars(tvs') { token-in(Nothing) { local(fn(en: eenv) en(trusted = True)) { elab-expr-at(VPtr(a'), e) } } }
      Gen(tvs', body)
    target -> q-fail("type abstraction at the monomorphic type " ++ target.ppr)

fun is-con-app(e: expr): bool
  match e
    Con -> True
    TypeApp(e', _) -> is-con-app(e')
    _ -> False

// applications

// An application at the type `result`. A function under an identity external (such as
// `.open`) is called as it is: its result is coerced to `result`, and tested for a yield
// where `result` may yield, as Koka's monadic translation decided from the identity
// external's type.
fun elab-app(f: expr, args: list<expr>, res-tp: type/ktype): elab vexpr
  match identity-cast(f)
    Just(g) -> elab-app(g.pretend-decreasing, args, res-tp)
    Nothing ->
      if is-prim(nameCCtxEmpty, f) then
        val t = vt(res-tp)
        val b = hole-type(t)
        ret-at(t, Context(b, Hole))
      elif is-prim(nameCCtxCreate, f) && args.length == 2 then match args
        [res, addr] -> at-result(res-tp, elab-ctx(Nothing, res, addr, res-tp))
        _ -> impossible("elab-app")
      elif is-prim(nameCCtxExtend, f) && args.length == 3 then match args
        [acc, res, addr] -> at-result(res-tp, elab-ctx(Just((is-linear-context-prim(f), acc)), res, addr, res-tp))
        _ -> impossible("elab-app")
      elif is-prim(nameCCtxApply, f) && args.length == 2 then match args
        [acc, _] ->
          val t = vt(acc.type-of)
          val (a, b) = match t
            VCtx(_, a, b) -> (a, b)
            _ -> q-fail("plugging a non-context: " ++ t.ppr)
          val shared = !is-linear-context-prim(f)
          fun plug(vs: list<vval>): elab vexpr
            match vs
              [c, v] ->
                val (k, c1) = ctx-copy(shared, t, c)
                k(Plug(c1, v))
              _ -> impossible("elab-app")
          call-with(coerce-expr, plug, [t, VPtr(b)], VPtr(a), args)
        _ -> impossible("elab-app")
      elif is-prim(nameCCtxCompose, f) then
        val t = vt(res-tp)
        val ts = args.map(fn(a) vt(a.type-of))
        val (tc, td) = match ts
          [tc, td] -> (tc, td)
          _ -> q-fail("compose of " ++ ts.length.show ++ " arguments")
        fun append(vs: list<vval>): elab vexpr
          match vs
            [c, d] ->
              val (kc, c1) = ctx-copy(True, tc, c)
              val (kd, d1) = ctx-copy(True, td, d)
              kc(kd(Append(c1, d1)))
            _ -> impossible("elab-app")
        call-with(coerce-expr, append, ts, t, args)
      elif is-prim(nameCCtxHoleCreate, f) || is-prim(nameFieldAddrOf, f) then q-fail("a hole outside of a context")
      // `memoize(x, v)` writes an indirection to `v` over the lazy value `x` under evaluation
      // (`[memoize-ptr]`; `passes/lazy` makes `x` a cell)
      elif is-prim(nameLazyMemoize, f) && args.length == 2 then match args
        [x, v] ->
          val (info, _) = data-args(x.type-of)
          val ind = match lazy-indirect-index(info)
            Just(i) -> i
            Nothing -> q-fail("memoizing a value that is not lazy: " ++ x.type-of.show)
          val t = vt(x.type-of)
          val (kx, x') = elab-val-at(t, x)
          val (kv, v') = elab-val-at(t, v)
          at-result(res-tp, kx(kv(Memoize(x', Delay, ind, v'))))
        _ -> impossible("elab-app")
      // extends with the hole of a context that may be shared, without copying its path
      elif is-prim(nameCCtxComposeExtend, f) then q-fail("unsupported context primitive: @cctx-compose-extend")
      else elab-app-call(f, args, res-tp)

fun elab-app-call(f: expr, args: list<expr>, res-tp: type/ktype): elab vexpr
  match global-of(f)
    Just((g, s as SigFun, gtp, tys)) ->
      val (tys-d, params, res) = inst-fun(g, s, gtp, tys)
      call-with(coerce-call(g), fn(vs) call-global(g, tys-d, params, vs), params.map(snd), res, args)
    _ ->
      val t = vt(f.type-of)
      val own = own-result(f, t)
      val (k1, fv, u) = match own
        Just(r) ->
          val x = fresh("a")
          val (k, r') = bind-expr(x, r, f)
          (k, Var(x), r')
        Nothing -> elab-val-t(f)
      val wrap = match u
        VPtr(AFun(params, res)) | True -> if wrapped(u, t) then Just((params, res)) else Nothing
        _ -> Nothing
      match wrap
        // a function value that would be wrapped (`wrapped`) is called at its own
        // type, and its result is tested for null by `call-with`: no wrapper is allocated
        Just((params, res)) -> k1(call-with(coerce-expr, fn(vs) apply-fun(AFun(params, res), fv, vs), params.map(snd), res, args))
        Nothing ->
          val (k2, fv') = coerce(u, t, fv)
          val (params, res) = fun-type(f)
          val body = call-with(coerce-expr, fn(vs) apply-fun(AFun(params, res), fv', vs), params.map(snd), res, args)
          k1(k2(body))

// The result type of a call `expr` of a global function at its own instance, where it is a
// function that would be wrapped at its Koka type `t` (`wrapped`), as for an effect-polymorphic
// function returned at a total effect (`unsafe-no-state-div-cast` in `force`)
fun own-result(expr: expr, t: vtype): elab maybe<vtype>
  fun is-join(g: expr): div bool
    match split-type-app(g)
      (Just((TName(j, _), _)), _) -> is-join-name(j)
      _ -> False
  fun sig-arity(s: sig): div int
    match s
      SigFun(params = ps) -> token-param(ps).fst.length
      _ -> -1
  match (expr, t)
    (App(g, args), VPtr(AFun)) ->
      if !is-con-app(g) && identity-cast(expr).is-nothing && identity-cast(g).is-nothing && !is-join(g) then
        match global-of(g)
          Just((n, s as SigFun, gtp, tys)) ->
            if args.length != sig-arity(s) then Nothing
            else
              val (_, _, res) = inst-fun(n, s, gtp, tys)
              if wrapped(res, t) then Just(res) else Nothing
          _ -> Nothing
      else Nothing
    _ -> Nothing

fun global-of(f: expr): elab maybe<(name, sig, type/ktype, list<type/ktype>)>
  match split-type-app(f)
    (Just((TName(g, gtp), info)), tys) ->
      if env().locals.member(g) then Nothing
      else Just((g, global-sig(g, gtp, info), gtp, tys))
    _ -> Nothing

fun global-sig(g: name, gtp: type/ktype, info: var-info): elab sig
  val e = env()
  val s = match e.sigs.lookup(g)
    Just(s) -> s
    Nothing ->
      note("signature from use site: " ++ g.show)
      type-sig(e.nt, e.externs.member(g), g, gtp, is-fun-info(info))
  record-sig(g, s)
  s

fun is-fun-info(info: var-info): bool
  match info
    InfoArity -> True
    InfoExternal -> True
    _ -> False

fun inst-fun(g: name, s: sig, gtp: type/ktype, tys: list<type/ktype>): elab (list<atype>, list<(mode,vtype)>, vtype)
  match s
    SigFun(tvs, params, _, res) ->
      val e = env()
      val tys' = inst-args(gtp, tys)
      val use-a = fun-type-of(e.nt, e.externs.member(g), g, gtp)
      val pat = AFun(params, res)
      val (utvs, ubody) = split-forall-a(use-a)
      val used = atype/inst(utvs, tys', ubody)
      val m1 = type-match(tvs, pat, ubody).map(fn(m) m.map(fn(_, a) atype/inst(utvs, tys', a)))
      val m = match m1
        Just(sub) -> Just(sub)
        Nothing -> type-match(tvs, pat, used)
      match m
        Just(sub) -> (tvs.map(fn(tv) inst-of(sub, tv)), params.map(fn((md, p)) (md, vtype/subst(sub, p))), vtype/subst(sub, res))
        Nothing -> q-fail("use of " ++ g.show ++ " does not match its signature:\n  declared: " ++ pat.ppr ++ "\n  used    : " ++ ubody.ppr)
    _ -> q-fail("not a function: " ++ g.show)

fun split-forall-a(a: atype): div (list<tvar>, atype)
  match a
    AForall(tvs, b) -> (tvs, b)
    _ -> ([], a)

fun inst-of(s: lidar/types/sub, tv: tvar): atype
  s.lookup(tv).default(at-any)

fun inst-val(g: name, s: sig, gtp: type/ktype, tys: list<type/ktype>): elab (list<atype>, vtype)
  match s
    SigVal(tvs, t) ->
      val e = env()
      val tys' = inst-args(gtp, tys)
      val (utvs, ut) = elab-scheme(e.nt, gtp)
      match type-match(tvs, t, ut)
        Just(sub0) ->
          val sub = sub0.map(fn(_, a) atype/inst(utvs, tys', a))
          (tvs.map(fn(tv) inst-of(sub, tv)), vtype/subst(sub, t))
        Nothing -> q-fail("use of " ++ g.show ++ " does not match its signature:\n  declared: " ++ t.ppr ++ "\n  used    : " ++ ut.ppr)
    _ -> q-fail("not a value: " ++ g.show)

fun fun-type(f: expr): elab (list<(mode,vtype)>, vtype)
  match vt(f.type-of)
    VPtr(AFun(params, res)) -> (params, res)
    t -> q-fail("expecting a function value: " ++ t.ppr)

// A call of the arguments `args` at the types `params`, whose result of type `res` is
// coerced to the type `result` by `coerce-res` (usually `coerce-expr`, which tests a result that
// may be the dummy of a yield where Koka does not; see `coerce-call`).
// In code without a token, a call that takes one is a `[total]` region.
fun call-with(coerce-res: (vtype, vtype, vexpr) -> elab vexpr, call: (list<vval>) -> elab vexpr, params: list<vtype>, res: vtype, args: list<expr>): elab vexpr
  val (params0, token) = token-param(params.map(fn(p) ((), p)))
  fun go()
    val kvs = zip(params0.map(snd), args).map(fn((p, arg)) elab-val-at(p, arg))
    val (kt, tv) = take-token-if(token)
    val expect = result()
    val app = call(kvs.map(snd) ++ tv)
    compose(kvs.map(fst))(kt(coerce-res(res, expect, app)))
  if token then region(go) else go()

// The coercion of the result of a call of the global `g`. A yield primitive always yields, so
// a test of its result does not continue (`coerce-yielded`). The result of a final yield is
// always the dummy: where Koka types it at a total type (`prompt` resumes with
// `{ yield-to-final(m, …) }`), it is cast (`trusting`).
fun coerce-call(g: name): ((vtype, vtype, vexpr) -> elab vexpr)
  val c = if yield-prims.any(fn(y) y == g) then coerce-yielded else coerce-expr
  if g == hnd-name("yield-to-final") then trusting(c) else c

// a coercion that trusts Koka's typing (`trusted`)
fun trusting(c: (vtype, vtype, vexpr) -> elab vexpr): ((vtype, vtype, vexpr) -> elab vexpr)
  fn(from, to, e) local(fn(en: eenv) en(trusted = True)) { c(from, to, e) }

fun split-type-app(expr: expr): (maybe<(t-name, var-info)>, list<type/ktype>)
  match expr
    TypeApp(Var(x, info), tys) -> (Just((x, info)), tys)
    Var(x, info) -> (Just((x, info)), [])
    _ -> (Nothing, [])

fun inst-args(gtp: type/ktype, tys: list<type/ktype>): elab list<atype>
  val (tvs, body) = split-forall(gtp)
  elab-inst-args(env().nt, tvs, body, tys)

fun split-forall(tp: type/ktype): div (list<type-var>, type/ktype)
  match tp
    TForAll(tvs, t) -> (tvs, t)
    TSyn(_, _, t) -> split-forall(t)
    _ -> ([], tp)

// values

fun elab-val-at(expect: vtype, expr: expr): elab (kont, vval)
  match (expect, expr)
    (VPtr(a as AFun(qs, _)), Lam(pars, _, body)) | token-param(qs).fst.length == pars.length ->
      val (k, lam) = capture-fields(body) { elab-lam(expect, pars, body) }
      (k, Ptr(a, lam))
    _ ->
      val (k1, v, t) = elab-val-t(expr)
      val (k2, v') = coerce(t, expect, v)
      (cmp-k(k1, k2), v')

// a value of the Koka type `t` of an expression, at `t`
fun elab-val(expr: expr): elab (kont, vval)
  val (k1, v, u) = elab-val-t(expr)
  val t = vt(expr.type-of)
  val (k2, v') = coerce(u, t, v)
  (cmp-k(k1, k2), v')

// a value of an expression and its type: the Koka type `t`, or `t?` for a result that may be
// the dummy of a yield (`bind-expr`), or a local bound to one
fun elab-val-t(expr: expr): elab (kont, vval, vtype)
  val t = vt(expr.type-of)
  val e = env()
  val local-yield = match expr
    Var(TName(x, _)) -> match e.binders.lookup(x)
      Just(bt) | yields(bt) -> Just((x, bt))
      _ -> Nothing
    _ -> Nothing
  match local-yield
    Just((x, bt)) ->
      val (k, v) = coerce-inst(bt, or-null(t), Var(root-of(x)))
      (k, v, or-null(t))
    Nothing -> match elab-val-of(expr)
      Just(m) ->
        val (k, v) = m()
        (k, v, t)
      Nothing ->
        val x = fresh("a")
        val (k, t') = bind-expr(x, t, expr)
        (k, Var(x), t')

// the elaboration of an expression as a value of its Koka type, unless it is bound (`Nothing`)
fun elab-val-of(expr: expr): <div,exn> maybe<() -> elab (kont, vval)>
  match expr
    Var(TName(x, tp)) | x == name-unreachable -> Just({ unreachable(Nothing, tp) })
    _ -> match impossible-message(expr)
      Just(msg) -> Just({ unreachable(Just(msg), expr.type-of) })
      Nothing -> match expr
        App(f, []) | is-prim(nameCCtxHoleCreate, f) -> Just({ (id, Hole) })
        Var(TName(x, tp), info) -> Just({ elab-var(x, tp, info, []) })
        TypeApp(Var(TName(x, tp), info), tys) -> Just({ elab-var(x, tp, info, tys) })
        ELit(lit) -> Just({ (id, elab-lit(lit)) })
        _ -> match raw-literal(expr)
          Just(l) -> Just({ (id, Lit(l)) })
          Nothing -> elab-val-of-rest(expr)

fun elab-val-of-rest(expr: expr): <div,exn> maybe<() -> elab (kont, vval)>
  if is-con-app(expr) then Just {
    match expand-syn(expr.type-of)
      TFun(pars, eff, _) -> eta-con(expr, pars, eff)
      TForAll(tvs, _) -> generalize(tvs.filter(tvar-star).map(fn(tv) tv.tid), { elab-con(expr, []) }, expr.type-of)
      _ -> elab-con(expr, [])
  }
  else match expr
    App(f, args) | is-con-app(f) -> Just({ elab-con(f, args) })
    TypeApp(e, tys) -> Just {
      val (k1, v) = elab-val(e)
      val tys' = inst-args(e.type-of, tys)
      val expect = vt(expr.type-of)
      val (k2, v') = inst-value(v, e.type-of, tys', expect)
      (cmp-k(k1, k2), v')
    }
    TypeLam(tvs, e) | !tvs.any(tvar-star) -> Just({ elab-val(e) })
    Lam(pars, _, body) -> Just {
      val t = vt(expr.type-of)
      val (k, lam) = capture-fields(body) { elab-lam(t, pars, body) }
      val (kg, v) = gen-val(t, lam)
      (cmp-k(k, kg), v)
    }
    TypeLam(tvs, Lam(pars, _, body)) -> Just {
      val t = vt(expr.type-of)
      val (k, lam) = capture-fields(body) { with-tvars(tvs.map(fn(tv) tv.tid)) { elab-lam(strip-forall-v(t), pars, body) } }
      val (kg, v) = gen-val(t, lam)
      (cmp-k(k, kg), v)
    }
    TypeLam(tvs, e) -> if is-value-expr(e) then Just({ elab-type-lam(tvs.filter(tvar-star).map(fn(tv) tv.tid), e, expr.type-of) }) else Nothing
    // an identity external changes only effects: its argument, cast where it differs in `?`s and tokens
    _ -> match identity-cast(expr).filter-value
      Just(g) -> Just {
        val (k1, v) = elab-val(g)
        val from = vt(g.type-of)
        val to = vt(expr.type-of)
        val (k2, v') = coerce-inst(from, to, v)
        (cmp-k(k1, k2), v')
      }
      _ -> Nothing

fun filter-value(m: maybe<expr>): div maybe<expr>
  match m
    Just(g) -> if is-value-expr(g) then m else Nothing
    Nothing -> Nothing

fun elab-type-lam(tvs: list<tvar>, e: expr, tp: type/ktype): elab (kont, vval)
  generalize(tvs, { elab-val(e) }, tp)

// a pointer value at its polymorphic type `tp`
fun generalize(tvs: list<tvar>, elab-it: () -> elab (kont, vval), tp: type/ktype): elab (kont, vval)
  val (k, v) = with-tvars(tvs, elab-it)
  val target = vt(tp)
  val (k2, v') = gen-ptr(target, v)
  (cmp-k(k, k2), v')

// the rest of an expression with `unreachable` in a value is dead
fun unreachable(msg: maybe<string>, tp: type/ktype): elab (kont, vval)
  val t = vt(tp)
  val x = fresh("u")
  (fn(e) Let(x, t, Unreachable(msg, t), e), Var(x))

fun eta-con(con-expr: expr, pars: list<(name, type/ktype)>, eff: type/ktype): elab (kont, vval)
  val xs = pars.map(fn((_, tp)) TName(fresh-name("c"), tp))
  elab-val(Lam(xs, eff, App(con-expr, xs.map(fn(x) Var(x, InfoNone)))))

// A closure retains the fields it captures now, so its body uses established
// component variables instead of reading through a parent captured by accident.
fun capture-fields(body: expr, action: () -> elab a): elab (kont, a)
  val en = env()
  val fields = free-vars(body).tnames-list.filter-map(fn(tn) en.fields.lookup(tn.get-name).map(fn(getter) (tn.get-name, getter)))
  val ks = fields.map(fn((_, (k, _))) k)
  val bound = fields.map(fn((x, (_, v))) (x, (id, v)))
  val a = with-fields(bound, action)
  (compose(ks), a)

fun elab-lam(t: vtype, pars: list<t-name>, body: expr): elab aval
  match t
    VPtr(AFun(qs, res)) ->
      val pks = zip(pars, qs).map(lam-param)
      val ts = pars.map(fn(p) vt(p.tNameType))
      val (k, token) = token-binder(qs)
      val body' = with-typed-locals(zip(pars.map(fn(p) p.get-name), ts)) { token-in(token) { elab-expr-at(res, body) } }
      Lam(pks.map(fst) ++ k, res, compose(pks.map(snd))(body'))
    _ -> q-fail("expecting a function type for a lambda: " ++ t.ppr)

fun lam-param((p, (m, q)): (t-name, (mode, vtype))): elab ((path, mode, vtype), kont)
  val t = vt(p.tNameType)
  if alpha-eq(q, t) then ((root-of(p.get-name), m, q), id)
  else
    val y = fresh("a")
    val (k, v) = coerce(q, t, Var(y))
    val x = root-of(p.get-name)
    ((y, m, q), cmp-k(k, fn(e) Let(x, t, Ret(v), e)))

fun strip-forall-v(t: vtype): vtype
  match t
    VPtr(AForall(_, a)) -> VPtr(a)
    _ -> t

// the conversion of an integer literal to a raw type, in its range, is a raw literal
fun raw-literal(expr: expr): maybe<lidar/syntax/lit>
  val int32 = IntType(Signed, W32)
  val ssize = IntType(Signed, WSize)
  val conversions = [(nameInt32, int32), (nameInternalInt32, int32), (nameInt64, IntType(Signed, W64)),
                     (nameSSizeT, ssize), (nameInternalSSizeT, ssize), (nameIntPtrT, IntType(Signed, WPtr)),
                     (nameByte, IntType(Unsigned, W8))]
  match expr
    App(f, [ELit(core/core/LitInt(i))]) -> match conversions.find(fn((n, _)) is-prim(n, f))
      Just((_, t)) ->
        val (lo, hi) = int-range(t)
        if lo <= i && i <= hi then Just(lidar/syntax/LitInt(t, i)) else Nothing
      Nothing -> Nothing
    _ -> Nothing

fun core-char(s: string): char
  s.head-char.default(' ')

fun elab-lit(l: core/core/lit): vval
  match l
    core/core/LitInt(i) -> int-lit(i)
    core/core/LitFloat(d) -> Lit(lidar/syntax/LitFloat(d))
    core/core/LitChar(c) -> Lit(lidar/syntax/LitChar(core-char(c)))
    core/core/LitString(s) -> string-lit(s)

// a literal of a raw type, as a pattern of `CaseLit`
fun raw-pattern(l: core/core/lit): elab lidar/syntax/lit
  match l
    core/core/LitFloat(d) -> lidar/syntax/LitFloat(d)
    core/core/LitChar(c) -> lidar/syntax/LitChar(core-char(c))
    _ -> q-fail("a literal pattern of a type that is not raw: " ++ l.show)

fun elab-var(x: name, tp: type/ktype, info: var-info, tys: list<type/ktype>): elab (kont, vval)
  val e = env()
  match e.holes.lookup(x)
    Just(Just(v)) -> (id, v)
    Just(Nothing) -> q-fail("the address of a hole outside of a context: " ++ x.show)
    Nothing -> elab-named(e, x, tp, info, tys)

fun elab-named(e: eenv, x: name, tp: type/ktype, info: var-info, tys: list<type/ktype>): elab (kont, vval)
  val expect = vt(mk-type-app(Var(TName(x, tp), info), tys).type-of)
  if e.locals.member(x) then
    val tys' = inst-args(tp, tys)
    val (k, v) = e.fields.lookup(x).default((id, Var(root-of(x))))
    val (ki, w) = match (tys', e.binders.lookup(x))
      // a use at other effects than its binder (`() -> int` as `() -> console int`)
      ([], Just(bt)) -> coerce-inst(bt, expect, v)
      _ -> inst-value(v, tp, tys', expect)
    (cmp-k(k, ki), w)
  else
    val s = global-sig(x, tp, info)
    match s
      SigFun(tvs, ps, _, r) ->
        val (tys-d, params, res) = inst-fun(x, s, tp, tys)
        val a = AFun(params.map(fn((_, p)) (Owned, p)), res)
        val f = if ps.any(fn((m, _)) !(m == Owned)) then Ptr(a, eta-owned(x, tys-d, params, res))
                else tapp(Ptr(forall-a(tvs, AFun(ps, r)), Fun(x)), tys-d)
        coerce-inst(VPtr(a), expect, f)
      SigVal ->
        val (tys-d, t) = inst-val(x, s, tp, tys)
        val y = fresh("g")
        val (k, w) = coerce-inst(t, expect, Var(y))
        (fn(body) LetGlob(y, x, tys-d, k(body)), w)
      SigCon -> q-fail("constructor used as a variable: " ++ x.show)

// closures only have owned parameters ([fun]): wrap a function that borrows (or takes a unique argument)
fun eta-owned(x: name, tys-d: list<atype>, params: list<(mode,vtype)>, res: vtype): elab aval
  val ys = params.map(fn(_) fresh("e"))
  val body = call-global(x, tys-d, params, ys.map(Var))
  Lam(zip(ys, params).map(fn((y, (_, p))) (y, Owned, p)), res, body)

// the instance of a value of the Koka type `tp` at `tys'`, coerced to `expect`. A Koka
// `forall` whose type variables its body does not use has no IR quantifier (`elab-type`), so
// there is nothing to instantiate.
fun inst-value(v: vval, tp: type/ktype, tys': list<atype>, expect: vtype): elab (kont, vval)
  if tys'.is-nil then (id, v)
  else match ptr-type(tp)
    AForall(tvs, b) -> coerce-inst(VPtr(atype/inst(tvs, tys', b)), expect, TyApp(v, tys'))
    a -> coerce-inst(VPtr(a), expect, v)

fun ptr-type(tp: type/ktype): elab atype
  match vt(tp)
    VPtr(a) -> a
    t -> q-fail("expecting a pointer type: " ++ t.ppr)

fun mk-type-app(e: expr, tys: list<type/ktype>): expr
  if tys.is-nil then e else TypeApp(e, tys)

// constructors

fun elab-con(con-expr: expr, args: list<expr>): elab (kont, vval)
  val (info, vargs) = data-args(result-type(con-expr.type-of))
  // the context path of a constructor (`conReprCtxPath`) is recorded by `[ctx]` instead
  elab-con-args(info, vargs, con-expr, args)

fun elab-con-args(info: data-info, vargs: list<atype>, con-expr: expr, args: list<expr>): elab (kont, vval)
  match strip-type-app(con-expr)
    Con(TName(cname, scheme)) ->
      if info.is-open then elab-open-con(info, vargs, cname, scheme, args)
      else elab-con-with(info, vargs, con-info-e(info, cname), args)
    _ -> q-fail("not a constructor")

fun elab-con-with(info: data-info, vargs: list<atype>, ci: con-info, args: list<expr>): elab (kont, vval)
  val idx = con-index(info, ci.name)
  val fields = field-types(vargs, ci)
  val arg-tys = args.map(fn(a) vt(a.type-of))
  val ex-sub = exists-sub(con-exs(ci), fields, arg-tys)
  val kvs = zip(fields.map(fn(f) vtype/subst(ex-sub, f)), args).map(fn((t, arg)) elab-val-at(t, arg))
  val v = con-value(env().types, info.name, vargs, idx, ex-sub, prod-val(pad-fields(fields, kvs.map(snd))))
  (compose(kvs.map(fst)), v)

fun elab-open-con(info: data-info, vargs: list<atype>, cname: name, scheme: type/ktype, args: list<expr>): elab (kont, vval)
  record-open-sig(info, cname, scheme)
  val fields = scheme-fields(vargs, scheme)
  val kvs = zip(fields, args).map(fn((t, arg)) elab-val-at(t, arg))
  (compose(kvs.map(fst)), Ptr(ACon(info.name, vargs), OpenCon(cname, vargs, kvs.map(snd))))

fun record-open-sig(info: data-info, cname: name, scheme: type/ktype): elab ()
  val tvs = info.params.filter(tvar-star).map(fn(tv) tv.tid)
  val fields = scheme-fields(tvs.map(AVar), scheme)
  record-sig(cname, SigCon(tvs, fields, info.name))

fun scheme-fields(vargs: list<atype>, scheme: type/ktype): elab list<vtype>
  scheme-field-types(env().nt, vargs, scheme)

fun exists-sub(tvs: list<tvar>, pats: list<vtype>, ts: list<vtype>): elab lidar/types/sub
  if tvs.is-nil then map/empty()
  else zip(pats, ts).foldl(map/empty()) fn(s, (p, t))
    match p
      VPtr(AVar(v)) | tvs.any(fn(tv) tv == v) -> s.set(v, rep(t))
      _ -> match type-match(tvs, p, t)
        Just(m) -> s.union(m)
        Nothing -> q-fail("cannot instantiate existential field " ++ p.ppr ++ " with " ++ t.ppr)

fun strip-type-app(e: expr): div expr
  match e
    TypeApp(e', _) -> strip-type-app(e')
    _ -> e

fun result-type(tp: type/ktype): type/ktype
  match expand-syn(tp)
    TForAll(_, t) -> result-type(t.pretend-decreasing)
    TFun(_, _, res) -> res
    t -> t

fun data-args(tp: type/ktype): elab (data-info, list<atype>)
  val e = env()
  val (n, args) = match expand-syn(tp)
    TCon(tc) -> (tc.name, [])
    TApp(TCon(tc), args) -> (tc.name, args)
    t -> q-fail("expecting a datatype: " ++ t.show)
  val info = data-info-of(e.nt, n)
  val vargs = elab-args(e.nt, info.params, args)
  (info, vargs)

fun con-info-e(info: data-info, cname: name): elab con-info
  match info.constrs.find(fn(c) c.name == cname)
    Just(c) -> c
    Nothing -> q-fail("unknown constructor: " ++ cname.show)

fun field-types(vargs: list<atype>, ci: con-info): elab list<vtype>
  con-field-types(env().nt, vargs, ci)

// constructor contexts

// `@cctx-create(K, addr)` and `@cctx-extend(c, K, addr)` (that is, `c ++ ctx K`), where `addr`
// is the address of the hole of `K` (`@field-addr-of`): the position of the hole in `K`
// determines it. A context is plugged or appended to in place where `core/ctail` knows it to be
// unique (a linear primitive); otherwise it is first copied if it is shared.
fun elab-ctx(mb-acc: maybe<(bool, expr)>, res: expr, addr: expr, res-tp: type/ktype): elab vexpr
  val en = env()
  if !is-field-addr(en, addr) then q-fail("a context whose hole is not the field of a constructor")
  val t = vt(res-tp)
  val b = hole-type(t)
  match mb-acc
    Nothing ->
      val (k1, v) = elab-val(res)
      k1(Ret(Context(b, v)))
    Just((linear, acc)) ->
      val (k0, c) = elab-val(acc)
      val (k1, v) = elab-val(res)
      val tacc = vt(acc.type-of)
      val (kc, c') = ctx-copy(!linear, tacc, c)
      k0(k1(kc(Append(c', Context(b, v)))))

// A lifted continuation may forward an owned context to a unique parameter.
// `uniquejoins` removes the copy when the argument is already unique.
fun call-global(g: name, tys: list<atype>, params: list<(mode,vtype)>, vs: list<vval>): elab vexpr
  val kas = zip(params, vs).map(fn(((m, t), v)) ctx-copy(m == Unique, t, v))
  compose(kas.map(fst))(Call(g, tys, kas.map(snd)))

// a copy of a context of type `t` that may be shared, bound by a `let` (if `True`)
fun ctx-copy(copy: bool, t: vtype, v: vval): elab (kont, vval)
  if copy then
    val x = fresh("c")
    (fn(e) Let(x, t, CtxCopy(v), e), Var(x))
  else (id, v)

// the type of the hole of a context
fun hole-type(t: vtype): elab atype
  match t
    VCtx(_, _, b) -> b
    _ -> q-fail("expecting a context: " ++ t.ppr)

// the address of the hole of a context under construction: `@field-addr-of` or a variable
// bound to it
fun is-field-addr(en: eenv, expr: expr): bool
  match expr
    App(f, _) -> is-prim(nameFieldAddrOf, f)
    Var(x) -> match en.holes.lookup(x.get-name)
      Just(Nothing) -> True
      _ -> False
    _ -> False

// a value that contains the hole of a context under construction
fun has-hole(en: eenv, expr: expr): div bool
  match expr
    App(f, []) | is-prim(nameCCtxHoleCreate, f) -> True
    App(f, args) | is-con-app(f) -> args.any(fn(a) has-hole(en, a))
    Var(x) -> match en.holes.lookup(x.get-name)
      Just(Just) -> True
      _ -> False
    _ -> False

// matching

fun elab-case(scrut: expr, brs: list<core/core/branch>): elab vexpr
  val scrut-tp = scrut.type-of
  val expect = vt(scrut-tp)
  val (k, v) = elab-val-at(expect, scrut)
  val pats = brs.filter-map(fn(b) match b.patterns { [p] -> Just(p); _ -> Nothing })
  val body = match pats
    Cons(PatLit, _) -> elab-lit-case(expect, v, brs)
    _ -> if pats.all(is-wild) then match brs
           Cons(b, _) -> branch-body(b)
           Nil -> q-fail("a match without branches")
         else elab-con-case(scrut-tp, v, brs)
  k(body)

fun is-wild(p: pattern): bool
  match p
    PatWild -> True
    _ -> False

// the body of a branch, in tail position
fun branch-body(b: core/core/branch): elab vexpr
  match b
    Branch(_, [Guard(_, e)]) -> branch({ elab-tail(e) })
    _ -> q-fail("unexpected guards after matching")

// A match on literals of a raw type is a `CaseLit`. One on `int` or `string` literals compares
// the scrutinee with each pattern in turn, by a call of the type's `(==)`.
fun elab-lit-case(t: vtype, v: vval, brs: list<core/core/branch>): elab vexpr
  val pats = brs.filter-map(fn(b) match b { Branch([PatLit(l)]) -> Just((l, b)); _ -> Nothing })
  fun def()
    match brs.filter(fn(b) match b { Branch([PatWild]) -> True; _ -> False })
      Cons(b, _) -> branch-body(b)
      Nil -> q-fail("literal match without default")
  fun eq-chain(eq: name): elab vexpr
    val s = match env().sigs.lookup(eq)
      Just(s) -> s
      Nothing -> q-fail("no signature for " ++ eq.show)
    record-sig(eq, s)
    val tbool = vt(typeBool)
    val (bind, sv) = match v
      Var -> (id, v)
      _ ->
        val sx = fresh("s")
        (fn(e) Let(sx, t, Ret(v), e), Var(sx))
    fun test((l, b): (core/core/lit, core/core/branch), rest: () -> elab vexpr): elab vexpr
      val x = fresh("eq")
      val yes = branch-body(b)
      val no = rest()
      Let(x, tbool, Call(eq, [], [sv, elab-lit(l)]),
          CaseV(Var(x), [(0, child(x, SInjV(0, SumCon(nameFalse))), no), (1, child(x, SInjV(1, SumCon(nameTrue))), yes)]))
    fun chain(ps: list<(core/core/lit, core/core/branch)>): elab vexpr
      match ps
        Nil -> def()
        Cons(p, rest) -> test(p, { chain(rest) })
    bind(chain(pats))
  match pats
    Cons((core/core/LitInt, _), _) -> eq-chain(name-int-eq)
    Cons((core/core/LitString, _), _) -> eq-chain(name-string-eq)
    _ ->
      val alts = pats.map(fn((l, b)) (raw-pattern(l), branch-body(b)))
      CaseLit(v, alts, def())

// the equality functions of `int` and `string`, which compare literal patterns
val name-int-eq: name = new-qualified("std/core/int", "==")
val name-string-eq: name = new-qualified("std/core/string", "==")

fun elab-con-case(scrut-tp: type/ktype, v: vval, brs: list<core/core/branch>): elab vexpr
  val (info, vargs) = data-args(scrut-tp)
  if info.is-open then elab-open-case(info, vargs, v, brs)
  elif is-value-info(info) then elab-value-case(info, vargs, v, brs)
  else elab-boxed-case(info, vargs, v, brs)

fun elab-boxed-case(info: data-info, vargs: list<atype>, v: vval, brs: list<core/core/branch>): elab vexpr
  val p = fresh("d")
  val z = fresh("z")
  val cons = zip-index(info.constrs)   // by position
  val body = match cons
    [(_, ci)] -> con-branch(vargs, ci, Left(z), find-branch(ci, brs))
    _ -> if is-lazy-info(info) then lazy-case(vargs, brs, z, cons)
         else sum-case(vargs, brs, z, cons, wild-body(brs))
  Deref(v, p, Unroll(p, z, body))

// A case on the alternatives `cons` of the boxed sum `z`. Those without a branch of their own
// take the default, if any; a case of the default alone is the default.
fun sum-case(vargs: list<atype>, brs: list<core/core/branch>, z: path, cons: list<(int,con-info)>, def: maybe<() -> elab vexpr>): elab vexpr
  val selected = cons.filter(fn((_, c)) def.is-nothing || brs.any(fn(b) matches(c, b)))
  val alts = selected.map(fn(ic) boxed-alt(vargs, brs, z, ic))
  match def
    Just(d) | alts.is-nil -> d()
    Just(d) | selected.length < cons.length ->
      val y = fresh("default")
      val e = d()
      CaseA(z, alts, Just((y, e)))
    _ -> CaseA(z, alts, Nothing)

// A match on a lazy value tests whether it is in WHNF (`[if-whnf]`), and then matches on its
// strict alternatives or on its thunks. Only a lazy match can name thunks, as Koka forces the
// value of every other match (`type/infer`); without a default, the thunks of a match that
// names none are thus `unreachable`. Inlining can remove the force, so a default may cover
// thunks as well as strict alternatives; it then appears on both sides, which is cheap as
// `elab/match` makes every body that is not an atom a jump to a join point.
fun lazy-case(vargs: list<atype>, brs: list<core/core/branch>, z: path, cons: list<(int,con-info)>): elab vexpr
  val s = fresh("whnf")
  val l = fresh("delay")
  val thunks = cons.filter(fn((_, c)) c.coninfo/is-lazy)
  val stricts = cons.filter(fn((_, c)) !c.coninfo/is-lazy)
  val by-name = thunks.filter(fn((_, c)) brs.any(fn(b) matches(c, b)))
  val def = wild-body(brs)
  val e1 = sum-case(vargs, brs, s, stricts, def)
  val e2 = if by-name.is-nil && def.is-nothing then Unreachable(Nothing, result())
           else sum-case(vargs, brs, l, thunks, def)
  IfWhnf(z, (s, e1), (l, e2))

// the body of the default branch
fun wild-body(brs: list<core/core/branch>): div maybe<() -> elab vexpr>
  brs.filter-map(fn(b) match b { Branch([PatWild]) -> Just(fn() branch-body(b)); _ -> Nothing }).head

fun matches(ci: con-info, br: core/core/branch): bool
  match br
    Branch([PatCon(pc)]) -> pc.get-name == ci.name
    _ -> False

// The binder is the path to the alternative, which names its constructor (`traversal/inj-a-step`).
fun boxed-alt(vargs: list<atype>, brs: list<core/core/branch>, z: path, (i, ci): (int, con-info)): elab (int, path, vexpr)
  val y = child(z, SInjA(i, SumCon(ci.name)))
  val e = con-branch(vargs, ci, Left(y), find-branch(ci, brs))
  (i, y, e)

fun elab-value-case(info: data-info, vargs: list<atype>, v: vval, brs: list<core/core/branch>): elab vexpr
  match info.constrs
    [ci] -> con-branch(vargs, ci, Right(v), find-branch(ci, brs))
    cons ->
      val alts = zip-index(cons).map(fn(ic) value-alt(vargs, brs, v, ic))
      CaseV(v, alts.sort-by-fst.map(snd))

fun sort-by-fst(xs: list<(int,a)>): div list<(int,a)>
  // a stable insertion sort: the alternatives are few
  fun insert(x: (int,a), ys: list<(int,a)>): div list<(int,a)>
    match ys
      Cons(y, rest) | y.fst <= x.fst -> Cons(y, insert(x, rest))
      _ -> Cons(x, ys)
  xs.foldl([], fn(acc, x) insert(x, acc))

// an alternative with the position of its branch in the source, to keep the order of the tests.
// The binder of a variable scrutinee is the path to the alternative, which names its constructor
// (`traversal/inj-v-step`).
fun value-alt(vargs: list<atype>, brs: list<core/core/branch>, v: vval, (i, ci): (int, con-info)): elab (int, (int, path, vexpr))
  val y = match v
    Var(z) -> child(z, SInjV(i, SumCon(ci.name)))
    _ -> fresh("y")
  val b = con-branch(vargs, ci, Right(Var(y)), find-branch(ci, brs))
  (branch-index(ci, brs), (i, y, b))

fun elab-open-case(info: data-info, vargs: list<atype>, v: vval, brs: list<core/core/branch>): elab vexpr
  val p = fresh("d")
  val alts = brs.filter-map(fn(b) match b { Branch([PatCon(info = c)]) -> Just((c, b)); _ -> Nothing }).map(fn(cb) open-alt(info, vargs, p, cb))
  val def = match brs.filter(fn(b) match b { Branch([PatWild]) -> True; _ -> False })
    Cons(b, _) -> branch-body(b)
    Nil -> q-fail("open match without default")
  Deref(v, p, CaseOpen(p, alts, def))

// one binder for each field of the scrutinee `d`: its path, which names the field
// (`traversal/open-steps`)
fun open-alt(info: data-info, vargs: list<atype>, d: path, (ci, br): (con-info, core/core/branch)): elab (name, list<path>, vexpr)
  match br
    Branch([pat]) ->
      record-open-sig(info, ci.name, ci.typeScheme)
      val fields = field-types(vargs, ci)
      val c = child(d, SOpen(ci.name))
      val xs = match fields
        [_] -> [c]
        _ -> zip-index(con-field-names(ci).take(fields.length)).map(fn((i, f)) child(c, SField(i, f)))
      val getters = zip(sub-patterns(pat), zip(fields, xs)).flatmap(fn((p, (s, x))) bind-field(sub-binder(p), s, (id, Var(x))))
      val body = with-fields(getters) { branch-body(br) }
      (ci.name, xs, body)
    _ -> q-fail("unexpected open branch after matching")

// the position of the branch that `find-branch` selects, after all branches if there is none
fun branch-index(ci: con-info, brs: list<core/core/branch>): int
  val ibs = zip-index(brs)
  val by-name = ibs.filter-map(fn((i, b)) match b { Branch([PatCon(c)]) | c.get-name == ci.name -> Just(i); _ -> Nothing })
  val wild = ibs.filter-map(fn((i, b)) match b { Branch([PatWild]) -> Just(i); _ -> Nothing })
  (by-name ++ wild ++ [brs.length]).head.default(brs.length)

fun find-branch(ci: con-info, brs: list<core/core/branch>): <div,exn> maybe<core/core/branch>
  match brs.filter(fn(b) match b { Branch([PatCon(c)]) -> c.get-name == ci.name; _ -> False })
    Cons(b, _) -> Just(b)
    Nil -> match brs.filter(fn(b) match b { Branch([PatWild]) -> True; _ -> False })
      Cons(b, _) -> Just(b)
      Nil ->
        if ci.coninfo/is-lazy then match brs
          Cons(b0, _) -> Just(Branch([PatWild], [Guard(exprTrue, Var(TName(name-unreachable, branch-type(b0)), InfoNone))]))
          Nil -> Nothing
        else Nothing

fun branch-type(b: core/core/branch): <div,exn> type/ktype
  match b.guards
    Cons(g, _) -> g.body.type-of
    Nil -> typeAny

fun con-branch(vargs: list<atype>, ci: con-info, y: either<path,vval>, mbr: maybe<core/core/branch>): elab vexpr
  match mbr
    Nothing -> q-fail("missing branch for " ++ ci.name.show)
    Just(br as Branch([pat])) -> with-tvars(pat-exist-ids(pat)) {
      match pat
        PatCon(_, subs, _, _, exs) | !subs.is-nil ->
          val fields = field-types(vargs, ci)
          val ex-ids = exs.filter(tvar-star).map(fn(tv) tv.tid)
          val ex-sub = map/from-list(zip(con-exs(ci), ex-ids.map(AVar)))
          val (k, payload) = open-con(y, con-exs(ci), ex-ids)
          // the padding of a thunk has no binder
          val binders = subs.map(sub-binder) ++ list(1, fields.length).map(fn(_) Nothing)
          val getters = destructure(zip(binders, zip(con-field-names(ci), fields.map(fn(f) vtype/subst(ex-sub, f)))).map(fn((b, (f, s))) (b, f, s)), (id, payload))
          val body = with-fields(getters) { branch-body(br) }
          k(body)
        _ -> branch-body(br)
    }
    Just -> q-fail("unexpected branch after matching")

fun open-con(y: either<path,vval>, exs: list<tvar>, ex-ids: list<tvar>): elab (kont, vval)
  val (k1, p) = match y
    Left(z) -> unbox-k(z)
    Right(v) -> (id, v)
  val (k2, u) = if exs.is-nil then (id, p) else unpack-k(p, ex-ids)
  (cmp-k(k1, k2), u)

fun unbox-k(y: path): elab (kont, vval)
  val p = fresh("p")
  (fn(e) Unbox(y, p, e), Var(p))

fun unpack-k(v: vval, ids: list<tvar>): elab (kont, vval)
  val u = fresh("e")
  (fn(e) Unpack(v, ids, u, e), Var(u))

fun pat-exist-ids(p: pattern): list<tvar>
  match p
    PatCon(kexists = exs) -> exs.map(fn(tv) tv.tid)
    _ -> []

fun sub-patterns(p: pattern): list<pattern>
  match p
    PatCon(pattern = ps) -> ps
    _ -> []

fun sub-binder(p: pattern): maybe<t-name>
  match p
    PatVar(x) -> Just(x)
    _ -> Nothing

// Construct field getters without emitting reads. A variable occurrence asks
// for its getter in the expression that actually uses the field.
// The fields are a product (`[proj]`), unless there is only one. Getters of different fields
// project the same product, which `paths` merges where it is in scope. The binder of a field
// of a variable is its path, which names the field (`traversal/proj-step`).
fun destructure(fields: list<(maybe<t-name>, field, vtype)>, getter: (kont, vval)): elab list<(name, (kont, vval))>
  match fields
    [(x, _, s)] -> bind-field(x, s, getter)
    _ ->
      val (k, p) = getter
      zip-index(fields).flatmap fn((i, (x, f, s)))
        val y = match p
          Var(z) -> child(z, SField(i, f))
          _ -> fresh("field")
        bind-field(x, s, (fn(e) k(Proj(p, i, y, e)), Var(y)))

fun bind-field(mx: maybe<t-name>, s: vtype, (read, v): (kont, vval)): elab list<(name, (kont, vval))>
  match mx
    Nothing -> []
    Just(TName(x, tp)) ->
      val t = vt(tp)
      val (k, w) = coerce(s, t, v)
      [(x, (cmp-k(read, k), w))]

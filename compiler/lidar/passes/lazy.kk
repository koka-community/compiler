//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Lazy values under evaluation as cells (right after `paths`).

  Koka evaluates a lazy type `T` (`Kind.Infer`) with private functions that pass the lazy
  value under evaluation `@lazy : T⟨B̄⟩*` around:
  - `T/lazy-eval-locked(@lazy, recurse)` matches on `@lazy` and passes it on to `T/lazy-C`
    in the branch of each lazy constructor `C` other than the indirection;
  - `T/lazy-C(@lazy, recurse, fields)` ends every branch in `memoize(@lazy, v)`, which
    elaboration makes an indirection to v (`memoize @lazy (delay (inj_ind v))`, by
    `[memoize-ptr]`), or, where Koka's sizes allow it, in a call
    `T/lazy-C'(@lazy, recurse, fields')`.
  Here the lazy value becomes a cell (`[lock]`): `lazy-eval-locked` locks it in the branch
  of each such constructor (on the `delay` side of its match, see `FromCore.lazyCase`), and
  every `lazy-C` takes it as a cell `cell_|V_C|⟨T⟨ā⟩⟩`. An
  expression in the scope of a cell `c : cell_n⟨T⟨B̄⟩⟩` must consume it:
  - the indirection to `K(v)` (`memoize c (delay (inj_ind K(v)))`) writes K over the cell
    (`[memoize]`, on its side of the lazy sum) if K is a box with `|V_K| ≤ n`, and otherwise,
    like the indirection to any other value, frees the cell or writes the indirection over it
    (`indirect`);
  - a call `lazy-C'(c, recurse, v̄)` passes the cell on if `|V_C'| ≤ n` (by our sizes, which
    may differ from Koka's), and otherwise becomes an indirection to a new thunk `C'(v̄)`,
    which `lazy-whnf` goes on to evaluate;
  - a jump passes the cell on, and the parameter of the join point becomes a cell of the
    smallest size passed (Koka inlines `lazy-C` into `lazy-eval-locked` as a join point); a
    join point that captures a cell, or the lazy value of `lazy-eval-locked`, takes it as a
    parameter instead;
  - a branch without the cell is the thunks of a match on a forced value, which are
    `unreachable` (`[unreachable]` consumes the cell).
  Any other use of a cell is an error (and `CheckLinear` rejects any other `memoize`). The functions are
  found by `Kind.Infer`'s naming (`lazyName`). `paths` has already named the binders of a lock
  as `[lock]` requires: the box `y.roll.delay.injⱼ` of the lazy value `y`, and its contents
  `y.roll.delay.injⱼ.contents`. Elaboration has made Koka's tests of WHNF `[if-whnf]`
  (`Elab.Lazy.whnfTests`).
*/
module compiler/lidar/passes/lazy

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/pretty
import compiler/lidar/env
import compiler/lidar/passes/common

// the lazy value of `lazy-eval-locked` and its type
struct lenv
  env: env
  lazies: lazies
  locked: maybe<(path,atype)>

// fresh names, and the smallest cell passed to each parameter of a join point
alias lstate = (name-supply, name-map<map<int,int>>)

// `L a = M LEnv (NameSupply, M.Map Name (M.Map Int Int)) a`
alias lz = <m-reader<lenv>,m-state<lstate>,qfail,div>

// the cells that an expression consumes, with their size and type
alias cells = map<path,(int,atype)>

fun fresh(s: string): lz path
  state(fn((ns, js)) { val (x, ns') = fresh-path-from("lz" ++ s, ns); (x, (ns', js)) })

pub fun lazy-program(lazies: lazies, prog: program): div (program, list<string>)
  fun one(d: def): <qfail,div> def
    match eval-m({ lazy-def(d) }, Lenv(env-of(prog), lazies, Nothing), (fresh-for(d), map/empty()))
      Left(err) -> q-fail(err)
      Right(d') -> d'
  val (prog', errs) = per-def(one, prog)
  fun cell-of(d: def): list<(name,vtype)>
    match d
      DefFun(f, _, Cons((_, _, c), _)) | c.is-vcell -> [(f, c)]
      _ -> []
  val cells = map/from-list(prog'.defs.flatmap(cell-of))
  fun with-cell(f: name, sig: sig): sig
    match (cells.lookup(f), sig)
      (Just(c), SigFun(tvs, Cons((m, _), ps), q, r, fip)) -> SigFun(tvs, Cons((m, c), ps), q, r, fip)
      _ -> sig
  (prog'(sigs = prog.sigs.kvalue/map(with-cell)), errs)

// the first parameter of a `lazy-C` function is the cell of its constructor, and the first
// parameter of `lazy-eval-locked` is the lazy value that it locks
fun lazy-def(d: def): lz def
  val lazies = asks(lenv/lazies)
  match d
    DefFun(f, tvs, Cons((x, m, t), ps), q, r, body, inl, pa) | lazies.cons.lookup(f).is-just ->
      val n = match lazies.cons.lookup(f) { Just((_, n, _)) -> n; Nothing -> 0 }
      match t
        VPtr(a as ACon(tc)) | lazies.indirect.contains-key(tc) ->
          val body' = cell-e(map/empty().set(x, (n, a)), body)
          DefFun(f, tvs, Cons((x, m, VCell(n, a)), ps), q, r, body', inl, pa)
        _ -> q-fail("a lazy constructor function whose first parameter is not a lazy value: " ++ x.show)
    DefFun(f, tvs, args as Cons((x, _, VPtr(a)), _), q, r, body, inl, pa) | lazies.locked.member(f) ->
      val body' = local(fn(le: lenv) le(locked = Just((x, a))), { cell-e(map/empty(), body) })
      DefFun(f, tvs, args, q, r, body', inl, pa)
    _ -> d.with-body(cell-e(map/empty(), d.body))

// An expression that consumes the cells `cs` (see the top).
fun cell-e(cs: cells, expr: vexpr): lz vexpr
  if expr.is-unreachable then expr else cell-e-consumed(cs, expr)

fun cell-e-consumed(cs: cells, expr: vexpr): lz vexpr
  match cs.keys.filter(fn(c) !fv-e(expr).member(c))
    Cons(c, _) -> q-fail("the cell " ++ c.show ++ " is not filled")
    Nil -> ()
  val locked = asks(lenv/locked)
  val cons = asks(fn(le) le.lazies.cons)
  fun operands(e: vexpr): lz set<path>
    var acc := set/empty()
    descend-e(fn(p) { acc := acc.add(p); p }, fn(v) { acc := acc.union(fv-v(v)); v }, fn(_, b) b, e)
    acc
  fun keys-set(): div set<path>
    set/from-list(cs.keys)
  fun fallback(): lz vexpr
    if !keys-set().disjoint(operands(expr)) then q-fail("unexpected use of a cell in " ++ expr.ppr)
    else descend-e(fn(p) p, cell-v, fn(_, e) cell-e(cs, e), expr)
  val no-cells = cs.is-empty
  match expr
    Deref(Var(x), y, Unroll(y', z, IfWhnf(z', (s, e1), (l, CaseA(l', alts, dflt))))) | y' == y && z' == z && l' == l && no-cells ->
      match locked
        Just((x', a)) | x == x' ->
          val ind = indirect-of(a)
          val (thunks, _) = sides-of(a)
          fun lock-alt((i, b, e): (int, path, vexpr)): lz (int, path, vexpr)
            match thunks.lookup(fn(j) j == i)
              Just(ABox(w)) | i != ind ->
                val n = reuse-size(w)
                (i, b, lock((x, n, a), b, e))
              _ -> (i, b, cell-e(cs, e))
          val e1' = cell-e(cs, e1)
          val alts' = alts.map(lock-alt)
          val dflt' = dflt.map(fn((u, e)) (u, cell-e(cs, e)))
          Deref(Var(x), y, Unroll(y, z, IfWhnf(z, (s, e1'), (l, CaseA(l, alts', dflt')))))
        _ -> fallback()
    Memoize(Var(c), Delay, i, v) | cs.contains-key(c) && cs.size == 1 -> if fv-v(v).member(c) then fallback() else
      val (n, a) = match cs.lookup(c) { Just(na) -> na; Nothing -> impossible("compiler/lidar/passes/lazy: no cell") }
      val ind = indirect-of(a)
      if i == ind then memoize(c, n, a, cell-v(v))
      else q-fail("memoizing alternative " ++ i.show ++ " of a value under evaluation, which is not the indirection")
    Call(f, ts, Cons(Var(c), vs)) | cons.contains-key(f) && cs.contains-key(c) && cs.size == 1 -> if set/unions(vs.map(fv-v)).member(c) then fallback() else
      val (k, m, fs) = match cons.lookup(f) { Just(kmf) -> kmf; Nothing -> impossible("compiler/lidar/passes/lazy: no constructor") }
      val (n, a) = match cs.lookup(c) { Just(na) -> na; Nothing -> impossible("compiler/lidar/passes/lazy: no cell") }
      val vs' = vs.map(cell-v)
      if m <= n then Call(f, ts, Cons(Var(c), vs'))
      else
        val lzcon = con-value(a, k, pad-fields(fs, vs'.drop(1)))   // without `recurse`
        indirect(c, a, lzcon)
    Jump(j, ts, vs) ->
      val ivs = vs.map-indexed(fn(i, v) (i, v))
      val passed = ivs.flatmap(fn((i, v)) match v { Var(c) | cs.contains-key(c) -> [(i, c)]; _ -> [] })
      val others = set/unions(ivs.flatmap(fn((i, v)) if passed.any(fn((p, _)) p == i) then [] else [fv-v(v)]))
      if passed.length != cs.size || !keys-set().disjoint(others) then
        q-fail("jump to " ++ j.show ++ " with a cell that is not a parameter")
      else
        val sizes = map/from-list(passed.map(fn((i, c)) (i, match cs.lookup(c) { Just((n, _)) -> n; Nothing -> 0 })))
        modify(fn((ns, js: name-map<map<int,int>>)) (ns, js.map/update(j, sizes, fn(old: map<int,int>, new: map<int,int>) old.union-with(new, min))))
        Jump(j, ts, vs.map(cell-v))
    Let(x, t, e1, e2) ->
      val fv1 = fv-e(e1)
      val cs1 = cs.filter(fn(c, _) fv1.member(c))
      val cs2 = cs.filter(fn(c, _) !fv1.member(c))
      val e1' = cell-e(cs1, e1)
      Let(x, t, e1', cell-e(cs2, e2))
    IfYielding(v, (k3, e3), (k2, e2)) ->
      val e3' = cell-e(map/empty(), e3)
      IfYielding(v, (k3, e3'), (k2, cell-e(map/empty(), e2)))
    Join(j, tvs, ps, e1, e2) ->
      // a cell or locked value that the join point captures becomes a parameter, which its
      // jumps pass on
      val fv1 = fv-e(e1)
      val captured = (cs.list.map(fn((c, (_, a))) (c, a)) ++ locked.list).filter(fn((c, _)) fv1.member(c))
      match captured
        Cons ->
          val params = captured.map(fn((c, a)) (c, fresh("cell"), a))
          fun rename(y: path): div maybe<vval>
            params.find-maybe(fn((c, c', _)) if c == y then Just(Var(c')) else Nothing)
          val ps' = ps ++ params.map(fn((_, c', a)) (c', Owned, VPtr(a)))
          val e2' = subst-jump(j, fn(ts, vs) Jump(j, ts, vs ++ params.map(fn((c, _, _)) Var(c))), e2)
          cell-e(cs, Join(j, tvs, ps', subst-e(rename, e1), e2'))
        Nil ->
          // the jumps come first, and give the parameters that are cells
          val e2' = cell-e(cs, e2)
          val sizes = gets(fn((_, js: name-map<map<int,int>>)) js.lookup(j).default(map/empty()))
          val ps' = ps.map-indexed fn(i, (x, m, t))
            match (sizes.lookup(i), t)
              (Nothing, _) -> (x, m, t)
              (Just(n), VPtr(a)) -> (x, m, VCell(n, a))
              (Just, _) -> q-fail("a cell passed to a parameter of " ++ j.show ++ " that is not a pointer")
          val e1' = cell-e(map/from-list(ps'.flatmap(fn((x, _, t)) match t { VCell(n, a) -> [(x, (n, a))]; _ -> [] })), e1)
          Join(j, tvs, ps', e1', e2')
    _ -> fallback()

// Lock the box `b` of a lazy alternative of the lazy value `x` in `e`, whose uses of `x` become
// uses of the cell `b.credit`. The box is a descendant of `x`, so only `x` itself is renamed.
fun lock((x, n, a): (path, int, atype), b: path, e: vexpr): lz vexpr
  val c = child(b, SCredit)
  val body = match e
    Unbox(b', _, e') | b' == b -> e'
    _ -> e
  val body' = cell-e(map/empty().set(c, (n, a)), subst-e(fn(y) if y == x then Just(Var(c)) else Nothing, body))
  Unbox(b, child(b, SContents), Lock(b, body'))

// the lambdas in a value have no cells
fun cell-v(v: vval): lz vval
  lams-v(fn(_, _, e) cell-e(map/empty(), e), v)

// the indirection to `v` in the cell `c`: write the constructor of `v` over the cell if it fits
fun memoize(c: path, n: int, a: atype, v: vval): lz vexpr
  val (thunks, strict) = sides-of(a)
  match v
    Ptr(_, Roll(_, InjLazy(d, _, InjA(k, _, Box(w))))) ->
      val alts = match d { Whnf -> strict; Delay -> thunks }
      val fits = match alts.lookup(fn(j) j == k)
        Just(ABox(s)) -> match try-q({ reuse-size(s) }) { Just(m) -> m <= n; Nothing -> False }
        _ -> False
      if fits then Memoize(Var(c), d, k, w) else indirect(c, a, v)
    _ -> indirect(c, a, v)

// `indirect c v`: free the cell if it is unique, and otherwise write an indirection to `v` over it
fun indirect(c: path, a: atype, v: vval): lz vexpr
  val i = indirect-of(a)
  val r = fresh("r")
  val p = fresh("p")
  Let(r, VPtr(a), Ret(v),
      IsUnique(c, Free(c, Ret(Var(r))),
                  Let(p, VPtr(a), Memoize(Var(c), Delay, i, Var(r)), Ret(Var(r)))))

// the lazy constructor with tag k and fields v̄ at the type of a cell
fun con-value(a: atype, k: int, vs: list<vval>): lz vval
  val env = asks(lenv/env)
  val b = data-body(env, a)
  val (thunks, _) = sides-of(a)
  match thunks.lookup(fn(j) j == k)
    Just(ABox(VExists)) -> q-fail("a lazy constructor with existential fields: " ++ a.ppr)
    Just(ABox) -> Ptr(a, Roll(a, InjLazy(Delay, b, InjA(k, ASum(thunks), Box(prod-val(vs))))))
    _ -> q-fail("no lazy constructor " ++ k.show ++ " in " ++ a.ppr)

// the thunks and the strict alternatives of a lazy type
fun sides-of(a: atype): lz (list<(int,atype)>, list<(int,atype)>)
  lazy-sides(asks(lenv/env), a)

// the tag of the indirection of a lazy type
fun indirect-of(a: atype): lz int
  val inds = asks(fn(le) le.lazies.indirect)
  match a
    ACon(n) | inds.contains-key(n) -> inds.lookup(n).default(0)
    _ -> q-fail("not a lazy type: " ++ a.ppr)

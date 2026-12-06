//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Unique contexts in join points (right after `tailrec`).

  A context that is unique can be plugged and appended in place without `ctx-copy`. This
  pass finds the binders of contexts that always hold a unique value, makes the parameters
  among them unique, and removes the copies of unique values:

    join rec j(acc : ctx) = ... let a = acc ++ ctx K in jump j(a) ... let c = ctx-copy acc in c[v]
    in jump j(c₀)
    ~> join rec j(acc :! ctx) = ... let a = acc ++ ctx K in jump j(a) ... acc[v]
       in let c₁ = ctx-copy c₀ in jump j(c₁)

  The candidates are the owned or unique parameters of join points and the binders of `let`
  (`[let-unique]`) of context type, and the unique parameters of the definition. A candidate is excluded if a borrowed use may demote it: `dup x`, a borrowed
  argument of a call or jump, or a capture of a recursive join point (which is borrowed). So is
  a name that is also bound by another binder, and a parameter of a recursive join point whose
  body has no `ctx-copy` (promoting it would only add a copy at the entry).

  The unique binders U are the greatest set of candidates such that every value that flows
  into one is unique given U (`uniq`, as `check-linear/unique-v`): the arguments of every jump
  to a non-recursive join point, those of the jumps in the body of a recursive one, and the
  results of the bound expression of a `let` (`tails`). A result is a value, an append or a
  copy (which are unique), `null` (the dummy, which never reaches the binder of `[is-null]`),
  or a call to a function with a unique result. The jumps that enter a recursive join point
  can copy a shared argument for a promoted parameter once per loop instead of once per
  iteration. Then `ctx-copy v` of a unique `v` is `v` (`kk_cctx_copy` only copies a shared
  context): `let x = ctx-copy v in e` becomes `e[x := v]`. `check-linear` validates the result.

  The body of a closure is a scope of its own, in which the variables it captures are owned.
*/
module compiler/lidar/passes/uniquejoins

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/env
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/build
import compiler/lidar/passes/common

// `State NameSupply`
alias uj = <m-state<name-supply>,div>

pub fun uniquejoins-program(prog: program): div program
  val env = env-of(prog)
  fun params(d: def): list<(path,mode,vtype)>
    match d
      DefFun(args = a) -> a
      DefVal -> []
  fun one(d: def): div def
    var st := fresh-for(d)
    val body = handle({ unique-scope(env, params(d), d.body) })
      fun get() st
      fun put(s) st := s
    d.with-body(body)
  prog(defs = prog.defs.map(one))

// rewrite the body of a definition or closure; names are fresh in the whole definition
fun unique-scope(env: env, ps: list<(path,mode,vtype)>, body: vexpr): uj vexpr
  val body' = closures(env, body)
  val start = Facts(ps.map(fn((x, _, _)) x), ps.filter(fn((_, m, t)) m == Unique && is-ctx(t)).map(fn((x, _, _)) x), set/empty(), [])
  val u = unique(env, start.combine(facts(env, map/empty(), body')))
  rewrite(u, body')

fun closures(env: env, e: vexpr): uj vexpr
  descend-e(fn(p) p, fn(v) lams-v(fn(qs, _, b) unique-scope(env, qs, b), v), fn(_, b) closures(env, b), e)

// a context, or a context that may be null (whose `[is-null]` binds the context itself)
fun is-ctx(t: vtype): bool
  match t
    VCtx -> True
    VOrNull(s) -> is-ctx(s)
    _ -> False

// what flows into a binder: a value, the result of a call, a unique context (of `[ctx-append]`
// or `[ctx-copy]`), or another result
type flow
  FVal(v: vval)
  FCall(f: name)
  FUnique
  FOther

// the results of an expression, in its tail positions (the bodies of its join points
// included, and its jumps excluded)
fun tails(expr: vexpr): div list<flow>
  match expr
    Ret(v) -> [FVal(v)]
    Call(f) -> [FCall(f)]
    Append -> [FUnique]
    CtxCopy -> [FUnique]
    Plug -> [FOther]
    Memoize -> [FOther]
    Jump -> []
    Unreachable -> []
    Let(_, _, _, e) -> tails(e)
    App -> [FOther]
    Gen -> [FOther]
    CastEv -> [FOther]
    Total -> [FOther]
    _ ->
      var acc := []
      descend-e(fn(p) p, fn(v) v, fn(_, e) { acc := acc ++ tails(e); e }, expr)
      acc

// the binders of a scope (with repetitions), the binders among them that are candidates, the
// variables that may be demoted, and what flows into binders
struct facts
  binders: list<path>
  cands: list<path>
  demoted: set<path>
  flows: list<(path, flow)>

val no-facts = Facts([], [], set/empty(), [])

fun combine(a: facts, b: facts): facts
  Facts(a.binders ++ b.binders, a.cands ++ b.cands, a.demoted.union(b.demoted), a.flows ++ b.flows)

fun concat-facts(fs: list<facts>): facts
  fs.foldl(no-facts, combine)

// the facts of an expression, with the parameter modes of the join points in scope; the bodies
// of closures are not part of the scope
fun facts(env: env, js: name-map<list<mode>>, expr: vexpr): div facts
  fun sub(): div facts
    var acc := no-facts
    descend-e(fn(p) p, fn(v) v, fn(xs, e) { acc := acc.combine(Facts(xs, [], set/empty(), []).combine(facts(env, js, e))); e }, expr)
    acc
  // a join point with the arguments of the jumps that flow into its parameters
  fun point(ps: list<(path,mode,vtype)>, profitable: bool, caps: set<path>, iters: list<list<vval>>): facts
    val xs = ps.map(fn((x, _, _)) x)
    Facts(xs, ps.filter(fn((_, m, t)) is-ctx(t) && (m == Unique || (m == Owned && profitable))).map(fn((x, _, _)) x), caps,
          iters.flatmap(fn(vs) zip(xs, vs).map(fn((x, v)) (x, FVal(v)))))
  fun demote(vs: list<vval>): div facts
    no-facts(demoted = set/from-list(unions(vs.map(fv-v)).list.map(canonical)))
  fun borrowed(ms: list<mode>, vs: list<vval>): list<vval>
    zip(ms, vs).filter(fn((m, _)) m == Borrowed).map(snd)
  match expr
    Join(j, _, ps, e1, e2) ->
      point(ps, True, set/empty(), jump-args(j, e2)).combine(facts(env, js, e1)).combine(facts(env, js.set(j, ps.map(fn((_, m, _)) m)), e2))
    // the jumps in the bodies iterate, and their captures are borrowed
    JoinRec(_, ds, e) ->
      val js' = map/from-list(ds.map(fn(JoinDef(j, _, ps, _)) (j, ps.map(fn((_, m, _)) m)))).union(js)
      fun iter(JoinDef(j, _, ps, jbody): join-def): div facts
        val caps = fv-e(jbody).difference(set/from-list(ps.map(fn((x, _, _)) x)))
        point(ps, has-copy(jbody), caps, ds.flatmap(fn(d) jump-args(j, d.body))).combine(facts(env, js', jbody))
      concat-facts(ds.map(iter)).combine(facts(env, js', e))
    Let(x, t, e1) -> Facts([], if is-ctx(t) then [x] else [], set/empty(), tails(e1).map(fn(r) (x, r))).combine(sub())
    Dup(_, x) -> demote([Var(x)]).combine(sub())
    Call(f, _, vs) -> demote(borrowed(param-modes(env, f, vs.length), vs))
    Jump(j, _, vs) -> demote(borrowed(js.lookup(j).default([]), vs))
    _ -> sub()

// whether an expression copies a context outside of closures
fun has-copy(e: vexpr): div bool
  match e
    CtxCopy -> True
    _ -> e.subexprs.any(has-copy)

// the greatest set of candidates that only receive unique values
fun unique(env: env, fs: facts): div set<path>
  fun count(xs: list<path>): map<path,int>
    xs.foldl(map/empty(), fn(m, x) m.set(x, m.lookup(x).default(0) + 1))
  val bound = count(fs.binders)
  val cands = count(fs.cands)
  val flows : map<path,list<flow>> = fs.flows.foldl(map/empty(), fn(m, (x, v)) m.set(x, Cons(v, m.lookup(x).default([]))))
  fun fixpoint(u: set<path>): div set<path>
    val u' = u.filter(fn(x) flows.lookup(x).default([]).all(fn(r) uniq-f(env, u, r)))
    if u'.size == u.size then u else fixpoint(u')
  fixpoint(set/from-list(cands.list.filter(fn((x, n)) bound.lookup(x) == Just(n)).map(fst)).difference(fs.demoted))

// a unique value given the unique binders (`check-linear/unique-v`)
fun uniq(u: set<path>, v: vval): div bool
  match v
    Var(x) -> u.member(canonical(x))
    UnitV -> True
    Inj(_, _, w) -> uniq(u, w)
    Tuple(vs) -> vs.all(fn(w) uniq(u, w))
    Pack(_, _, w) -> uniq(u, w)
    Context -> True
    Some(w) -> uniq(u, w)
    Null -> True
    Up(w) -> uniq(u, w)
    _ -> False

// a unique result given the unique binders
fun uniq-f(env: env, u: set<path>, r: flow): div bool
  match r
    FVal(v) -> uniq(u, v)
    FCall(f) -> result-mode(env, f) == Unique
    FUnique -> True
    FOther -> False

// promote unique parameters, copy shared arguments at recursive join entries,
// and remove copies of unique values
fun rewrite(u: set<path>, expr: vexpr): uj vexpr
  fun promote(ps: list<(path,mode,vtype)>): list<(path,mode,vtype)>
    ps.map(fn((x, m, t)) (x, if u.member(x) then Unique else m, t))
  match expr
    Join(j, tvs, ps, e1, e2) ->
      val e1' = rewrite(u, e1)
      Join(j, tvs, promote(ps), e1', rewrite(u, e2))
    JoinRec(t, ds, e) ->
      val ds' = ds.map(fn(d) { val b = rewrite(u, d.body); JoinDef(d.name, d.tvars, promote(d.params), b) })
      val e' = rewrite(u, e)
      // the argument of an owned parameter that becomes unique is copied unless it is unique
      fun arg(tvs: list<tvar>, tys: list<atype>, (x, m, pt): (path,mode,vtype), v: vval): uj (kont, vval)
        if m == Owned && u.member(x) && !uniq(u, v) then
          val c = state(fn(ns) fresh-path-from("copy", ns))
          val ct = vtype/inst(tvs, tys, pt)
          (fn(b) Let(c, ct, CtxCopy(v), b), Var(c))
        else (fn(b) b, v)
      fun entry(j: name, tvs: list<tvar>, ps: list<(path,mode,vtype)>, tys: list<atype>, vs: list<vval>): uj vexpr
        val kvs = zip(ps, vs).map(fn((p, v)) arg(tvs, tys, p, v))
        compose(kvs.map(fst))(Jump(j, tys, kvs.map(snd)))
      JoinRec(t, ds', ds.foldl(e', fn(e1, JoinDef(j, tvs, ps, _)) subst-jump(j, fn(tys, vs) entry(j, tvs, ps, tys, vs), e1)))
    CtxCopy(v) -> if uniq(u, v) then Ret(v) else expr
    Let(x, _, CtxCopy(v), e) -> if uniq(u, v) then rewrite(u, replace-e(map/empty().set(x, v), e)) else descend-e(fn(p) p, fn(w) w, fn(_, b) rewrite(u, b), expr)
    _ -> descend-e(fn(p) p, fn(w) w, fn(_, b) rewrite(u, b), expr)

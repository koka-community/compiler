//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Construction and rewriting helpers used only by typed IR passes.
// Upstream's `Const` traversals collect into a local variable, its `Monad m` helpers take
// effectful callbacks, and its `Either String`/`MonadFail` results raise `qfail`.
module compiler/lidar/passes/common

import std/core/undiv
import std/core/unsafe
import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/common/failure
import compiler/lib/scc
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/pretty

// the recursive group of each definition: its strongly connected component in the graph of
// the globals that the bodies of definitions refer to (`globals-e`, or fewer)
pub fun rec-groups(globals: (vexpr) -> div set<name>, prog: program): div name-map<name-set>
  val defined = set/from-list(prog.defs.map(fn(d) d.name))
  val nodes = prog.defs.map(fn(d) (d.name, globals(d.body).list.filter(fn(g) defined.member(g))))
  val groups = scc(nodes)
  map/from-list(groups.flatmap(fn(gr) { val s = set/from-list(gr); gr.map(fn(f) (f, s)) }))

// the modes of the parameters of a call with n arguments
pub fun param-modes(env: env, f: name, n: int): list<mode>
  match env.sigs.lookup(f)
    Just(SigFun(_, ps)) -> ps.map(fst) ++ replicate(Owned, n - ps.length)
    _ -> replicate(Owned, n)

// the mode of the result of a call
pub fun result-mode(env: env, f: name): mode
  match env.sigs.lookup(f)
    Just(SigFun(_, _, q)) -> q
    _ -> Owned

// values of these types need no references, also through named types
pub fun trivial-ty(env: env, t: ty): div bool
  is-trivial-with(fn(a) try-q(fn() data-body(env, a)), t)

// values of these types need no reference counting, where `unroll` gives the body of a
// named type if it is known (a type with a single constructor without fields, for example)
pub fun is-trivial-with(unroll: (atype) -> div maybe<atype>, t: ty): div bool
  match t
    V(v) -> trivial-v(unroll, v)
    A(a) -> trivial-a(unroll, a)

fun trivial-v(unroll: (atype) -> div maybe<atype>, v: vtype): div bool
  match v
    VRaw -> True
    VUnit -> True
    VProd(fs) -> fs.all(fn((_, s)) trivial-v(unroll, s))
    VSum(ts) -> ts.all(fn((_, s)) trivial-v(unroll, s))
    VExists(_, b) -> trivial-v(unroll, b)
    VPtr(a) -> trivial-a(unroll, a)
    VReuse -> False
    VCtx -> False
    VCell -> False
    VOrNull(b) -> trivial-v(unroll, b)
    VToken -> False

fun trivial-a(unroll: (atype) -> div maybe<atype>, a: atype): div bool
  match a
    AUnit -> True
    ASum(ts) -> ts.all(fn((_, s)) trivial-a(unroll, s))
    ACon -> match unroll(a)
      Just(b) -> trivial-a(unroll, b)
      Nothing -> False
    AAny -> False
    APrim -> False
    ALazy(l, b) -> trivial-a(unroll, l) && trivial-a(unroll, b)
    ABox -> False
    AScalar -> False
    AFun -> False
    AForall -> False
    AVar -> False
    AApp -> False
    ALam -> False

// Run a pass on each definition; a definition that fails is kept, with its error.
pub fun per-def(f: (def) -> <qfail|e> def, prog: program): e (program, list<string>)
  val results = prog.defs.map fn(d)
    match run-q(fn() f(d))
      Left(err) -> (d, [d.name.show ++ ": " ++ err])
      Right(d') -> (d', [])
  (prog(defs = results.map(fst)), results.flatmap(snd))

pub fun per-body(f: (def) -> <qfail|e> vexpr, prog: program): e (program, list<string>)
  per-def(fn(d) d.with-body(f(d)), prog)

pub fun with-body(d: def, e: vexpr): def
  match d
    DefFun(n, tvs, ps, q, r, _, inl, pa) -> DefFun(n, tvs, ps, q, r, e, inl, pa)
    DefVal(n, tvs, init, t, _) -> DefVal(n, tvs, init, t, e)

// A fresh-name supply belongs to one definition, shared by all of a pass's
// nested scopes. Reserve description names too: they can outlive their binders.
pub struct name-supply
  next: int
  used: name-set

pub fun fresh-for(d: def): div name-supply
  val args = match d
               DefFun(_, _, ps) -> ps.map(fn((x, _, _)) x)
               DefVal -> []
  val types = match d
                DefFun(_, _, ps, _, r) -> ps.flatmap(fn((_, _, t)) mentioned-t(t)) ++ mentioned-t(r)
                DefVal(_, _, _, t) -> mentioned-t(t)
  NameSupply(0, set/from-list((args ++ mentioned-e(d.body) ++ types).map(fn(p) p.root)))

pub fun fresh-name-from(stem: string, NameSupply(i, used): name-supply): div (name, name-supply)
  val n = new-hidden-name(stem ++ i.show)
  if used.member(n) then fresh-name-from(stem, NameSupply(i + 1, used))
  else (n, NameSupply(i + 1, used.add(n)))

pub fun fresh-path-from(stem: string, supply: name-supply): div (path, name-supply)
  val (n, supply') = fresh-name-from(stem, supply)
  (root(n), supply')

pub fun mentioned-t(t: vtype): div list<path>
  var acc := []
  traverse-reuse-contents(fn(p) { match p { Nothing -> (); Just(Contents(_, v, s)) -> acc := acc ++ v.map(mentioned-v).default([]) ++ mentioned-t(s) }; p }, t)
  acc

pub fun mentioned-e(e: vexpr): div list<path>
  val annotations = match e
    Let(_, t) -> mentioned-t(t)
    LetGlob(_, _, ts) -> ts.flatmap(fn(a) mentioned-t(VPtr(a)))
    CastEv(u, t) -> mentioned-t(u) ++ mentioned-t(t)
    Unreachable(_, t) -> mentioned-t(t)
    Call(_, ts) -> ts.flatmap(fn(a) mentioned-t(VPtr(a)))
    Jump(_, ts) -> ts.flatmap(fn(a) mentioned-t(VPtr(a)))
    LetCast(_, b) -> mentioned-t(VPtr(b))
    Join(_, _, ps) -> ps.flatmap(fn((_, _, t)) mentioned-t(t))
    JoinRec(t, ds) -> Cons(t, ds.flatmap(fn(d) d.params.map(fn((_, _, t')) t'))).flatmap(mentioned-t)
    _ -> []
  var acc := []
  descend-e(fn(x) { acc := acc ++ [x]; x }, fn(v) { acc := acc ++ mentioned-v(v); v }, fn(xs, body) { acc := acc ++ xs ++ mentioned-e(body); body }, e)
  annotations ++ acc

pub fun mentioned-v(v: vval): div list<path>
  val annotations = match v
    Var(x) -> [x]
    Inj(_, t) -> mentioned-t(t)
    Ptr(a) -> mentioned-t(VPtr(a))
    Pack(t, ts) -> mentioned-t(t) ++ ts.flatmap(fn(a) mentioned-t(VPtr(a)))
    TyApp(_, ts) -> ts.flatmap(fn(a) mentioned-t(VPtr(a)))
    Context(a) -> mentioned-t(VPtr(a))
    Null(t) -> mentioned-t(t)
    NoReuse(_, p) -> match p
      Nothing -> []
      Just(Contents(_, w, t)) -> w.map(mentioned-v).default([]) ++ mentioned-t(t)
    _ -> []
  var acc := []
  descend-v(fn(a) { acc := acc ++ mentioned-a(a); a }, fn(w) { acc := acc ++ mentioned-v(w); w }, v)
  annotations ++ acc

pub fun mentioned-a(a: aval): div list<path>
  match a
    Lam(ps, t, e) -> ps.map(fn((x, _, _)) x) ++ ps.flatmap(fn((_, _, s)) mentioned-t(s)) ++ mentioned-t(t) ++ mentioned-e(e)
    _ ->
      val annotations = match a
        InjA(_, t) -> mentioned-t(VPtr(t))
        Roll(t) -> mentioned-t(VPtr(t))
        InjLazy(_, t) -> mentioned-t(VPtr(t))
        OpenCon(_, ts) -> ts.flatmap(fn(t) mentioned-t(VPtr(t)))
        _ -> []
      var acc := []
      descend-a(fn(x) { acc := acc ++ [x]; x }, fn(b) { acc := acc ++ mentioned-a(b); b }, fn(w) { acc := acc ++ mentioned-v(w); w }, a)
      annotations ++ acc

// Discard an owned value by destructuring it down to boxed operands and credits.
// Children use their canonical paths, reusing those already in scope. Sequencing
// a sum or existential drop needs a fresh root from the caller. Children of a trivial
// type (`trivial-ty`) are not discarded.
pub fun drop-value(trivial: (ty) -> <div|e> bool, fresh: () -> <div|e> path, scope: scope, x: path, t: ty, e: vexpr): <div|e> vexpr
  if trivial(t) then e
  else match t
    A -> Drop(x, e)
    V(v) -> match v
      VPtr ->
        val y = child(x, SDeref)
        reuse-children(scope, Deref(Var(x), y, Drop(y, e)))
      VProd ->
        val fields = fields-at(x, v).filter(fn((_, _, s)) !trivial(V(s)))
        val inner = scope-of(fields.map(fn((y, _, _)) y)).union(scope)
        val body = fields.reverse.foldl(e, fn(rest, (y, _, s)) drop-value(trivial, fresh, inner, y, V(s), rest))
        project-all(scope, x, fields, body)
      VSum(ts) ->
        val u = fresh()
        val alts = ts.map-indexed fn(i, (c, s))
          val y = child(x, SInjV(i, c))
          (i, y, drop-value(trivial, fresh, scope.set(y, Nothing), y, V(s), Ret(UnitV)))
        // A continuation can bind roots. Keep it outside the case,
        // rather than copying its binders into every alternative.
        Let(u, VUnit, reuse-children(scope, CaseV(Var(x), alts)), e)
      VExists(tvs, s) ->
        val y = child(x, SPack)
        val u = fresh()
        // Keep the continuation outside the existential's scope.
        // Fresh types only need to avoid the payload's free variables.
        val start = Cons(0, tvs ++ s.ftv).foldl(0, min) - 1
        val bs = list(0, tvs.length - 1).map(fn(i) start - i)
        val s' = vtype/inst(tvs, bs.map(AVar), s)
        val body = drop-value(trivial, fresh, scope.set(y, Nothing), y, V(s'), Ret(UnitV))
        Let(u, VUnit, reuse-children(scope, Unpack(Var(x), bs, y, body)), e)
      // the null is not dropped: it may have a garbage tag
      VOrNull(s) ->
        val y = child(x, SSome)
        val u = fresh()
        val body = drop-value(trivial, fresh, scope.set(y, Nothing), y, V(s), Ret(UnitV))
        Let(u, VUnit, reuse-children(scope, IsNull(Var(x), Ret(UnitV), (y, body))), e)
      VReuse -> Free(x, e)
      VCtx -> Drop(x, e)
      // a cell is linear and never dropped, which `Check` rejects
      VCell -> Drop(x, e)
      // a token is left unused only on a path that diverges (`let x = unreachable in …`, after
      // a test for null); it has no representation, and `CheckLinear` rejects it elsewhere
      VToken -> e
      VUnit -> e
      VRaw -> e

// project fields of a product variable around an expression, reusing those in scope
pub fun project-all(scope: scope, x: path, fields: list<(path,int,vtype)>, body: vexpr): div vexpr
  fields.foldr(body, fn((y, i, _), e) reuse-children(scope, Proj(Var(x), i, y, e)))

// An `[if-yielding]` as the branch that is taken if no effect yields, and its yielding branch,
// which is cold.
pub fun yielding-alts(expr: vexpr): maybe<(vexpr, vexpr)>
  match expr
    IfYielding(_, (_, e3), (_, e2)) -> Just((e2, e3))
    _ -> Nothing

// the bodies of the alternatives of a `CaseV`, by index
pub fun alt-bodies(alts: list<(int,path,vexpr)>): list<vexpr>
  alts.sort-by(fn((i, _, _), (j, _, _)) i < j).map(fn((_, _, e)) e)

fun sort-by(xs: list<a>, lt: (a, a) -> bool): list<a>
  match xs
    Nil -> Nil
    Cons(p, rest) ->
      sort-by(rest.filter(fn(x) lt(x, p)).pretend-decreasing, lt) ++ [p] ++ sort-by(rest.filter(fn(x) !lt(x, p)).pretend-decreasing, lt)

// the descendant of a value at steps from it, if the value shows it
pub fun project(v: vval, ss0: list<step>): maybe<vval>
  match ss0
    Nil -> Just(v)
    Cons(s, ss) -> match (v, s)
      (Var(x), _) -> Just(Var(ss0.foldl(x, child)))
      (Tuple(ws), SField(i)) | i < ws.length -> match ws.drop(i)
        Cons(w, _) -> project(w, ss)
        Nil -> Nothing
      (Inj(i, _, w), SInjV(j)) | i == j -> project(w, ss)
      (Pack(_, _, w), SPack) -> project(w, ss)
      (Some(w), SSome) -> project(w, ss)
      _ -> Nothing

// the known value of a variable: the descendant of the known value of the longest prefix of its path
pub fun value-at(vals: map<path,vval>, Path(x, ss): path): maybe<vval>
  list(0, ss.length).reverse.find-maybe fn(k)
    match vals.lookup(Path(x, ss.take(k)))
      Just(v) -> project(v, ss.drop(k))
      Nothing -> Nothing

// replace each jump to a join point
pub fun subst-jump(j: name, f: (list<atype>, list<vval>) -> <div|e> vexpr, expr: vexpr): <div|e> vexpr
  match expr
    Jump(k, ts, vs) | k == j -> f(ts, vs)
    Join(k, tvs, ps, e1, e2) | k == j -> Join(k, tvs, ps, subst-jump(j, f, e1), e2)
    JoinRec(_, ds) | ds.any(fn(d) d.name == j) -> expr
    _ -> descend-e(fn(p) p, fn(v) v, fn(_, e) subst-jump(j, f, e), expr)

// substitute types for type variables, which the expression does not bind again
pub fun subst-types-e(sub: sub, expr: vexpr): div vexpr
  val annotated = match expr
    Let(x, t, e1, e2) -> Let(x, vtype/subst(sub, t), e1, e2)
    LetGlob(x, g, ts, e) -> LetGlob(x, g, ts.map(fn(a) atype/subst(sub, a)), e)
    CastEv(u, t, e) -> CastEv(vtype/subst(sub, u), vtype/subst(sub, t), e)
    Unreachable(msg, t) -> Unreachable(msg, vtype/subst(sub, t))
    Call(f, ts, vs) -> Call(f, ts.map(fn(a) atype/subst(sub, a)), vs)
    Join(j, tvs, ps, e1, e2) -> Join(j, tvs, ps.map(fn((x, m, t)) (x, m, vtype/subst(sub, t))), e1, e2)
    JoinRec(t, ds, e) -> JoinRec(vtype/subst(sub, t), ds.map(fn(d) d(params = d.params.map(fn((x, m, t')) (x, m, vtype/subst(sub, t'))))), e)
    Jump(j, ts, vs) -> Jump(j, ts.map(fn(a) atype/subst(sub, a)), vs)
    LetCast(v, b, x, e) -> LetCast(v, atype/subst(sub, b), x, e)
    _ -> expr
  descend-e(fn(p) p, fn(v) subst-types-v(sub, v), fn(_, e) subst-types-e(sub, e), annotated)

pub fun subst-types-v(sub: sub, v: vval): div vval
  val annotated = match v
    Inj(i, t, w) -> Inj(i, vtype/subst(sub, t), w)
    Ptr(a, w) -> Ptr(atype/subst(sub, a), w)
    Pack(t, ts, w) -> Pack(vtype/subst(sub, t), ts.map(fn(a) atype/subst(sub, a)), w)
    TyApp(w, ts) -> TyApp(w, ts.map(fn(a) atype/subst(sub, a)))
    Context(b, w) -> Context(atype/subst(sub, b), w)
    Null(t) -> Null(vtype/subst(sub, t))
    NoReuse(n, c) -> NoReuse(n, c.map(fn(Contents(k, p, t)) Contents(k, p.map(fn(w) subst-types-v(sub, w)), vtype/subst(sub, t))))
    _ -> v
  descend-v(fn(a) subst-types-a(sub, a), fn(w) subst-types-v(sub, w), annotated)

pub fun subst-types-a(sub: sub, v: aval): div aval
  match v
    Lam(ps, r, e) -> Lam(ps.map(fn((x, m, t)) (x, m, vtype/subst(sub, t))), vtype/subst(sub, r), subst-types-e(sub, e))
    InjA(i, a, w) -> InjA(i, atype/subst(sub, a), subst-types-a(sub, w))
    Roll(a, w) -> Roll(atype/subst(sub, a), subst-types-a(sub, w))
    InjLazy(d, a, w) -> InjLazy(d, atype/subst(sub, a), subst-types-a(sub, w))
    OpenCon(c, ts, vs) -> OpenCon(c, ts.map(fn(a) atype/subst(sub, a)), vs.map(fn(w) subst-types-v(sub, w)))
    _ -> descend-a(fn(p) p, fn(b) subst-types-a(sub, b), fn(w) subst-types-v(sub, w), v)

pub fun var-of(v: vval): path
  match v
    Var(y) -> y
    _ -> impossible("compiler/lidar/passes/common/var-of: not a variable: " ++ unsafe-total { v.ppr })

// substitution of unboxed values (their free variables must not be bound in the scope).
// A substitution at a named operand must itself be a variable; use a let for other values.
pub fun replace-a(sub: map<path,vval>, v: aval): div aval
  subst-a(fn(x) value-at(sub, x), v)

pub fun replace-v(sub: map<path,vval>, v: vval): div vval
  subst-v(fn(x) value-at(sub, x), v)

pub fun replace-vtype(sub: map<path,vval>, t: vtype): div vtype
  subst-vtype(fn(x) value-at(sub, x), t)

pub fun replace-contents(sub: map<path,vval>, c: contents): div contents
  subst-contents(fn(x) value-at(sub, x), c)

pub fun replace-atype(sub: map<path,vval>, a: atype): div atype
  subst-atype(fn(x) value-at(sub, x), a)

pub fun replace-e(sub: map<path,vval>, expr: vexpr): div vexpr
  if sub.is-empty then expr else subst-e(fn(x) value-at(sub, x), expr)

// substitution by a function from variables to their values (binders shadow it)
//
// The substitution functions are `noinline`: they pass `subst` and `subst-expr` functions to
// each other, and specialization copies the group into every caller (measured at -O1: 148353
// lines of C for this module without it, 75107 with it).
pub alias subst = (path) -> div maybe<vval>

// the substitution without the binders of a scope
pub fun hide(xs: list<path>, sub: subst): subst
  fn(x) if xs.any(fn(y) x.within(y)) then Nothing else sub(x)

// Substitution's expression callback allows a pass to fuse its own rewrites
// with the traversal, rather than traversing a continuation again per alias.
pub alias subst-expr = (scope, subst, vexpr) -> div vexpr

pub noinline fun subst-a(sub: subst, v: aval): div aval
  subst-a-with(fn(p) p, subst-e-in, scope-for(sub, fv-a(v)), sub, v)

pub noinline fun subst-a-with(rename-root: (path) -> path, recur: subst-expr, scope: scope, sub: subst, v: aval): div aval
  fun go-a(b: aval): div aval
    subst-a-with(rename-root, recur, scope, sub, b)
  fun go-v(w: vval): div vval
    subst-v-with(rename-root, recur, scope, sub, w)
  match v
    Lam(ps, r, e) ->
      val xs = ps.map(fn((x, _, _)) x)
      val ys = xs.map(rename-root)
      val sub' = bind-sub(zip(xs, ys), sub)
      // only the captures are in scope in the body (`[lam]`)
      val keep = scope-for(sub', fv-e(e))
      val captures = scope.filter(fn(k, _) keep.contains-key(k))
      Lam(zip(ys, ps).map(fn((y, (_, m, t))) (y, m, subst-vtype(sub', t))),
          subst-vtype(sub', r), recur(scope-of(ys).union(captures), sub', e))
    InjA(i, a, w) -> InjA(i, subst-atype(sub, a), go-a(w))
    Roll(a, w) -> Roll(subst-atype(sub, a), go-a(w))
    InjLazy(d, a, w) -> InjLazy(d, subst-atype(sub, a), go-a(w))
    OpenCon(c, ts, vs) -> OpenCon(c, ts.map(fn(a) subst-atype(sub, a)), vs.map(go-v))
    _ -> descend-a(fn(p) subst-name(sub, p), go-a, go-v, v)

pub noinline fun subst-v(sub: subst, v: vval): div vval
  subst-v-with(fn(p) p, subst-e-in, scope-for(sub, fv-v(v)), sub, v)

pub noinline fun subst-v-with(rename-root: (path) -> path, recur: subst-expr, scope: scope, sub: subst, v: vval): div vval
  fun go-a(b: aval): div aval
    subst-a-with(rename-root, recur, scope, sub, b)
  fun go-v(w: vval): div vval
    subst-v-with(rename-root, recur, scope, sub, w)
  match v
    Var(x) -> sub(x).default(v)
    Inj(i, t, w) -> Inj(i, subst-vtype(sub, t), go-v(w))
    Ptr(a, w) -> Ptr(subst-atype(sub, a), go-a(w))
    Pack(t, ts, w) -> Pack(subst-vtype(sub, t), ts.map(fn(a) subst-atype(sub, a)), go-v(w))
    TyApp(w, ts) -> TyApp(go-v(w), ts.map(fn(a) subst-atype(sub, a)))
    Context(b, w) -> Context(subst-atype(sub, b), go-v(w))
    Null(t) -> Null(subst-vtype(sub, t))
    NoReuse(n, p) -> NoReuse(n, p.map(fn(c) subst-contents(sub, c)))
    _ -> descend-v(go-a, go-v, v)

pub noinline fun subst-vtype(sub: subst, t: vtype): div vtype
  traverse-reuse-contents(fn(p) p.map(fn(c) subst-contents(sub, c)), t)

pub noinline fun subst-contents(sub: subst, Contents(k, p, t): contents): div contents
  Contents(k, p.map(fn(w) subst-v(sub, w)), subst-vtype(sub, t))

pub noinline fun subst-atype(sub: subst, a: atype): div atype
  match subst-vtype(sub, VPtr(a))
    VPtr(b) -> b
    _ -> a

pub noinline fun subst-name(sub: subst, x: path): div path
  match sub(x)
    Just(v) -> var-of(v)
    Nothing -> x

// The variables in scope, and (for a residual boxed sum) its excluded tags.
// Keep this information lexical: the same path can be bound in separate branches.
pub alias scope = map<path, maybe<list<int>>>

pub fun scope-of(xs: list<path>): scope
  map/from-list(xs.map(fn(x) (x, Nothing)))

pub fun def-scope(d: def): scope
  match d
    DefFun(_, _, ps) -> scope-of(ps.map(fn((x, _, _)) x))
    DefVal -> map/empty()

// the scope of a subexpression of `expr` that binds `xs`
pub fun bind-scope(expr: vexpr, xs: list<path>, scope: scope): scope
  fun rest(x: path): maybe<list<int>>
    match expr
      CaseA(z, as1) | x == child(z, SRest) -> Just(as1.map(fn((i, _, _)) i))
      _ -> Nothing
  map/from-list(xs.map(fn(x) (x, rest(x)))).union(scope)

// the alternatives of a destructuring form, with the steps of their binders
pub fun alts-of(expr: vexpr): list<(list<(path,list<step>)>, vexpr)>
  var acc := []
  descend-b(fn(p) p, fn(v) v, fn(bs, e) { acc := Cons((bs, e), acc); (bs.map(fst), e) }, expr)
  acc.reverse

// Reuse an already established alternative. A residual sum also needs the same tags.
pub fun known-alt(scope: scope, expr: vexpr): maybe<int>
  match scrut-var(expr)
    Nothing -> Nothing
    Just(z) ->
      val indices = match expr
                      CaseA(_, as1) -> as1.map(fn((i, _, _)) i)
                      _ -> []
      fun ok(bs: list<(path,list<step>)>): bool
        val ss = bs.map(snd)
        !bs.is-nil && ss.all(fn(s) !s.is-nil) && ss.all(fn(s) scope.contains-key(s.foldl(z, child)))
          && (!ss.any(fn(s) match s { [SRest] -> True; _ -> False })
              || (match scope.lookup(child(z, SRest)) { Just(Just(is)) -> is == indices; _ -> False }))
      alts-of(expr).map-indexed(fn(i, (bs, _)) (i, bs)).find-maybe(fn((i, bs)) if ok(bs) then Just(i) else Nothing)

// Reuse children already in scope while constructing a destructuring form.
pub fun reuse-children(scope: scope, expr: vexpr): vexpr
  match known-alt(scope, expr)
    Just(i) -> match alts-of(expr).drop(i)
      Cons((_, e), _) -> e
      Nil -> expr
    Nothing -> expr

// Retarget a newly constructed destructuring and its continuation. Existing root
// binders (including those of non-variable scrutinees) keep their identity.
pub fun name-children(expr: vexpr): div vexpr
  val z = scrut-var(expr)
  fun branch(bs: list<(path,list<step>)>, e: vexpr): div (list<path>, vexpr)
    val xs = bs.map(fn((x, step)) path-of(z, step).default(x))
    val ren = map/from-list(zip(bs, xs).filter(fn(((x, _), y)) x != y).map(fn(((x, _), y)) (x, y)))
    (xs, rename-e(ren, e))
  descend-b(fn(p) p, fn(v) v, branch, expr)

pub noinline fun subst-e(sub: subst, expr: vexpr): div vexpr
  subst-e-in(scope-for(sub, fv-e(expr)), sub, expr)

pub noinline fun scope-for(sub: subst, xs: set<path>): div scope
  scope-of(unions(xs.list.map(fn(x) match sub(x) { Just(v) -> fv-v(v); Nothing -> set/empty().add(x) })).list)

// Substitution rebuilds destructuring binders along with their scrutinee. This
// preserves path names while doing the substitution's existing traversal; it is
// not a subsequent normalization pass. Descriptions use the same substitution.
pub noinline fun subst-e-in(scope: scope, sub: subst, expr: vexpr): div vexpr
  subst-step-with(fn(p) p, subst-e-in, scope, sub, expr)

// One expression layer, including value annotations and the scopes of lambdas.
pub noinline fun subst-step(recur: subst-expr, scope: scope, sub: subst, expr: vexpr): div vexpr
  subst-step-with(fn(p) p, recur, scope, sub, expr)

// A copy also gives each root binder a new name. Canonical children and all
// description annotations follow the same substitution as ordinary operands.
pub noinline fun subst-step-with(rename-root: (path) -> path, recur: subst-expr, scope: scope, sub: subst, expr: vexpr): div vexpr
  fun subst-params(ps: list<(path,mode,vtype)>): div list<(path,mode,vtype)>
    val sub' = hide(ps.map(fn((x, _, _)) x), sub)
    ps.map(fn((x, m, t)) (x, m, subst-vtype(sub', t)))
  val annotated = match expr
    Let(x, t, e1, e2) -> Let(x, subst-vtype(sub, t), e1, e2)
    LetGlob(x, g, ts, e) -> LetGlob(x, g, ts.map(fn(a) subst-atype(sub, a)), e)
    CastEv(u, t, e) -> CastEv(subst-vtype(sub, u), subst-vtype(sub, t), e)
    Unreachable(msg, t) -> Unreachable(msg, subst-vtype(sub, t))
    Call(f, ts, vs) -> Call(f, ts.map(fn(a) subst-atype(sub, a)), vs)
    Jump(j, ts, vs) -> Jump(j, ts.map(fn(a) subst-atype(sub, a)), vs)
    LetCast(v, b, x, e) -> LetCast(v, subst-atype(sub, b), x, e)
    Join(j, tvs, ps, e1, e2) -> Join(j, tvs, subst-params(ps), e1, e2)
    JoinRec(t, ds, e) -> JoinRec(subst-vtype(sub, t), ds.map(fn(d) d(params = subst-params(d.params))), e)
    _ -> expr
  val operands = descend-b(fn(p) subst-name(sub, p), fn(v) subst-v-with(rename-root, recur, scope, sub, v),
                           fn(bs, e) (bs.map(fst), e), annotated)
  val z = scrut-var(operands)
  fun name-binders(bs: list<(path,list<step>)>): list<(path,path)>
    bs.map(fn((x, step)) (x, path-of(z, step).default(rename-root(x))))
  fun under(bs: list<(path,path)>): subst
    bind-sub(bs, sub)
  val alts = alts-of(operands)
  val named-operands = descend-b(fn(p) p, fn(v) v, fn(bs, e) (name-binders(bs).map(snd), e), operands)
  val chosen = match known-alt(scope, named-operands)
                 Just(i) -> match alts.drop(i)
                   Cons((bs, e), _) -> Just((name-binders(bs), e))
                   Nil -> Nothing
                 Nothing -> Nothing
  fun branch(bs: list<(path,list<step>)>, e: vexpr): div (list<path>, vexpr)
    val pairs = name-binders(bs)
    val xs = pairs.map(snd)
    (xs, recur(bind-scope(operands, xs, scope), under(pairs), e))
  match chosen
    Just((bs, e)) -> recur(scope, under(bs), e)
    Nothing -> descend-b(fn(p) p, fn(v) v, branch, operands)

// Extend a substitution with the (possibly renamed) binders of a scope.
pub noinline fun bind-sub(bs: list<(path,path)>, sub: subst): subst
  fn(p)
    match bs.filter(fn((x, _)) p.within(x))
      Cons((x, y), _) -> project(Var(y), steps-from(x, p))
      Nil -> sub(p)

// Copy an expression without duplicating its root binders. Free variables keep
// their identities; descriptions of bound variables are renamed even out of scope.
pub fun clone-e(fresh: () -> <div|e> path, expr: vexpr): <div|e> vexpr
  val xs = set/from-list(binders-e(expr).filter(fn(Path(_, ss)) ss.is-nil)).list
  val ys = xs.map(fn(_) fresh())
  if xs.is-nil then expr
  else
    val ren = map/from-list(zip(xs, ys))
    fun rename-root(x: path): path
      ren.lookup(x).default(x)
    val vals = ren.map(fn(y) Var(y))
    val sub: subst = fn(x) value-at(vals, x)
    fun go(scope: scope, s: subst, e: vexpr): div vexpr
      subst-step-with(rename-root, go, scope, s, e)
    go(scope-for(sub, fv-e(expr)), sub, expr)

// renaming includes boxed operands as well as unboxed variables
pub fun rename-a(ren: map<path,path>, v: aval): div aval
  replace-a(ren.map(fn(y) Var(y)), v)

pub fun rename-v(ren: map<path,path>, v: vval): div vval
  replace-v(ren.map(fn(y) Var(y)), v)

pub fun rename-e(ren: map<path,path>, e: vexpr): div vexpr
  replace-e(ren.map(fn(y) Var(y)), e)

// rename a variable and its descendants, also where they are bound
pub fun rename-path(x: path, y: path, e: vexpr): div vexpr
  rename-e(map/empty().set(x, y), e)

pub fun map-lams(f: (list<(path,mode,vtype)>, vtype, vexpr) -> div vexpr, v: vval): div vval
  lams-v(f, v)

pub fun map-all(fe: (list<path>, vexpr) -> div vexpr, e: vexpr): div vexpr
  descend-all(fe, e)

// replace the subexpressions of an expression, in the order of `descend-e`
pub fun with-subexprs(expr: vexpr, es: list<vexpr>): vexpr
  var rest := es
  fun next(_xs: list<path>, _e: vexpr)
    match rest
      Cons(e, more) -> { rest := more; e }
      Nil -> impossible("compiler/lidar/passes/common/with-subexprs: too few subexpressions")
  descend-e(fn(p) p, fn(v) v, next, expr)

// The context of each subexpression of an expression (in the order of `descend-e`), as in its
// typing rule.
pub fun sub-gammas(env: env, g: gamma, expr: vexpr): <div,qfail> list<gamma>
  fun alt-gammas(as1: list<(list<path>,vexpr)>, t: ty): <div,qfail> list<gamma>
    val tss = alt-types(env, t, expr)
    zip(as1, tss).map(fn(((xs, _), ts)) bind-all(zip(xs, ts), g))
  match destruct-a-of(expr)
    Just(ds) -> alt-gammas(ds.alts, infer-var(g, ds.scrut))
    Nothing -> match destruct-v-of(expr)
      Just(ds) -> alt-gammas(ds.alts, V(infer-v(env, g, ds.scrut)))
      Nothing -> match expr
        Let(x, t) -> [g, g.set(x, V(t))]
        LetGlob(x, y, ts) -> [g.set(x, V(glob-type(env, y, ts)))]
        IfYielding(_, (k3, _), (k2, _)) -> [g.set(k3, V(VToken)), g.set(k2, V(VToken))]
        Total(k) -> [g.set(k, V(VToken))]
        Gen -> [g.filter(fn(_, t) !token-ty(t))]
        Join(_, _, ps) -> [bind-all(ps.map(fn((x, _, t)) (x, V(t))), g), g]
        JoinRec(_, ds) -> ds.map(fn(d) bind-all(d.params.map(fn((x, _, t)) (x, V(t))), g)) ++ [g]
        Dup -> [g]
        IsUnique(x) -> [unique-gamma(g, x), g]
        IfFull(r) ->
          val t = infer-v(env, g, Var(r))
          match t
            VReuse(_, n, p) -> [g.set(r, V(VReuse(Full, n, p))), g.remove(r)]
            _ -> q-fail("test of a non-credit: " ++ t.ppr)
        UnboxRu(z) -> [unbox-ru-gamma(g, z)]
        CopyRu(z, r) -> [copy-ru-gamma(g, z, r)]
        AllocRu(z, r) -> [alloc-ru-gamma(g, z, r)]
        Lock(z) -> [lock-gamma(g, z)]
        _ -> expr.subexprs.map(fn(_) g)

// the context of the body of a definition
pub fun def-gamma(d: def): gamma
  match d
    DefFun(_, _, ps) -> map/from-list(ps.map(fn((x, _, t)) (x, V(t))))
    DefVal -> map/empty()

// One layer of a traversal that keeps the context: the operands, then each subexpression
// under its context.
pub fun descend-typed(env: env, g: gamma, fv: (vval) -> <div,qfail|e> vval, fe: (gamma, vexpr) -> <div,qfail|e> vexpr, expr: vexpr): <div,qfail|e> vexpr
  val gs = sub-gammas(env, g, expr)
  val expr' = descend-e(fn(p) p, fv, fn(_, e) e, expr)
  with-subexprs(expr', zip(gs, expr'.subexprs).map(fn((g', e)) fe(g', e)))

// the lambdas in a value, with their bodies under their contexts
pub fun lams-typed(g: gamma, fe: (gamma, vexpr) -> <div|e> vexpr, v: vval): <div|e> vval
  lams-v(fn(ps, _, e) fe(lam-gamma(ps, e, g), e), v)

// `descend-typed` for a pass that keeps the context in its environment, also into lambdas
pub fun typed-children(f: (vexpr) -> <m-reader<(env,gamma)>,div,qfail|e> vexpr, expr: vexpr): <m-reader<(env,gamma)>,div,qfail|e> vexpr
  val (env, g) = ask()
  fun under(g': gamma, e: vexpr)
    local(fn(_) (env, g'), fn() f(e))
  descend-typed(env, g, fn(v) lams-typed(g, under, v), under, expr)

// the variables that the `[let-glob]`s of an expression bind, also in its lambdas
pub fun let-globs(expr: vexpr): div set<path>
  var acc := match expr
               LetGlob(x) -> set/empty().add(x)
               _ -> set/empty()
  descend-all(fn(_, e) { acc := acc.union(let-globs(e)); e }, expr)
  acc

// whether a variable is one of a set or below one
pub fun below-any(xs: set<path>, y: path): bool
  Cons(y, prefixes(y)).any(fn(p) xs.member(p))

// the variables on the path to a variable, from its root
pub fun prefixes(Path(x, ss): path): list<path>
  list(0, ss.length - 1).map(fn(k) Path(x, ss.take(k)))

// the type variables that are not bound
pub fun outside(bound: set<tvar>, tvs: list<tvar>): list<tvar>
  tvs.filter(fn(v) !bound.member(v))

// the type variables that the annotations mention and that are not bound, by the given ones or
// inside (by `gen`, `unpack` and join points), with repetitions
pub fun tvars-e(bound: set<tvar>, expr: vexpr): div list<tvar>
  fun with-bound(tvs: list<tvar>): set<tvar>
    bound.union(set/from-list(tvs))
  fun join-def(tvs: list<tvar>, ps: list<(path,mode,vtype)>, e1: vexpr): div list<tvar>
    outside(with-bound(tvs), ps.flatmap(fn((_, _, t)) t.ftv)) ++ tvars-e(with-bound(tvs), e1)
  match expr
    Unpack(v, tvs, _, e) -> tvars-v(bound, v) ++ tvars-e(with-bound(tvs), e)
    Gen(tvs, e) -> tvars-e(with-bound(tvs), e)
    Join(_, tvs, ps, e1, e2) -> join-def(tvs, ps, e1) ++ tvars-e(bound, e2)
    JoinRec(t, ds, e) -> outside(bound, t.ftv) ++ ds.flatmap(fn(JoinDef(_, tvs, ps, e1)) join-def(tvs, ps, e1)) ++ tvars-e(bound, e)
    _ ->
      val annotations = match expr
        Let(_, t) -> t.ftv
        LetGlob(_, _, ts) -> ts.flatmap(fn(a) a.ftv)
        CastEv(u, t) -> u.ftv ++ t.ftv
        Unreachable(_, t) -> t.ftv
        Call(_, ts) -> ts.flatmap(fn(a) a.ftv)
        Jump(_, ts) -> ts.flatmap(fn(a) a.ftv)
        LetCast(_, b) -> b.ftv
        _ -> []
      var acc := []
      descend-e(fn(p) p, fn(v) { acc := acc ++ tvars-v(bound, v); v }, fn(_, e) { acc := acc ++ tvars-e(bound, e); e }, expr)
      outside(bound, annotations) ++ acc

pub fun tvars-v(bound: set<tvar>, v: vval): div list<tvar>
  val annotations = match v
    Inj(_, t) -> t.ftv
    Ptr(a) -> a.ftv
    Pack(t, ts) -> t.ftv ++ ts.flatmap(fn(a) a.ftv)
    TyApp(_, ts) -> ts.flatmap(fn(a) a.ftv)
    Context(b) -> b.ftv
    Null(t) -> t.ftv
    NoReuse(_, c) -> match c
      Just(Contents(_, p, t)) -> p.map(fn(w) tvars-v(bound, w)).default([]) ++ t.ftv
      Nothing -> []
    _ -> []
  var acc := []
  descend-v(fn(a) { acc := acc ++ tvars-a(bound, a); a }, fn(w) { acc := acc ++ tvars-v(bound, w); w }, v)
  outside(bound, annotations) ++ acc

pub fun tvars-a(bound: set<tvar>, v: aval): div list<tvar>
  match v
    Lam(ps, r, e) -> outside(bound, ps.flatmap(fn((_, _, t)) t.ftv) ++ r.ftv) ++ tvars-e(bound, e)
    _ ->
      val annotations = match v
        InjA(_, a) -> a.ftv
        Roll(a) -> a.ftv
        OpenCon(_, ts) -> ts.flatmap(fn(a) a.ftv)
        _ -> []
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ tvars-a(bound, b); b }, fn(w) { acc := acc ++ tvars-v(bound, w); w }, v)
      outside(bound, annotations) ++ acc

//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Establish path names at the Core-to-typed-IR boundary, right after elaboration.

  The binder of a destructuring of a variable `z` becomes `z` followed by the step of the
  destructuring form (`descend-b`), so that its name says where it comes from. Every other
  binder is a root, and a root name is bound only once in a definition: a root that is bound
  again gets a fresh name. The intervening passes preserve these invariants; their
  output is checked directly, without repairing its binders.

  A path denotes one value, so it is bound at most once in a scope (`check-types`): a destructuring
  of a variable whose binders in one of its alternatives are already in scope is that
  alternative. A cast of a variable `z` while `z.cast` is in scope casts `z.cast` instead,
  since that binder may have another type. The default alternative of `[case-a]` is only that if the default binder in
  scope comes from a `[case-a]` with the same alternatives, since its type depends on them.

  The names in a description need not be in scope (see `Contents`). A name out of scope is
  renamed like its first binder in the definition, so the pass runs twice: once to find the
  new names of the binders and once to rename. All binders of a name in a description are
  aliases (`Linear`), but their paths may differ.
*/
module compiler/lidar/passes/paths

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/passes/common

// the new names of the variables in scope, and the new names in scope (also of variables whose
// name an inner binder shadows)
struct ren
  names: map<path,path>
  scope: set<path>

// bind variables to new names
fun bind-ren(bs: list<(path,path)>, Ren(names, scope): ren): ren
  Ren(map/from-list(bs).union(names), set/from-list(bs.map(snd)).union(scope))

val no-ren = Ren(map/empty(), set/empty())

// `used`: the root names bound so far; `bound`: each binder with its new name, newest first;
// `rests`: the alternatives of the `[case-a]` that last bound each default binder
struct rs
  uniq: int
  used: set<name>
  bound: list<(path,path)>
  rests: map<path,list<int>>

// `State RS`
effect rs-state
  fun get-rs(): rs
  fun put-rs(st: rs): ()

alias rn = <rs-state,div>

// the new names of the first binders of the variables of the definition (for descriptions)
alias global = map<path,path>

pub fun paths-program(prog: program): div program
  prog(defs = prog.defs.map(paths-def))

fun paths-def(d: def): div def
  fun run(global: global): div (def, rs)
    var st := Rs(0, set/empty(), [], map/empty())
    val d' = handle({ ren-def(global, d) })
      fun get-rs() st
      fun put-rs(s) st := s
    (d', st)
  val (_, st) = run(map/empty())
  run(map/from-list(st.bound.reverse)).fst   // the oldest binder wins

fun ren-def(global: global, d: def): rn def
  match d
    DefFun(f, tvs, args, q, res, body, inl, pa) ->
      val xs = args.map(fn((x, _, _)) bind-root(x))
      val ren = bind-ren(zip(args.map(fn((x, _, _)) x), xs), no-ren)
      val sub = described(global, ren)
      val body' = ren-e(global, ren, body)
      DefFun(f, tvs, zip(xs, args).map(fn((x', (_, m, t))) (x', m, replace-vtype(sub, t))), q, replace-vtype(sub, res), body', inl, pa)
    DefVal(x, tvs, ini, t, body) ->
      val t' = replace-vtype(described(global, no-ren), t)
      DefVal(x, tvs, ini, t', ren-e(global, no-ren, body))

// the substitution for descriptions: the variables in scope, and the others by their binders
fun described(global: global, ren: ren): map<path,vval>
  ren.names.union(global).map(fn(x) Var(x))

fun look(ren: ren, x: path): path
  ren.names.lookup(x).default(x)

fun record(x: path, x': path): rn path
  val st = get-rs()
  put-rs(st(bound = Cons((x, x'), st.bound)))
  x'

// a root keeps its name unless it is already bound
fun bind-root(x: path): rn path
  fun use-name(n: name): rn path
    val st = get-rs()
    put-rs(st(used = st.used.add(n)))
    record(x, root(n))
  fun fresh(): rn name
    val st = get-rs()
    val n = new-hidden-name("path" ++ st.uniq.show)
    put-rs(st(uniq = st.uniq + 1))
    if st.used.member(n) then fresh() else n
  val used = get-rs().used
  match x
    Path(n, Nil) | !used.member(n) -> use-name(n)
    _ -> use-name(fresh())

fun ren-e(global: global, ren: ren, expr: vexpr): rn vexpr
  val in-scope = ren.scope
  val sub = described(global, ren)
  val scrut = scrut-var(expr).map(fn(z) look(ren, z))
  val indices = match expr
    CaseA(_, alts) -> alts.map(fn((i, _, _)) i)
    _ -> []
  // a cast of `z` while `z.cast` is in scope (at another type, perhaps) casts that cast
  fun last-cast(z: path): div path
    if in-scope.member(child(z, SCast)) then last-cast(child(z, SCast)) else z
  // an alternative whose binders are in scope
  fun known(rests: map<path,list<int>>): maybe<(list<(path,path)>, vexpr)>
    match scrut
      Nothing -> Nothing
      Just(z) ->
        var alts := []
        descend-b(fn(p) p, fn(v) v, fn(bs, e) { alts := Cons((bs, e), alts); (bs.map(fst), e) }, expr)
        fun candidate(alt: (list<(path,list<step>)>, vexpr)): maybe<(list<(path,path)>, vexpr)>
          val (bs, e) = alt
          val ss = bs.map(snd)
          val ps = ss.map(fn(s) s.foldl(z, child))
          val rest-ok = !ss.any(fn(s) s == [SRest]) || (match rests.lookup(child(z, SRest)) { Just(is) -> is == indices; Nothing -> False })
          if !bs.is-nil && ss.all(fn(s) !s.is-nil) && rest-ok && ps.all(fn(p) in-scope.member(p))
            then Just((zip(bs.map(fst), ps), e)) else Nothing
        alts.reverse.find-maybe(candidate)
  fun bind((x, s): (path, list<step>)): rn path
    match path-of(scrut, s)
      Just(x') ->
        if s == [SRest] then
          val st = get-rs()
          put-rs(st(rests = st.rests.set(x', indices)))
        record(x, x')
      Nothing -> bind-root(x)
  fun alt(bs: list<(path,list<step>)>, e: vexpr): rn (list<path>, vexpr)
    val xs = bs.map(bind)
    val e' = ren-e(global, bind-ren(zip(bs.map(fst), xs), ren), e)
    (xs, e')
  fun ann-params(ps: list<(path,mode,vtype)>): div list<(path,mode,vtype)>
    ps.map(fn((x, m, t)) (x, m, replace-vtype(sub, t)))
  val annotated = match expr
    Let(x, t, e1, e2) -> Let(x, replace-vtype(sub, t), e1, e2)
    LetGlob(x, g, ts, e) -> LetGlob(x, g, ts.map(fn(a) replace-atype(sub, a)), e)
    CastEv(u, t, e) -> CastEv(replace-vtype(sub, u), replace-vtype(sub, t), e)
    Unreachable(msg, t) -> Unreachable(msg, replace-vtype(sub, t))
    Call(f, ts, vs) -> Call(f, ts.map(fn(a) replace-atype(sub, a)), vs)
    Join(j, tvs, ps, e1, e2) -> Join(j, tvs, ann-params(ps), e1, e2)
    JoinRec(t, ds, e) -> JoinRec(replace-vtype(sub, t), ds.map(fn(jd) jd(params = ann-params(jd.params))), e)
    Jump(j, ts, vs) -> Jump(j, ts.map(fn(a) replace-atype(sub, a)), vs)
    LetCast(v, b, x, e) -> LetCast(v, replace-atype(sub, b), x, e)   // of a value that is not a variable
    _ -> expr
  match expr
    LetCast(Var(z), b, x, e) ->
      val z' = last-cast(look(ren, z))
      val x' = record(x, child(z', SCast))
      LetCast(Var(z'), replace-atype(sub, b), x', ren-e(global, bind-ren([(x, x')], ren), e))
    _ -> match known(get-rs().rests)
      Just((bs, e)) ->
        bs.foreach(fn((x, x')) { record(x, x'); () })
        ren-e(global, bind-ren(bs, ren), e)
      Nothing -> descend-b(fn(p) look(ren, p), fn(v) ren-v(global, ren, v), alt, annotated)

fun ren-v(global: global, ren: ren, v: vval): rn vval
  val sub = described(global, ren)
  match v
    Var(x) -> Var(look(ren, x))
    Inj(i, t, w) -> { val t' = replace-vtype(sub, t); Inj(i, t', ren-v(global, ren, w)) }
    Ptr(a, w) -> { val a' = replace-atype(sub, a); Ptr(a', ren-a(global, ren, w)) }
    Pack(t, ts, w) -> { val t' = replace-vtype(sub, t); val ts' = ts.map(fn(a) replace-atype(sub, a)); Pack(t', ts', ren-v(global, ren, w)) }
    TyApp(w, ts) -> { val w' = ren-v(global, ren, w); TyApp(w', ts.map(fn(a) replace-atype(sub, a))) }
    Context(b, w) -> { val b' = replace-atype(sub, b); Context(b', ren-v(global, ren, w)) }
    NoReuse(n, p) -> NoReuse(n, p.map(fn(c) replace-contents(sub, c)))
    _ -> descend-v(fn(a) ren-a(global, ren, a), fn(w) ren-v(global, ren, w), v)

fun ren-a(global: global, ren: ren, v: aval): rn aval
  match v
    Lam(ps, res, e) ->
      val xs = ps.map(fn((x, _, _)) bind-root(x))
      val ren' = bind-ren(zip(ps.map(fn((x, _, _)) x), xs), ren)
      val sub = described(global, ren')
      val ps' = zip(xs, ps).map(fn((x', (_, m, t))) (x', m, replace-vtype(sub, t)))
      val res' = replace-vtype(sub, res)
      Lam(ps', res', ren-e(global, ren', e))
    InjA(i, a, w) -> { val a' = replace-atype(described(global, ren), a); InjA(i, a', ren-a(global, ren, w)) }
    Roll(a, w) -> { val a' = replace-atype(described(global, ren), a); Roll(a', ren-a(global, ren, w)) }
    OpenCon(c, ts, vs) -> { val ts' = ts.map(fn(a) replace-atype(described(global, ren), a)); OpenCon(c, ts', vs.map(fn(w) ren-v(global, ren, w))) }
    _ -> descend-a(fn(p) look(ren, p), fn(b) ren-a(global, ren, b), fn(w) ren-v(global, ren, w), v)

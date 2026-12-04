//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Annotating values and expressions with their types, by bidirectional typing.

  The printer omits the type annotations of injections, rolls, pointers, packs, contexts,
  `null` and `unreachable`, as they follow from where they occur. This pass fills them in
  from the signatures and datatypes of the program: an expression is checked against its type,
  a value against the type that its position expects, and the type of a value is synthesized
  where nothing is expected (the scrutinee of a destructuring).

  The pass does not check the program (`check-types` does). An annotation that does not follow
  is left as it is, with a message: for example, without the definition of an imported datatype
  its body is unknown, and so are the types of the binders of an `[unroll]` of its values.

  Upstream's `Writer [String]` is the `ann-msg` effect. A synthesized type comes with the
  annotation of the value as a thunk, which upstream gets from laziness: the annotation runs
  only where the type is used.
*/
module compiler/lidar/annotate

import std/data/map
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/pretty

// the environment, the types of the variables, and the type parameters and parameter types of
// the join points (upstream's `Ctx`; a type named `ctx` prints into the interface as `(^ ctx : ctx)`, which does not read back)
struct ann-ctx
  env: env
  gamma: gamma
  joins: name-map<(list<tvar>, list<vtype>)>

// a message for each annotation that does not follow
effect ann-msg
  fun tell(msg: string): ()

alias an = <ann-msg,div>

// the annotated program, and the messages of each definition
pub fun annotate-program(prog: program): div (program, list<(name, list<string>)>)
  val env = env-of(prog)
  val results = prog.defs.map(fn(d) collect-msgs({ ann-def(env, d) }))
  (prog(defs = results.map(fst)), zip(prog.defs, results).flatmap(fn((d, (_, msgs))) if msgs.is-nil then [] else [(d.name, msgs)]))

fun collect-msgs(action: () -> an a): div (a, list<string>)
  var msgs := []
  val x = handle(action)
    fun tell(msg) msgs := Cons(msg, msgs)
  (x, msgs.reverse)

fun ann-def(env: env, d: def): an def
  val c0 = AnnCtx(env, map/empty(), map/empty())
  match d
    DefFun(f, tvs, ps, q, r, e, inl, pa) ->
      val ps' = ann-params(c0, ps)
      val e' = ann-e(bind-vars(ps'.map(fn((x, _, t)) (x, V(t))), c0), e, r)
      DefFun(f, tvs, ps', q, r, e', inl, pa)
    DefVal(x, tvs, ini, t, e) -> DefVal(x, tvs, ini, t, ann-e(c0, e, t))

fun bind-vars(bs: list<(path, ty)>, c: ann-ctx): ann-ctx
  c(gamma = bind-all(bs, c.gamma))

fun unknown(msg: string, x: a): an a
  tell(msg)
  x

fun ann-params(c: ann-ctx, ps: list<(path,mode,vtype)>): an list<(path,mode,vtype)>
  ps.map(fn((x, m, t)) (x, m, ann-ty(c, t)))

// the values in the descriptions of the credits in a type
fun ann-ty(c: ann-ctx, t: vtype): an vtype
  traverse-reuse-contents(fn(mp) mp.map(fn(p) ann-contents(c, p)), t)

fun ann-contents(c: ann-ctx, p: contents): an contents
  match p
    Contents(k, v, t) -> Contents(k, v.map(fn(w) check-v(c, w, t)), t)

// an upstream `Either String` result: the value, or the message
fun either-q(action: () -> <div,qfail> a): div either<string, a>
  run-q(action)

//--------------------------------------------------------------------------
// Expressions
//--------------------------------------------------------------------------

// an expression checked against its type
fun ann-e(c: ann-ctx, expr: vexpr, w: vtype): an vexpr
  val env = c.env
  val gamma = c.gamma
  fun within(q: either<string, gamma>, e: vexpr): an vexpr
    match q
      Right(g) -> ann-e(c(gamma = g), e, w)
      Left(err) -> { tell(err); ann-e(c, e, w) }
  // a cell, or a pointer (`[memoize-ptr]`)
  fun target(t: vtype): maybe<atype>
    match t
      VCell(_, a) -> Just(a)
      VPtr(a) -> Just(a)
      _ -> Nothing
  match destruct-a-of(expr)
    Just(ds) -> (ds.build)(ds.scrut, ann-alts(c, expr, gamma.lookup(ds.scrut), ds.alts, w))
    Nothing -> match destruct-v-of(expr)
      Just(ds) -> match synth-v(c, ds.scrut)
        Just((t, mv)) ->
          val v' = mv()
          (ds.build)(v', ann-alts(c, expr, Just(V(t)), ds.alts, w))
        Nothing -> (ds.build)(ds.scrut, ann-alts(c, expr, Nothing, ds.alts, w))
      Nothing -> match expr
        Ret(v) -> Ret(check-v(c, v, w))
        Let(x, t, e1, e2) ->
          val t' = ann-ty(c, t)
          val e1' = ann-e(c, e1, t')
          Let(x, t', e1', ann-e(bind-vars([(x, V(t'))], c), e2, w))
        LetGlob(x, g, ts, e) -> LetGlob(x, g, ts, within(either-q({ gamma.set(x, V(glob-type(env, g, ts))) }), e))
        IfYielding(v, (k3, e3), (k2, e2)) ->
          val v' = check-v(c, v, VToken)
          val e3' = ann-e(bind-vars([(k3, V(VToken))], c), e3, w)
          IfYielding(v', (k3, e3'), (k2, ann-e(bind-vars([(k2, V(VToken))], c), e2, w)))
        Unreachable(msg, _) -> Unreachable(msg, w)
        CastEv(u, t, e) ->
          val u' = ann-ty(c, u)
          val t' = ann-ty(c, t)
          CastEv(u', t', ann-e(c, e, u'))
        Total(k, e) -> Total(k, ann-e(bind-vars([(k, V(VToken))], c), e, with-token(w)))
        Call(f, ts, vs) -> match either-q({ fun-sig(env, f, ts) })
          Right((ps, _)) | ps.length == vs.length -> Call(f, ts, zip(vs, ps).map(fn((v, p)) check-v(c, v, p)))
          _ -> { tell("unknown function " ++ f.show); Call(f, ts, vs.map(fn(v) synth-or-keep(c, v))) }
        App(f, vs) -> match gamma.lookup(f)
          Just(A(AFun(ps, _))) | ps.length == vs.length -> App(f, zip(vs, ps).map(fn((v, (_, p))) check-v(c, v, p)))
          _ -> { tell("application of " ++ f.show ++ " of an unknown type"); App(f, vs.map(fn(v) synth-or-keep(c, v))) }
        Jump(j, ts, vs) -> match c.joins.lookup(j)
          Just((tvs, ps)) | tvs.length == ts.length && ps.length == vs.length
            -> Jump(j, ts, zip(vs, ps).map(fn((v, p)) check-v(c, v, vtype/inst(tvs, ts, p))))
          _ -> { tell("jump to an unknown join point " ++ j.show); Jump(j, ts, vs.map(fn(v) synth-or-keep(c, v))) }
        CaseLit(v, alts, def) ->
          val v' = synth-or-keep(c, v)
          val alts' = alts.map(fn((l, e)) (l, ann-e(c, e, w)))
          CaseLit(v', alts', ann-e(c, def, w))
        Gen(tvs, e) -> match w
          VPtr(AForall(bs, a)) | bs.length == tvs.length -> Gen(tvs, ann-e(c, e, VPtr(atype/inst(bs, tvs.map(AVar), a))))
          _ -> unknown("generalization at " ++ w.ppr, expr)
        Drop(x, e) -> Drop(x, ann-e(c, e, w))
        Free(r, e) -> Free(r, ann-e(c, e, w))
        Dup(n, x, e) -> Dup(n, x, ann-e(c, e, w))
        IsUnique(x, e1, e2) ->
          val e1' = ann-e(c(gamma = unique-gamma(gamma, x)), e1, w)
          IsUnique(x, e1', ann-e(c, e2, w))
        IfFull(r, e1, e2) ->
          val full = match gamma.lookup(r)
                       Just(V(VReuse(_, n, p))) -> bind-vars([(r, V(VReuse(Full, n, p)))], c)
                       _ -> c
          val e1' = ann-e(full, e1, w)
          IfFull(r, e1', ann-e(c, e2, w))
        UnboxRu(z, e) -> UnboxRu(z, within(either-q({ unbox-ru-gamma(gamma, z) }), e))
        CopyRu(z, r, e) -> CopyRu(z, r, within(either-q({ copy-ru-gamma(gamma, z, r) }), e))
        AllocRu(z, r, e) -> AllocRu(z, r, within(either-q({ alloc-ru-gamma(gamma, z, r) }), e))
        Lock(z, e) -> Lock(z, within(either-q({ lock-gamma(gamma, z) }), e))
        Join(j, tvs, ps, e1, e2) ->
          val ps' = ann-params(c, ps)
          val e1' = ann-e(bind-vars(ps'.map(fn((x, _, t)) (x, V(t))), c), e1, w)
          Join(j, tvs, ps', e1', ann-e(c(joins = c.joins.set(j, (tvs, ps'.map(fn((_, _, t)) t)))), e2, w))
        JoinRec(t, ds, e) ->
          val t' = ann-ty(c, t)
          val pss = ds.map(fn(d) ann-params(c, d.params))
          val points = map/from-list(zip(ds, pss).map(fn((d, ps)) (d.name, (d.tvars, ps.map(fn((_, _, t1)) t1)))))
          val c' = c(joins = points.union(c.joins))
          val ds' = zip(ds, pss).map(fn((d, ps)) JoinDef(d.name, d.tvars, ps, ann-e(bind-vars(ps.map(fn((x, _, t1)) (x, V(t1))), c'), d.body, t')))
          JoinRec(t', ds', ann-e(c', e, w))
        Plug(k, v) -> match synth-v(c, k)
          Just((VCtx(_, _, b), mk)) ->
            val k' = mk()
            Plug(k', check-v(c, v, VPtr(b)))
          _ -> { tell("plugging " ++ k.ppr ++ " of an unknown type"); Plug(k, synth-or-keep(c, v)) }
        Append(k, d) -> match (synth-v(c, k), synth-v(c, d), w)
          (Just((VCtx(_, _, b), mk)), _, VCtx(f, _, t)) ->
            val k' = mk()
            Append(k', check-v(c, d, VCtx(f, b, t)))
          (_, Just((VCtx(f, b, _), md)), VCtx(_, a, _)) ->
            val k' = check-v(c, k, VCtx(f, a, b))
            Append(k', md())
          _ -> unknown("appending contexts of unknown types at " ++ w.ppr, expr)
        CtxCopy(k) -> match synth-v(c, k)
          Just((_, mk)) -> CtxCopy(mk())
          Nothing -> CtxCopy(check-v(c, k, w))
        Memoize(k, d, i, v) ->
          fun memo-type(tk: vtype): div maybe<vtype>
            match target(tk)
              Just(a) -> match either-q({ lazy-sides(env, a) })
                Right((l, s)) -> match (match d { Whnf -> s; Delay -> l }).lookup(fn(j) j == i)
                  Just(ABox(t)) -> Just(t)
                  _ -> Nothing
                Left -> Nothing
              Nothing -> Nothing
          match synth-v(c, k)
            Just((tk, mk)) -> match memo-type(tk)
              Just(t) ->
                val k' = mk()
                Memoize(k', d, i, check-v(c, v, t))
              Nothing -> unknown("memoizing into " ++ k.ppr ++ " of an unknown type", expr)
            Nothing -> unknown("memoizing into " ++ k.ppr ++ " of an unknown type", expr)
        // destructurings, handled above
        _ -> expr

// the alternatives of a destructuring form, given the type of its scrutinee
fun ann-alts(c: ann-ctx, expr: vexpr, mt: maybe<ty>, alts: list<(list<path>, vexpr)>, w: vtype): an list<vexpr>
  val nothings = alts.map(fn(_) Nothing)
  val tss = match mt
              Just(t) -> match either-q({ alt-types(c.env, t, expr) })
                Right(tss) | tss.length == alts.length -> tss.map(Just)
                Right -> nothings
                Left(err) -> unknown(err, nothings)
              Nothing -> unknown("a destructuring of a value of an unknown type: " ++ expr.ppr, nothings)
  zip(alts, tss).map fn(((xs, e), mts))
    match mts
      Just(ts) -> ann-e(bind-vars(zip(xs, ts), c), e, w)
      Nothing -> ann-e(c, e, w)

//--------------------------------------------------------------------------
// Values
//--------------------------------------------------------------------------

// a value checked against the type that its position expects
fun check-v(c: ann-ctx, v: vval, t: vtype): an vval
  fun other(): an vval
    if !annotated(v) then v
    else match synth-v(c, v)
      Just((_, mv)) -> mv()
      Nothing -> unknown("cannot annotate " ++ v.ppr ++ " at " ++ t.ppr, v)
  match (v, t)
    (Inj(i, _, w), VSum(ts)) | 0 <= i && i < ts.length -> match ts.drop(i)
      Cons((_, s), _) -> Inj(i, t, check-v(c, w, s))
      Nil -> other()
    (Tuple(vs), VProd(fs)) | vs.length == fs.length -> Tuple(zip(vs, fs).map(fn((w, (_, s))) check-v(c, w, s)))
    (Ptr(_, a), VPtr(b)) -> Ptr(b, check-a(c, a, b))
    (Pack(_, ts, w), VExists(bs, b)) | ts.length == bs.length -> Pack(t, ts, check-v(c, w, vtype/inst(bs, ts, b)))
    (Context(_, k), VCtx(_, a, b)) -> Context(b, check-v(bind-vars([(name-hole, V(VPtr(b)))], c), k, VPtr(a)))
    (Some(w), VOrNull(s)) -> Some(check-v(c, w, s))
    (Null, VOrNull(s)) -> Null(s)
    (NoReuse(n, p), _) -> NoReuse(n, p.map(fn(q) ann-contents(c, q)))
    _ -> other()

// the type of a value where nothing is expected, if it follows from the value, and the value
// annotated
fun synth-v(c: ann-ctx, v: vval): div maybe<(vtype, () -> an vval)>
  fun done(t: vtype): maybe<(vtype, () -> an vval)>
    Just((t, fn() v))
  match v
    Var(x) -> match c.gamma.lookup(x)
      Just(V(t)) -> done(t)
      _ -> Nothing
    UnitV -> done(VUnit)
    Lit(l) -> done(lit-type(l))
    Hole -> match c.gamma.lookup(name-hole)
      Just(V(t)) -> done(t)
      _ -> Nothing
    NoReuse(n, p) -> Just((VReuse(MaybeEmpty, n, p), fn() NoReuse(n, p.map(fn(q) ann-contents(c, q)))))
    Tuple(vs) ->
      val rs = vs.map(fn(w) synth-v(c, w))
      if rs.any(is-nothing) then Nothing
      else
        val rs' = rs.flatmap(fn(r) match r { Just(x) -> [x]; Nothing -> [] })
        Just((VProd(rs'.map-indexed(fn(i, (t, _)) (pos-field(i), t))), fn() Tuple(rs'.map(fn((_, mv)) mv()))))
    Ptr(_, a) -> match synth-a(c, a)
      Just((t, ma)) -> Just((VPtr(t), fn() Ptr(t, ma())))
      Nothing -> Nothing
    TyApp(w, ts) -> match synth-v(c, w)
      Just((VPtr(AForall(bs, a)), mv)) | bs.length == ts.length -> Just((VPtr(atype/inst(bs, ts, a)), fn() TyApp(mv(), ts)))
      _ -> Nothing
    Some(w) -> match synth-v(c, w)
      Just((t, mv)) -> Just((or-null(t), fn() Some(mv())))
      Nothing -> Nothing
    Null -> Nothing
    Up(w) -> Just((VPtr(at-any), fn() Up(synth-or-keep(c, w))))
    Inj -> Nothing
    Pack -> Nothing
    Context -> Nothing

// a value whose type is not known: annotated if its type follows from it
fun synth-or-keep(c: ann-ctx, v: vval): an vval
  match synth-v(c, v)
    Just((_, mv)) -> mv()
    Nothing -> if annotated(v) then unknown("cannot annotate " ++ v.ppr, v) else v

// whether a value has type annotations
fun annotated(v: vval): div bool
  match v
    Inj -> True
    Ptr -> True
    Pack -> True
    Context -> True
    Null -> True
    _ ->
      var any := False
      descend-v(fn(a) { any := True; a }, fn(w) { if annotated(w) then any := True; w }, v)
      any

fun check-a(c: ann-ctx, v: aval, t: atype): an aval
  fun other(): an aval
    match synth-a(c, v)
      Just((_, ma)) -> ma()
      Nothing -> match v
        OpenCon(k, ts, vs) -> { tell("unknown open constructor " ++ k.show); OpenCon(k, ts, vs.map(fn(w) synth-or-keep(c, w))) }
        _ -> unknown("cannot annotate " ++ v.ppr ++ " at " ++ t.ppr, v)
  match (v, t)
    (InjA(i, _, w), ASum(ts)) -> match ts.lookup(fn(j) j == i)
      Just(s) -> InjA(i, t, check-a(c, w, s))
      Nothing -> other()
    (Roll(_, w), _) -> match either-q({ data-body(c.env, t) })
      Right(b) -> Roll(t, check-a(c, w, b))
      Left(err) -> unknown(err, Roll(t, w))
    (InjLazy(d, _, w), ALazy(l, s)) -> InjLazy(d, t, check-a(c, w, match d { Whnf -> s; Delay -> l }))
    (Box(w), ABox(s)) -> Box(check-v(c, w, s))
    (BoxAt(r, w), ABox(s)) -> BoxAt(r, check-v(c, w, s))
    (Scalar(w), AScalar(r)) -> Scalar(check-v(c, w, VRaw(r)))
    (Fun, _) -> v
    (UnitA, _) -> v
    _ -> other()

fun synth-a(c: ann-ctx, v: aval): div maybe<(atype, () -> an aval)>
  fun done(t: atype): maybe<(atype, () -> an aval)>
    Just((t, fn() v))
  match v
    Fun(f) -> match c.env.sigs.lookup(f)
      Just(SigFun(tvs, ps, _, r)) -> done(forall-a(tvs, AFun(ps, r)))
      _ -> Nothing
    UnitA -> done(AUnit)
    Constant(k) -> done(APrim(const-prim(k)))
    Box(w) -> match synth-v(c, w)
      Just((t, mv)) -> Just((ABox(t), fn() Box(mv())))
      Nothing -> Nothing
    BoxAt(r, w) -> match synth-v(c, w)
      Just((t, mv)) -> Just((ABox(t), fn() BoxAt(r, mv())))
      Nothing -> Nothing
    Scalar(w) -> match synth-v(c, w)
      Just((VRaw(r), mv)) -> Just((AScalar(r), fn() Scalar(mv())))
      _ -> Nothing
    OpenCon(k, ts, vs) -> match c.env.sigs.lookup(k)
      Just(SigCon(tvs, fs, n)) | tvs.length == ts.length && fs.length == vs.length
        -> Just((ACon(n, ts), fn() OpenCon(k, ts, zip(vs, fs).map(fn((w, f)) check-v(c, w, vtype/inst(tvs, ts, f))))))
      _ -> Nothing
    Lam(ps, r, e) ->
      fun lam(): an aval
        val ps' = ann-params(c, ps)
        Lam(ps', r, ann-e(c(gamma = lam-gamma(ps', e, c.gamma), joins = map/empty()), e, r))
      Just((AFun(ps.map(fn((_, m, t)) (m, t)), r), lam))
    InjA -> Nothing
    Roll -> Nothing
    InjLazy -> Nothing

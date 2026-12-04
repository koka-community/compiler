//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Whole-program type validation; `query` implements the typing rules.
module compiler/lidar/passes/check-types

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/pretty
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/layout
import compiler/lidar/passes/common

pub fun check-program(prog: program): div list<string>
  val env = env-of(prog)
  fun check(d: def): div maybe<string>
    match run-q({ check-paths(d); check-type-vars(d); check-def(env, d) })
      Left(err) -> Just(d.name.show ++ ": " ++ err)
      Right -> Nothing
  check-layout-program(prog) ++ prog.defs.flatmap(fn(d) check(d).list)

// The types of a program, and the contents of their boxes, have valid layouts.
fun check-layout-program(p: program): div list<string>
  program-types(p).flatmap(check-type)

fun check-type(t: vtype): div list<string>
  check-layout(layout(t)) ++ inner-layouts(t)

fun inner-layouts(t: vtype): div list<string>
  match t
    VProd(fs) -> fs.flatmap(fn((_, s)) inner-layouts(s))
    VExists(_, b) -> inner-layouts(b)
    VPtr(a) -> atomic-layouts(a)
    VSum(ts) -> ts.flatmap(fn((_, s)) inner-layouts(s))
    VCtx(_, a, b) -> atomic-layouts(a) ++ atomic-layouts(b)
    VCell(_, a) -> atomic-layouts(a)
    VOrNull(b) -> inner-layouts(b)
    VReuse(_, _, d) -> match d
      Just(Contents(_, _, s)) -> inner-layouts(s)
      Nothing -> []
    _ -> []

fun atomic-layouts(a: atype): div list<string>
  match a
    ABox(t) -> check-type(t)
    ASum(ts) -> ts.flatmap(fn((_, s)) atomic-layouts(s))
    AFun(ps, r) -> Cons(r, ps.map(snd)).flatmap(check-type)
    AForall(_, b) -> atomic-layouts(b)
    ALam(_, b) -> atomic-layouts(b)
    ALazy(l, b) -> atomic-layouts(l) ++ atomic-layouts(b)
    ACon(_, ts) -> ts.flatmap(atomic-layouts)
    AApp(_, ts) -> ts.flatmap(atomic-layouts)
    _ -> []

// All the types that a program mentions.
fun program-types(prog: program): div list<vtype>
  fun body-types(b: type-body): div list<vtype>
    match b
      BodyRef(a) -> types-at(a)
      BodyValue(t) -> [t]
      BodyOpen -> []
      BodyAbstract -> []
  fun def-types(d: def): div list<vtype>
    match d
      DefFun(_, vs, ps, _, r, e) -> vars-of(vs) ++ Cons(r, ps.map(fn((_, _, t)) t)) ++ types-e(e)
      DefVal(_, vs, _, t, e) -> vars-of(vs) ++ Cons(t, types-e(e))
  prog.sigs.values.flatmap(sig-types) ++ prog.defs.flatmap(def-types)
    ++ prog.types.values.flatmap(fn(d) vars-of(d.params) ++ body-types(d.body))

fun vars-of(vs: list<tvar>): list<vtype>
  vs.map(fn(v) VPtr(AVar(v)))

fun sig-types(s: sig): list<vtype>
  match s
    SigFun(vs, ps, _, r) -> vars-of(vs) ++ Cons(r, ps.map(snd))
    SigVal(vs, t) -> vars-of(vs) ++ [t]
    SigCon(vs, ts) -> vars-of(vs) ++ ts

fun types-at(a: atype): div list<vtype>
  match a
    ABox(t) -> [t]
    ASum(ts) -> ts.flatmap(fn((_, s)) types-at(s))
    AFun(ps, r) -> Cons(r, ps.map(snd))
    AForall(_, b) -> types-at(b)
    ALam(_, b) -> types-at(b)
    ALazy(l, b) -> types-at(l) ++ types-at(b)
    ACon(_, ts) -> ts.flatmap(types-at)
    AApp(_, ts) -> ts.flatmap(types-at)
    _ -> []

fun types-e(e: vexpr): div list<vtype>
  val here = match e
    Let(_, t) -> [t]
    LetGlob(_, _, ts) -> ts.flatmap(types-at)
    CastEv(u, t) -> [u, t]
    Unreachable(_, t) -> [t]
    Join(_, _, ps) -> ps.map(fn((_, _, t)) t)
    JoinRec(t, ds) -> Cons(t, ds.flatmap(fn(d) d.params.map(fn((_, _, t')) t')))
    Jump(_, ts) -> ts.flatmap(types-at)
    Call(_, ts) -> ts.flatmap(types-at)
    LetCast(_, b) -> types-at(b)
    Gen(vs) -> vars-of(vs)
    Unpack(_, vs) -> vars-of(vs)
    _ -> []
  var acc := []
  descend-e(fn(p) p, fn(v) { acc := acc ++ types-v(v); v }, fn(_, b) { acc := acc ++ types-e(b); b }, e)
  here ++ acc

fun types-v(v: vval): div list<vtype>
  val here = match v
    TyApp(_, ts) -> ts.flatmap(types-at)
    Context(a) -> types-at(a)
    Ptr(a) -> types-at(a)
    Inj(_, t) -> [t]
    Null(t) -> [t]
    Pack(t, ts) -> Cons(t, ts.flatmap(types-at))
    NoReuse(_, p) -> match p
      Just(Contents(_, _, t)) -> [t]
      Nothing -> []
    _ -> []
  var acc := []
  descend-v(fn(a) { acc := acc ++ types-av(a); a }, fn(w) { acc := acc ++ types-v(w); w }, v)
  here ++ acc

fun types-av(a: aval): div list<vtype>
  match a
    Lam(ps, r, e) -> Cons(r, ps.map(fn((_, _, t)) t)) ++ types-e(e)
    Roll(t, w) -> types-at(t) ++ types-av(w)
    InjA(_, t, w) -> types-at(t) ++ types-av(w)
    InjLazy(_, t, w) -> types-at(t) ++ types-av(w)
    OpenCon(_, ts, ws) -> ts.flatmap(types-at) ++ ws.flatmap(types-v)
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ types-av(b); b }, fn(w) { acc := acc ++ types-v(w); w }, a)
      acc

// The typing rules hold before the variables are named by their paths, so the
// elaborated program is checked for types only.
pub fun check-types(prog: program): div list<string>
  val env = env-of(prog)
  prog.defs.flatmap fn(d)
    match run-q({ check-def(env, d) })
      Left(err) -> [d.name.show ++ ": " ++ err]
      Right -> []

// The variables are named by their paths (see `path` in `syntax`): the binder of a destructuring
// of a variable is the variable followed by the step of the form, every other binder is a
// root, and a root is bound once in a definition.
fun check-paths(d: def): <div,qfail> ()
  val (bs, params) = match d
    DefFun(_, _, ps) -> (ps.flatmap(fn((x, _, _)) root-binder(x)) ++ paths-e(d.body), set/from-list(ps.map(fn((x, _, _)) x)))
    DefVal -> (paths-e(d.body), set/empty())
  val counts = bs.foldl(map/empty(), fn(m: name-map<int>, b) match b { Right(x) -> m.set(x, m.lookup(x).default(0) + 1); Left -> m })
  val errs = bs.flatmap(fn(b) match b { Left(err) -> [err]; Right -> [] })
    ++ counts.list.flatmap(fn((x, n)) if n > 1 then ["root bound more than once: " ++ x.show] else [])
    ++ scope-e(params, d.body).map(fn(x) "path bound again in its scope: " ++ x.show)
  match errs
    Cons(err, _) -> q-fail(err)
    Nil -> ()

// the binders of paths that are already in scope: a path denotes one value, so it is bound
// at most once in a scope
fun scope-e(bound: set<path>, expr: vexpr): div list<path>
  var acc := []
  fun alt(bs: list<(path, list<step>)>, e: vexpr): <local<_>,div> (list<path>, vexpr)
    val xs = bs.map(fst)
    acc := acc ++ xs.filter(fn(x) bound.member(x)) ++ scope-e(bound.union(set/from-list(xs)), e)
    (xs, e)
  descend-b(fn(p) p, fn(v) { acc := acc ++ scope-v(bound, v); v }, alt, expr)
  acc

fun scope-v(bound: set<path>, v: vval): div list<path>
  var acc := []
  descend-v(fn(a) { acc := acc ++ scope-a(bound, a); a }, fn(w) { acc := acc ++ scope-v(bound, w); w }, v)
  acc

fun scope-a(bound: set<path>, v: aval): div list<path>
  match v
    // the body is in the scope of its captures only (`[lam]`)
    Lam(ps, _, e) ->
      val xs = ps.map(fn((x, _, _)) x)
      val caps = bound.intersection(fv-a(v))
      xs.filter(fn(x) bound.member(x)) ++ scope-e(caps.union(set/from-list(xs)), e)
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ scope-a(bound, b); b }, fn(w) { acc := acc ++ scope-v(bound, w); w }, v)
      acc

// each binder: its root name, or an error if it is not named by its path
fun paths-e(expr: vexpr): div list<either<string, name>>
  var acc := []
  fun binder((x, s): (path, list<step>)): div list<either<string, name>>
    match path-of(scrut-var(expr), s)
      Just(p) -> if x == p then [] else [Left("binder " ++ x.show ++ " is not named by its path " ++ p.show)]
      Nothing -> root-binder(x)
  fun alt(bs: list<(path, list<step>)>, e: vexpr): <local<_>,div> (list<path>, vexpr)
    acc := acc ++ bs.flatmap(binder) ++ paths-e(e)
    (bs.map(fst), e)
  descend-b(fn(p) p, fn(v) { acc := acc ++ paths-v(v); v }, alt, expr)
  acc

fun paths-v(v: vval): div list<either<string, name>>
  var acc := []
  descend-v(fn(a) { acc := acc ++ paths-a(a); a }, fn(w) { acc := acc ++ paths-v(w); w }, v)
  acc

fun paths-a(v: aval): div list<either<string, name>>
  match v
    Lam(ps, _, e) -> ps.flatmap(fn((x, _, _)) root-binder(x)) ++ paths-e(e)
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ paths-a(b); b }, fn(w) { acc := acc ++ paths-v(w); w }, v)
      acc

fun root-binder(x: path): list<either<string, name>>
  match x
    Path(n, Nil) -> [Right(n)]
    _ -> [Left("binder " ++ x.show ++ " is not a root")]

// Type variables are bound by a definition, `gen`, `unpack` and join points, and the
// annotations only mention those in scope.
fun check-type-vars(d: def): <div,qfail> ()
  val bound = set/from-list(d.params)
  val sig = match d
    DefFun(_, _, ps, _, r) -> ps.flatmap(fn((_, _, t)) t.ftv) ++ r.ftv
    DefVal(_, _, _, t) -> t.ftv
  match outside(bound, sig) ++ tvars-e(bound, d.body)
    Cons(v, _) -> q-fail("type variable out of scope: " ++ AVar(v).ppr)
    Nil -> ()

fun check-def(env: env, d: def): <div,qfail> ()
  match d
    DefFun(_, _, _, Borrowed) -> q-fail("borrowed result")
    DefFun(_, _, args, _, res, body) ->
      signature(args.map(fn((_, _, t)) t), res)
      check-e(env, map/from-list(args.map(fn((x, _, t)) (x, V(t)))), no-joins, body, res)
    DefVal(_, _, _, t, body) ->
      signature([], t)
      check-e(env, map/empty(), no-joins, body, t)

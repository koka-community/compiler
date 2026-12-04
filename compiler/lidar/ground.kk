//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Ground values: the top-level values of a lowered program that C generation can write as
  static data, without code that runs when the module is initialised.

  A value is *ground* if it is built only from literals (strings, characters and integers),
  units, injections, tuples, boxes, capture-free closures and the variables of the chain, through the run-time no-ops (`ptr`, `roll`, `up`, ...).
  The body of a ground `DefVal` is a chain of `let`s and `let cast`s of ground values, or of calls that the
  client folds at compile time (`Lean`'s `Name.mkStr`, for instance), and of `let glob`s of ground
  globals, ending in a ground value or a foldable call.
  The dups of the chain are left out: static data is never freed, so its reference counts are
  stuck, and a value shared by several fields is written once. A ground value cannot have
  effects or diverge, so writing it statically never changes the meaning of a program.

  Each C generator writes the bindings in order, in its runtime's format. A value that a client
  cannot write statically (a big integer, for instance) it initialises when the module is
  initialised.
*/
module compiler/lidar/ground

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types

// The body of a ground value: its bindings, in order, and its result. The values of the
// bindings and the result only use the variables bound before them.
pub struct ground
  binds: list<(path,vtype,ground-bind)>
  result: ground-bind

pub type ground-bind
  GValue(value: vval)                                      // a ground value
  GCall(fun-name: name, targs: list<atype>, args: list<vval>) // a call that the client folds, with ground arguments
  GGlob(glob: name, targs: list<atype>)                    // a ground global (`[let-glob]`)

// The ground values of a lowered program, given the functions whose calls the client folds.
// A value is ground if its body is, given the ground values found so far: the least fixpoint,
// so that values never refer to each other in a cycle. A value initialised on demand is not
// ground: it keeps its once-cell, which its readers use.
pub fun ground-values(foldable: (name) -> bool, prog: program): div name-map<ground>
  val vals = prog.defs.flatmap fn(d)
    match d
      DefVal(x, _, AtLoad, _, body) -> [(x, body)]
      _ -> []
  fun go(found: name-map<ground>): div name-map<ground>
    val globals = set/from-list(found.keys)
    val new = vals.flatmap fn((x, body))
      if found.contains-key(x) then []
      else match ground-body(foldable, prog.sigs, globals, body)
        Just(g) -> [(x, g)]
        Nothing -> []
    val found' = found.union(map/from-list(new))
    if found'.size == found.size then found else go(found')
  go(map/empty())

// The ground values in an order in which each comes after the ground values it refers to.
pub fun ground-order(gs: name-map<ground>): div list<name>
  fun globs-of(g: ground): list<name>
    g.binds.flatmap fn((_, _, b))
      match b
        GGlob(y) | gs.contains-key(y) -> [y]
        _ -> []
  fun visit((seen, acc): (name-set, list<name>), x: name): div (name-set, list<name>)
    if seen.member(x) then (seen, acc)
    else
      val ys = match gs.lookup(x)
                 Just(g) -> g.globs-of
                 Nothing -> []
      val (seen', acc') = ys.foldl((seen.add(x), acc), visit)
      (seen', Cons(x, acc'))
  gs.keys.foldl((names/empty, []), visit).snd.reverse

// the values of a binding
pub fun bind-vals(b: ground-bind): list<vval>
  match b
    GValue(v) -> [v]
    GCall(_, _, vs) -> vs
    GGlob -> []

// the body of a value as a ground chain, given the signatures and the ground globals
fun ground-body(foldable: (name) -> bool, sigs: sigs, globals: name-set, body: vexpr): div maybe<ground>
  fun chain(e: vexpr): div maybe<(list<(path,vtype,ground-bind)>, ground-bind)>
    match e
      Ret(v) -> Just(([], GValue(v)))
      Call(f, tys, vs) | foldable(f) -> Just(([], GCall(f, tys, vs)))
      Let(x, t, e1, e2) -> match chain(e1)
        Just((b1, r1)) -> match chain(e2)
          Just((b2, r2)) -> Just((b1 ++ Cons((x, t, r1), b2), r2))
          Nothing -> Nothing
        Nothing -> Nothing
      LetGlob(x, g, tys, e') | globals.member(g) -> match sigs.lookup(g)
        Just(SigVal(tvs, t)) -> match chain(e')
          Just((b2, r2)) -> Just((Cons((x, vtype/inst(tvs, tys, t), GGlob(g, tys)), b2), r2))
          Nothing -> Nothing
        _ -> Nothing
      // a cast binds its scrutinee at the target type
      LetCast(v, b, x, e') -> match chain(e')
        Just((b2, r2)) -> Just((Cons((x, VPtr(b), GValue(v)), b2), r2))
        Nothing -> Nothing
      Dup(_, _, e') -> chain(e')
      _ -> Nothing
  // each binding uses only the variables bound before it
  fun check-binds(bound: set<path>, binds: list<(path,vtype,ground-bind)>): div maybe<set<path>>
    match binds
      Nil -> Just(bound)
      Cons((x, _, b), rest) -> if b.bind-vals.all(fn(v) ground-v(bound, v)) then check-binds(bound.add(x), rest) else Nothing
  match chain(body)
    Just((binds, res)) -> match check-binds(set/empty(), binds)
      Just(bound) -> if res.bind-vals.all(fn(v) ground-v(bound, v)) then Just(Ground(binds, res)) else Nothing
      Nothing -> Nothing
    Nothing -> Nothing

// Whether a value is ground, given the ground variables in scope.
pub fun ground-v(bound: set<path>, v: vval): div bool
  match v
    Var(x) -> bound.member(x)
    UnitV -> True
    Lit(lit) -> match lit
      LitSmallInt -> True
      LitInt -> True
      LitChar -> True
      LitFloat -> False
    Inj(_, _, w) -> ground-v(bound, w)
    Tuple(vs) -> vs.all(fn(w) ground-v(bound, w))
    Ptr(_, a) -> ground-a(bound, a)
    Pack(_, _, w) -> ground-v(bound, w)
    TyApp(w) -> ground-v(bound, w)
    Up(w) -> ground-v(bound, w)
    Some(w) -> ground-v(bound, w)
    Hole -> False
    Context -> False
    NoReuse -> False
    Null -> False

fun ground-a(bound: set<path>, a: aval): div bool
  match a
    Fun -> True
    UnitA -> True
    InjA(_, _, w) -> ground-a(bound, w)
    Roll(_, w) -> ground-a(bound, w)
    InjLazy(_, _, w) -> ground-a(bound, w)
    Box(w) -> ground-v(bound, w)
    Constant -> True
    Scalar -> False
    OpenCon -> False
    Lam -> fv-a(a).is-empty
    BoxAt -> False

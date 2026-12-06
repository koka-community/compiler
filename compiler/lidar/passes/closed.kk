//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Extraction of closed values (after Perceus and reuse).

  A function that builds a closed value builds it afresh on every call. A value is closed if it
  is ground (`compiler/lidar/ground`: literals, boxes, injections, tuples, and calls that the client
  folds), except that it may also read globals outside the recursive group of the function (by
  a `let glob`) and build closures whose captures are closed. This pass moves such values into
  top-level values: every closed `let` and every maximal closed operand of non-closed code, if
  the value allocates (a box, a string, a closure with captures, or a folded call) and has a
  pointer type without type variables. Each becomes a `DefVal` `f@closed<n>` whose body is a
  single value (or folded call): the extracted values and the globals it is built from are read
  by `let glob`s (`[let-glob]`), the other closed values it is built from appear as their
  values. A closure reads or binds its captures that way at the start of its body, so that it
  has no captures left. Structurally equal values share one global. C generation writes a
  ground global as static data.

  The pass runs after `reuse`, so a construction that takes a reuse credit (`box@r`) is not
  ground and stays: only fresh allocations move, and no allocation moves to a consumer that
  would have reused it. An extracted `let` becomes a `let glob` of its global, and an extracted
  operand is read by a `let glob` before the node that uses it. Their variables are persistent,
  so their owned uses need no `dup`: the pass removes the dups and drops that Perceus gave an
  extracted `let`, and the uniqueness tests of it (`persist`). The values that an extracted value
  consumed lose a consumption: a closed `let` whose occurrences were all in replaced values is
  removed, any other that is not persistent gets a `drop` in place of the consumption.

  Closed values cannot have effects or diverge. The pass also extracts closed calls: calls with
  closed arguments of functions that the client declares extractable (pure; an action takes
  the effect token, which is never closed). The globals that closed values may read are also
  those the client declares extractable. A global is initialised on demand, at its first use,
  if it calls a function that is not folded or reads (outside closures) a global other than one
  of the values extracted before that are initialised when the program is loaded; its body
  reads an extracted argument by a `let glob`, for an owned parameter as for a borrowed one. A
  call that refers to the recursive group of its function, directly or through its arguments,
  is not extracted, as its initialisation could need itself, and a value never reads a global
  of the group. The extracted values come first in the program; those initialised when it is
  loaded read no global but each other, so a client that cannot write one statically can
  initialise it before any other value.

  Sibling closures that capture the same variable each bind it (`expand`), and a root is bound
  only once in a definition, so the binders of each closure body in a global are renamed apart
  (`apart-lams`). Upstream `Lidar.Passes.Closed.global` does not; the reference compiler carries
  the same stopgap as a typed-ref local patch.
*/
module compiler/lidar/passes/closed

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/traversal
import compiler/lidar/ground
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// Extract the closed ground values and calls of the functions of a program that do not opt
// out of it, given the functions whose calls the client folds and those whose calls it can
// initialise on demand.
pub fun closed-program(foldable: (name) -> bool, extractable: (name) -> bool, prog: program): div (program, list<string>)
  val groups = rec-groups(globals-e, prog)
  val env = env-of(prog)
  var st := St([], [], 0, set/empty())
  fun closed-def(d: def)
    match d
      DefFun ->
        if !passes-of(d).pass-extract then (d, []) else
          val group = groups.lookup(d.name).default(set/empty())
          val (r, st') = closed-body(env, foldable, extractable, group, d, st)
          st := st'
          match r
            Left(err) -> (d, [d.name.show ++ ": " ++ err])
            Right(body) -> (d.with-body(body), [])
      DefVal -> (d, [])
  val results = prog.defs.map(closed-def)
  val new = st.st-defs.reverse
  val new-sigs = map/from-list(new.flatmap(fn(d) match d { DefVal(x, _, _, t) -> [(x, SigVal([], t))]; _ -> [] }))
  (prog(sigs = prog.sigs.union(new-sigs), defs = new ++ results.map(fst)), results.flatmap(snd))

// the globals made so far with their bodies and types, the new definitions (last first), the
// next number, and the new globals initialised when the program is loaded
struct st
  st-keys: list<(vexpr, vtype, name)>
  st-defs: list<def>
  st-next: int
  st-at-load: name-set

// the closed `let`s (and `let glob`s) of a function: their types, values, and index in the
// order of binding
alias grounds = map<path,(vtype, ground-bind, int)>

// the variables that the closed `let`s of folded calls drop after the call
alias dropped = map<path,list<path>>

fun ground-at(gs: grounds, x: path): (vtype, ground-bind, int)
  match gs.lookup(x)
    Just(g) -> g
    Nothing -> impossible("compiler/lidar/passes/closed: not a closed let: " ++ x.show)

fun closed-body(env: env, foldable: (name) -> bool, extractable: (name) -> bool, group: name-set, d: def, st0: st): div (either<string,vexpr>, st)
  var st := st0
  val f = d.name
  val (gs, drops) = closed-lets(env.sigs, foldable, extractable, group, d.body)
  fun index(x: path): div int
    gs.ground-at(x).thd
  fun read-of((_, b, _): (vtype, ground-bind, int)): maybe<name>
    match b
      GGlob(g, Nil) -> Just(g)
      _ -> Nothing
  fun make-global(b: vexpr, t: vtype)
    val (g, st') = global(foldable, f, b, t, st)
    st := st'
    g
  // the globals that lets stand for: those they read, then the extracted lets, in the
  // order of binding, so that each finds its dependencies
  val reads : map<path,name> = map/from-list(gs.list.flatmap(fn((x, g)) match read-of(g) { Just(n) -> [(x, n)]; Nothing -> [] }))
  val cands = gs.keys.filter(fn(x) candidate(gs, x)).map(fn(x) (index(x), x)).sort-by-index
  val let-names = cands.foldl(reads) fn(m, x)
    match let-body(env, foldable, gs, m, x)
      Just(b) -> m.set(x, make-global(b, gs.ground-at(x).fst))
      Nothing -> m
  val (body', operands) = extract-operands(gs, let-names, d.body)
  val op-names = operands.map(fn((_, v, t)) make-global(Ret(v), t))
  val ops : name-map<(name, vval)> = map/from-list(zip(list(0, operands.length - 1).map(placeholder), zip(op-names, operands.map(fn((v, _, _)) v))))
  val kept = kept-lets(gs, let-names, body')
  // the rewritten body reads the new globals
  val made = map/from-list(st.st-defs.flatmap(fn(nd) match nd { DefVal(x, _, _, t) -> [(x, SigVal([], t))]; _ -> [] }))
  val env' = env(sigs = env.sigs.union(made))
  val r = eval-m({ rewrite(env', gs, drops, kept, let-names, ops, body') }, (env', def-gamma(d)), fresh-for(d))
  (r, st)

// a stable sort on the index of binding
fun sort-by-index(xs: list<(int, path)>): list<path>
  fun insert(y: (int, path), ys: list<(int, path)>): list<(int, path)>
    match ys
      Cons(z, zs) -> if y.fst < z.fst then Cons(y, ys) else Cons(z, insert(y, zs))
      Nil -> [y]
  xs.foldr([], insert).map(snd)

fun root-of(Path(x, _): path): path
  root(x)

// The closed lets of a body, in the order of binding (with lambdas): a let is closed if its
// value is, or if it calls a folded function with closed arguments (then drops the arguments
// that it passes to borrowed parameters), given those bound before; a `let glob` is closed if
// it reads a global that closed values may read, without type arguments. A closed call (of an
// extractable function, given its type arguments) counts as a folded call unless its arguments
// refer to the recursive group, also through the values of the closed lets they use.
fun closed-lets(sigs: sigs, foldable: (name) -> bool, extractable: (name) -> bool, group: name-set, body: vexpr): div (grounds, dropped)
  fun closed-call(g: name, tys: list<atype>): div bool
    extractable(g) && !group.member(g) && tys.all(fn(t) t.ftv.is-nil)
  fun step((gs, ds, recs): (grounds, dropped, set<path>), (i, (x, t, e1)): (int, (path, vtype, either<(name, list<atype>), vexpr>))): div (grounds, dropped, set<path>)
    fun ground(v: vval): div bool
      closed-v(set/from-list(gs.keys), v)
    fun refers(v: vval): div bool
      !group.disjoint(globals-v(v)) || fv-v(v).list.any(fn(y) recs.member(y))
    fun mark(vs: list<vval>): div set<path>
      if vs.any(refers) then recs.add(x) else recs
    match e1
      Left((g, Nil)) -> if readable(extractable, group, g) then (gs.set(x, (t, GGlob(g, []), i)), ds, recs) else (gs, ds, recs)
      Left -> (gs, ds, recs)
      Right(Ret(v)) -> if ground(v) then (gs.set(x, (t, GValue(v), i)), ds, mark([v])) else (gs, ds, recs)
      Right(e) -> match call-then-drops(e)
        Just((g, tys, vs, zs)) ->
          if vs.all(ground) && zs.all(fn(z) gs.lookup(z).is-just) && (foldable(g) || (closed-call(g, tys) && !vs.any(refers)))
            then (gs.set(x, (t, GCall(g, tys, vs), i)), ds.set(x, zs), mark(vs))
            else (gs, ds, recs)
        Nothing -> (gs, ds, recs)
  val ls = lets(sigs, body)
  val (grounds, drops, _) = zip(list(0, ls.length - 1), ls).foldl((map/empty(), map/empty(), set/empty()), step)
  (grounds, drops)

fun lets(sigs: sigs, e: vexpr): div list<(path, vtype, either<(name, list<atype>), vexpr>)>
  fun descend(): div list<(path, vtype, either<(name, list<atype>), vexpr>)>
    var acc := []
    descend-all(fn(_, e') { acc := acc ++ lets(sigs, e'); e' }, e)
    acc
  match e
    Let(x, t, e1, e2) -> match call-then-drops(e1)
      Just -> Cons((x, t, Right(e1)), lets(sigs, e2))
      Nothing -> Cons((x, t, Right(e1)), descend())
    LetGlob(x, g, tys, e2) -> match sigs.lookup(g)
      Just(SigVal(tvs, t)) -> Cons((x, vtype/inst(tvs, tys, t), Left((g, tys))), lets(sigs, e2))
      _ -> descend()
    _ -> descend()

// A call, or a call bound to a variable, then drops of variables (as Perceus drops arguments at
// borrowed parameters after the call), then the variable: the call and the dropped variables.
fun call-then-drops(e: vexpr): div maybe<(name, list<atype>, list<vval>, list<path>)>
  fun drops(r: path, rest: vexpr): div maybe<list<path>>
    match rest
      Ret(Var(r')) -> if r' == r then Just([]) else Nothing
      Drop(z, e') -> drops(r, e').map(fn(zs) Cons(z, zs))
      Deref(Var(z), y, Drop(y', e')) -> if y == y' then drops(r, e').map(fn(zs) Cons(z, zs)) else Nothing
      _ -> Nothing
  match e
    Call(g, tys, vs) -> Just((g, tys, vs, []))
    Let(r, _, Call(g, tys, vs), rest) -> drops(r, rest).map(fn(zs) (g, tys, vs, zs))
    _ -> Nothing

// the globals that closed values may read: the extractable ones outside the recursive group
fun readable(extractable: (name) -> bool, group: name-set, g: name): bool
  extractable(g) && !group.member(g)

// Whether a value is closed, given the closed lets in scope: it is ground
// (`ground/ground-v`), except that it may build closures whose captures are closed lets.
fun closed-v(bound: set<path>, v: vval): div bool
  match v
    Var(x) -> bound.member(x)
    Lit(LitFloat) -> False
    Hole -> False
    Context -> False
    NoReuse -> False
    Null -> False
    _ ->
      var ok := True
      descend-v(fn(a) { ok := (ok && closed-a(bound, a)); a }, fn(w) { ok := (ok && closed-v(bound, w)); w }, v)
      ok

fun closed-a(bound: set<path>, a: aval): div bool
  match a
    Lam -> fv-a(a).is-subset-of(bound)
    Scalar -> False
    OpenCon -> False
    BoxAt -> False
    _ ->
      var ok := True
      descend-a(fn(p) { ok := False; p }, fn(b) { ok := (ok && closed-a(bound, b)); b }, fn(w) { ok := (ok && closed-v(bound, w)); w }, a)
      ok

// the closed variables of a closed let's value
fun deps-of(gs: grounds, x: path): div list<path>
  unions(gs.ground-at(x).snd.bind-vals.map(fv-v)).list

// A closed let is a candidate for extraction if it allocates and has a pointer type without
// type variables, as have the lets it is built from.
fun candidate(gs: grounds, x: path): div bool
  is-ptr(gs.ground-at(x).fst) && closed-types(gs, [x]) && allocates(gs, Var(x))

fun closed-types(gs: grounds, xs: list<path>): div bool
  reach(gs, xs).list.all(fn(y) gs.ground-at(y).fst.ftv.is-nil)

// the closed lets that the given ones are built from, including themselves
fun reach(gs: grounds, xs: list<path>): div set<path>
  fun go(seen: set<path>, ys: list<path>): div set<path>
    match ys
      Nil -> seen
      Cons(y, ys') -> if seen.member(y) then go(seen, ys') else go(seen.add(y), deps-of(gs, y) ++ ys')
  go(set/empty(), xs)

// whether building a closed value allocates (a closure allocates if it has captures)
fun allocates(gs: grounds, v: vval): div bool
  match v
    Var(x) -> match gs.lookup(x)
      Just((_, GValue(w), _)) -> allocates(gs, w)
      Just((_, GCall, _)) -> True
      Just((_, GGlob, _)) -> False
      Nothing -> False
    Ptr(_, a) -> allocates-a(gs, a)
    _ ->
      var any := False
      descend-v(fn(a) { any := (any || allocates-a(gs, a)); a }, fn(w) { any := (any || allocates(gs, w)); w }, v)
      any

fun allocates-a(gs: grounds, a: aval): div bool
  match a
    Box -> True
    Constant -> True
    Lam -> !fv-a(a).is-empty
    _ ->
      var any := False
      descend-a(fn(p) p, fn(b) { any := (any || allocates-a(gs, b)); b }, fn(w) { any := (any || allocates(gs, w)); w }, a)
      any

// The value of a closed value in the body of a global: the lets it is built from that stand
// for globals as variables named after those globals (`read-globals` reads them), the other
// closed lets as their values. A closure binds its captures so at the start of its body, which
// owns them (a persistent one needs no `drop`, see `persist`), and reads the globals there.
// Nothing if it needs a folded call that is not extracted.
fun expand(gs: grounds, names: map<path,name>, v: vval): div maybe<vval>
  match v
    Var(x) -> match names.lookup(x)
      Just(g) -> Just(Var(root(g)))
      Nothing -> match gs.lookup(x)
        Just((_, GValue(w), _)) -> expand(gs, names, w)
        _ -> Nothing
    _ ->
      var ok := True
      val v' = descend-v(fn(a) match expand-a(gs, names, a) { Just(a') -> a'; Nothing -> { ok := False; a } },
                         fn(w) match expand(gs, names, w) { Just(w') -> w'; Nothing -> { ok := False; w } }, v)
      if ok then Just(v') else Nothing

fun expand-a(gs: grounds, names: map<path,name>, a: aval): div maybe<aval>
  match a
    Lam(ps, r, e) ->
      fun capture(me: maybe<vexpr>, x: path): div maybe<vexpr>
        match me
          Nothing -> Nothing
          Just(e1) -> match names.lookup(x)
            Just(g) -> Just(LetGlob(x, g, [], persist(x, e1)))
            Nothing -> match expand(gs, names, Var(x))
              Just(w) -> Just(Let(x, gs.ground-at(x).fst, Ret(w), e1))
              Nothing -> Nothing
      val globals = names.values
      match fv-a(a).list.foldl(Just(e), capture)
        Just(e') -> Just(Lam(ps, r, read-globals("c", fn(g) globals.any(fn(h) h == g), e')))
        Nothing -> Nothing
    _ ->
      var ok := True
      val a' = descend-a(fn(p) p, fn(b) match expand-a(gs, names, b) { Just(b') -> b'; Nothing -> { ok := False; b } },
                         fn(w) match expand(gs, names, w) { Just(w') -> w'; Nothing -> { ok := False; w } }, a)
      if ok then Just(a') else Nothing

// The body of the global of a closed let, given the globals that the lets before stand for (see
// `expand`). A closed call passes a let that stands for a global to a borrowed parameter,
// another value only without a `ptr` (which is owned, as a nullary constructor is), and to a
// unique one nothing that allocates or reads a global; Nothing if it cannot.
fun let-body(env: env, foldable: (name) -> bool, gs: grounds, names: map<path,name>, x: path): div maybe<vexpr>
  fun all-just(ms: list<maybe<vval>>): maybe<list<vval>>
    match ms
      Nil -> Just([])
      Cons(Just(w), ms') -> all-just(ms').map(fn(ws) Cons(w, ws))
      Cons(Nothing, _) -> Nothing
  fun arg(m: mode, v: vval): div maybe<vval>
    match m
      Owned -> expand(gs, names, v)
      Borrowed ->
        val by-name = match v
                      Var(y) -> names.lookup(y).map(fn(g) Var(root(g)))
                      _ -> Nothing
        match by-name
          Just(w) -> Just(w)
          Nothing -> if allocates(gs, v) then Nothing else match expand(gs, names, v)
            Just(v') -> if no-ptr(v') then Just(v') else Nothing
            Nothing -> Nothing
      Unique -> if allocates(gs, v) then Nothing else match expand(gs, names, v)
        Just(v') -> if fv-v(v').is-empty then Just(v') else Nothing
        Nothing -> Nothing
  match gs.ground-at(x).snd
    GValue(v) -> expand(gs, names, v).map(Ret)
    GCall(g, tys, vs) ->
      val args = if foldable(g) then vs.map(fn(v) expand(gs, names, v))
                 else zip(param-modes(env, g, vs.length), vs).map(fn((m, v)) arg(m, v))
      all-just(args).map(fn(ws) Call(g, tys, ws))
    GGlob -> Nothing

// whether a value has no `ptr`
fun no-ptr(v: vval): div bool
  match v
    Ptr -> False
    _ ->
      var ok := True
      descend-v(fn(a) a, fn(w) { ok := (ok && no-ptr(w)); w }, v)
      ok

// The global of an extracted value with a body (from `expand`) and a type: an existing one with
// the same body, or a new one, initialised on demand if its body calls a function that is not
// folded or reads (outside closures) a global other than those made before that are
// initialised when the program is loaded.
fun global(foldable: (name) -> bool, f: name, marked: vexpr, t: vtype, st: st): div (name, st)
  val body = apart-lams(read-globals("g", fn(_) True, marked))
  match st.st-keys.find(fn((b, u, _)) b == body && u == t)
    Just((_, _, g)) -> (g, st)
    Nothing ->
      val g = make-hidden-name("closed" ++ st.st-next.show, f)
      val reads = !fv-e(marked).list.all(fn(Path(h, _)) st.st-at-load.member(h))
      val on-demand = reads || (match marked { Call(h) -> !foldable(h); _ -> False })
      (g, St(Cons((body, t, g), st.st-keys), Cons(DefVal(g, [], if on-demand then OnDemand else AtLoad, t, body), st.st-defs),
             st.st-next + 1, if on-demand then st.st-at-load else st.st-at-load.add(g)))

// the binders of each closure body renamed apart (see the module comment)
fun apart-lams(body: vexpr): div vexpr
  var supply := fresh-for(DefVal(new-name("apart"), [], AtLoad, VUnit, body))
  fun fresh-c()
    val (p, s') = fresh-path-from("c", supply)
    supply := s'
    p
  fun go(e: vexpr)
    descend-e(fn(p) p, fn(v) lams-v(fn(_, _, b) clone-e(fresh-c, go(b)), v), fn(_, b) go(b), e)
  go(body)

// An expression in which `expand` named the globals it reads after them (its free variables
// with names that satisfy the predicate), with `let glob`s that read them into variables with
// the given prefix (a closure in the body of a global has its own, so that it shadows none).
fun read-globals(stem: string, is-global: (name) -> div bool, e: vexpr): div vexpr
  val gs = fv-e(e).list.flatmap(fn(p) match p { Path(g, Nil) -> if is-global(g) then [g] else []; _ -> [] })
  val reads = gs.map-indexed(fn(i, g) (root(new-hidden-name(stem ++ i.show)), g))
  reads.foldr(rename-e(map/from-list(reads.map(fn((y, g)) (root(g), y))), e), fn((y, g), b) LetGlob(y, g, [], b))

// A placeholder for the global of the i-th extracted operand.
fun placeholder(i: int): name
  new-hidden-name("closed-operand" ++ i.show)

// The maximal closed operands of non-closed code that allocate and have a closed pointer type
// (a string, or a pointer to a block), replaced by placeholders, in order, with their values
// in the body of their global and their types.
fun extract-operands(gs: grounds, names: map<path,name>, body: vexpr): div (vexpr, list<(vval, vval, vtype)>)
  var ops := []
  val body' = handle({ ops-e(gs, names, body) })
    fun get() ops
    fun put(os) ops := os
  (body', ops.reverse)

// the operands extracted so far, last first
alias ox = <m-state<list<(vval, vval, vtype)>>,div>

fun ops-e(gs: grounds, names: map<path,name>, e: vexpr): ox vexpr
  match e
    Let(x, t, e1, e2) | gs.lookup(x).is-just -> Let(x, t, e1, ops-e(gs, names, e2))
    _ -> descend-e(fn(p) p, fn(v) ops-v(gs, names, v), fn(_, e') ops-e(gs, names, e'), e)

fun ops-v(gs: grounds, names: map<path,name>, v: vval): ox vval
  fun closed(t: vtype): div bool
    t.ftv.is-nil && closed-types(gs, fv-v(v).list)
  val extracted = match operand-type(v)
    Just(t) ->
      if closed-v(set/from-list(gs.keys), v) && allocates(gs, v) && closed(t) then
        match expand(gs, names, v)
          Just(v') ->
            val os = get()
            put(Cons((v, v', t), os))
            Just(Var(root(placeholder(os.length))))
          Nothing -> Nothing
      else Nothing
    Nothing -> Nothing
  match extracted
    Just(p) -> p
    Nothing -> descend-v(fn(a) ops-a(gs, names, a), fn(w) ops-v(gs, names, w), v)

fun ops-a(gs: grounds, names: map<path,name>, a: aval): ox aval
  match a
    Lam(ps, r, e) -> Lam(ps, r, ops-e(gs, names, e))
    _ -> descend-a(fn(p) p, fn(b) ops-a(gs, names, b), fn(w) ops-v(gs, names, w), a)

fun operand-type(v: vval): maybe<vtype>
  match v
    Ptr(t) -> Just(VPtr(t))
    _ -> Nothing

// The closed lets that stay: those that non-closed code still uses after the extraction of its
// operands, and the values that those that stand for no global are built from.
fun kept-lets(gs: grounds, names: map<path,name>, body: vexpr): div set<path>
  fun strip(e: vexpr): div vexpr
    match e
      Let(x, _, _, e2) | gs.lookup(x).is-just -> strip(e2)
      _ -> descend-all(fn(_, e') strip(e'), e)
  val used = set/from-list(fv-e(strip(body)).list.map(root-of)).list.filter(fn(x) gs.lookup(x).is-just)
  fun go(seen: set<path>, xs: list<path>): div set<path>
    match xs
      Nil -> seen
      Cons(x, xs') ->
        if seen.member(x) then go(seen, xs')
        elif names.lookup(x).is-just then go(seen.add(x), xs')
        else go(seen.add(x), deps-of(gs, x) ++ xs')
  go(set/empty(), used)

// The body of a `let glob` that binds `x` in place of an owned variable: without the dups and
// drops of `x` and of the variables below it with its blocks, which are persistent, and with each
// uniqueness test of one replaced by its shared branch, as a persistent block is never unique.
// The dups of the contents of its boxes stay, as these are still counted.
fun persist(x: path, e: vexpr): div vexpr
  fun mine(p: path): bool
    p.within(x) && steps-from(x, p).all(same-block)
  match e
    Dup(_, p, e') | mine(p) -> persist(x, e')
    Drop(p, e') | mine(p) -> persist(x, e')
    IsUnique(p, _, e2) | mine(p) -> persist(x, e2)
    _ -> map-all(fn(_, b) persist(x, b), e)

// the variables that a value consumes, with the captures of its closures
fun consumed(v: vval): div list<path>
  match v
    Var(x) -> [x]
    _ ->
      var acc := []
      descend-v(fn(a) { acc := acc ++ consumed-a(a); a }, fn(w) { acc := acc ++ consumed(w); w }, v)
      acc

fun consumed-a(a: aval): div list<path>
  match a
    Lam -> fv-a(a).list
    _ ->
      var acc := []
      descend-a(fn(p) p, fn(b) { acc := acc ++ consumed-a(b); b }, fn(w) { acc := acc ++ consumed(w); w }, a)
      acc

// the placeholders in a value, outside lambdas
fun placeholders-in(ops: name-map<a>, v: vval): div list<name>
  fun in-a(a: aval): div list<name>
    var acc := []
    descend-a(fn(p) p, fn(b) { acc := acc ++ in-a(b); b }, fn(w) { acc := acc ++ placeholders-in(ops, w); w }, a)
    acc
  match v
    Var(Path(p, Nil)) | ops.lookup(p).is-just -> [p]
    _ ->
      var acc := []
      descend-v(fn(a) { acc := acc ++ in-a(a); a }, fn(w) { acc := acc ++ placeholders-in(ops, w); w }, v)
      acc

// `M (Env,Gamma) NameSupply`
alias cr = <m-reader<(env,gamma)>,m-state<name-supply>,qfail,div>

// The body with the extracted lets reading their globals (`[let-glob]`), the lets that are not
// kept removed, and each node with extracted operands reading their globals before it, with a
// drop of each kept let that lost a consumption before the node that lost it.
fun rewrite(env: env, gs: grounds, drops: dropped, kept: set<path>, let-names: map<path,name>, ops: name-map<(name, vval)>, expr: vexpr): cr vexpr
  fun fresh(): cr path
    state(fn(ns) fresh-path-from("cd", ns))
  // the values that a closed let consumes: a folded call's arguments at owned parameters and
  // the variables it drops after the call
  fun consumed-by(x: path, b: ground-bind): list<vval>
    match b
      GValue(v) -> [v]
      GCall(g, _, vs) -> zip(param-modes(env, g, vs.length), vs).filter(fn((m, _)) owning(m)).map(snd)
                         ++ drops.lookup(x).default([]).map(Var)
      GGlob -> []
  // Drop a let through a fresh variable, as a let can lose several consumptions in one scope.
  fun drop-let(e: vexpr, z: path): cr vexpr
    val t = gs.ground-at(z).fst
    if trivial-ty(env, V(t)) then e
    else
      val (_, g) = ask()
      val y = fresh()
      Let(y, t, Ret(Var(z)), drop-value(fn(u) trivial-ty(env, u), fresh, scope-of(g.keys), y, V(t), e))
  // drop the kept lets that the removed values consumed, except the extracted ones, which
  // are persistent
  fun lose(vals: list<vval>, e: vexpr): cr vexpr
    val zs = vals.flatmap(consumed).filter(fn(z) kept.member(z) && let-names.lookup(z).is-nothing)
    zs.foldl(e, drop-let)
  fun go(e: vexpr): cr vexpr
    match e
      Let(x, _, _, e2) | gs.lookup(x).is-just ->
        val b = gs.ground-at(x).snd
        if !kept.member(x) then lose(consumed-by(x, b), go(e2))
        else match let-names.lookup(x)
          Just(g) -> lose(consumed-by(x, b), typed-children(go, LetGlob(x, g, [], persist(x, e2))))
          Nothing -> typed-children(go, e)
      _ ->
        var vals := []
        descend-e(fn(p) p, fn(v) { vals := vals ++ [v]; v }, fn(_, b) b, e)
        val ps = vals.flatmap(fn(v) placeholders-in(ops, v))
        val lost = ps.flatmap(fn(p) match ops.lookup(p) { Just((_, v)) -> [v]; Nothing -> [] })
        val ys = ps.map(fn(_) state(fn(ns) fresh-path-from("cg", ns)))
        val ren = map/from-list(zip(ps.map(root), ys))
        val e' = descend-e(fn(p) p, fn(v) rename-v(ren, v), fn(_, b) b, e)
        val reads = zip(ys, ps).map(fn((y, p)) (y, match ops.lookup(p) { Just((g, _)) -> g; Nothing -> impossible("compiler/lidar/passes/closed: placeholder") }))
        lose(lost, typed-children(go, reads.foldr(e', fn((y, g), b) LetGlob(y, g, [], b))))
  go(expr)

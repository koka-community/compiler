//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Validation of `fip`, `fbip` and `tail` annotations from Reuse onward, independently of
  the frontend's check (`Core.CheckFBIP`), whose rules it follows.

  A FIP function makes no allocations or deallocations when its owned arguments are unique.
  The check runs a definition under that assumption: `if-unique` takes its first branch,
  and a credit is full where it is bound at a full type (`[unbox-ru]`), in the first
  branch of `if-full`, and where it is the result of such a branch (through a `let` or a
  jump). On these paths:

  - `box` allocates, as do `box@r` for a credit that may
    be empty and open constructors. A box that is not the payload of a constructor (below
    `roll`) boxes a value for polymorphism, which Koka's frontend does not count. The count
    follows the frontend: the maximum over branches, the sum in sequence, and an allocation
    in sequence with a call to the recursive group is unbounded. A call adds the
    allocations its callee is annotated with, and must be callable from the definition.
  - A drop of a value with a heap block, a `free` of a full credit and the application of an
    owned closure deallocate.
  - A `dup` shares a value and prevents its reuse, except for a borrowed function: the IR
    has no borrowed application, so applying it duplicates it first.
  - A call to the recursive group uses stack, in a tail position or not: only a jump to a
    recursive join point in its body becomes a loop (TailRec has made join points of the
    tail calls it could). The recursive group of a definition is its strongly connected
    component in the graph of references between definitions (`rec-groups`), outside the
    paths that are not checked on which an effect yields (below): Koka's continuations
    `@mlift` call the function they come from, also through a TailRec worker.
  - A static closure `Fun h` allocates nothing, but may be called any number of times. As in
    the frontend for a function passed as an argument, the annotation of `h` must be
    subsumed by that of the definition, `h` must not allocate unless the definition may
    allocate without limit, and it must not be in the recursive group unless the definition
    may recurse.

  As in the frontend, `int` is assumed small (it is neither shared nor freed), and literals,
  scalars and globals are not counted. The frontend checks a function before its monadic
  translation, so the paths on which an effect yields (`[if-yielding]`) are not taken either;
  the evidence operations that open effects are `fip` externs. Neither are paths that
  end in `unreachable`.
*/
module compiler/lidar/passes/check-fip

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/pretty
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// The allocations of the most allocating path; whether there are allocations, calls to the
// recursive group, and both in sequence; and the types of the values boxed for polymorphism.
struct cost
  alloc: fip-alloc
  allocs: bool
  self: bool
  loop: bool
  boxed: set<string>

val cost/empty: cost = Cost(AllocAtMost(0), False, False, False, set/empty())

// sequential composition
fun cost/seq(Cost(n, a, s, l, b): cost, Cost(n', a', s', l', b'): cost): cost
  Cost(n + n', a || a', s || s', l || l' || (a && s') || (a' && s), b.union(b'))

fun seq-all(cs: list<cost>): cost
  cs.foldr(cost/empty, seq)

// alternative composition
fun alternatives(cs: list<cost>): cost
  fun alt(Cost(n, a, s, l, b): cost, Cost(n', a', s', l', b'): cost): cost
    Cost(if cmp(n, n') == Lt then n' else n, a || a', s || s', l || l', b.union(b'))
  cs.foldr(cost/empty, alt)

val allocation: cost = cost/empty(alloc = AllocAtMost(1), allocs = True)

// the definition under check: its annotation, its recursive group, and its borrowed parameters
struct info
  fip: fip
  group: name-set
  borrowed: list<path>

// a join point in scope: its instance, parameters, body, and the environment of its
// definition; or a recursive join point in its own body
type joinpt
  JoinPt(inst: int, params: list<(path,mode,vtype)>, body: vexpr, fenv: fenv)
  Loop

// `full`: the credits that are full besides those of a full type;
// `failing`: the join points whose bodies fail
struct fenv
  info: info
  env: env
  gamma: gamma
  full: set<path>
  joins: name-map<joinpt>
  failing: name-set

// `runs`: the results of the join point bodies, for each instance and the fullness of its
// arguments (`run-key`)
struct fs
  uniq: int
  runs: map<string,(cost,bool)>
  msgs: list<string>

alias fp = <m-reader<fenv>,m-state<fs>,qfail,div>

// a join point instance and the fullness of the arguments of a jump to it
fun run-key(i: int, fulls: list<bool>): string
  i.show ++ ":" ++ fulls.map(fn(b) if b then "1" else "0").join

// the messages for the definitions with a `fip`, `fbip` or `tail` annotation
pub fun check-fip(prog: program): div list<string>
  val groups = rec-groups(fn(e) globals-e(unyielding(e)), prog)
  val env = env-of(prog)
  fun check-def(d: def, fip: fip): div list<string>
    fun label(msg: string): div string
      d.name.show ++ ": " ++ fip.show ++ " fun: " ++ msg
    match d
      DefFun(n, _, ps, _, _, body) ->
        val info = Info(fip, groups.lookup(n).default(set/empty()), ps.filter-map(fn((x, m, _)) match m { Borrowed -> Just(x); _ -> Nothing }))
        val fenv = Fenv(info, env, map/from-list(ps.map(fn((x, _, t)) (x, V(t)))), set/empty(), map/empty(), set/empty())
        match run-m({ fip-e(body) }, fenv, Fs(0, map/empty(), []))
          Right(((cost, _), st)) -> (st.msgs.nub ++ alloc-msg(fip, cost)).map(label)
          Left(err) -> [label("internal: " ++ err)]
      DefVal -> []
  prog.defs.flatmap fn(d)
    match d
      DefFun ->
        val fip = fip-of(prog.sigs, d.name)
        if is-fip-top(fip) then [] else check-def(d, fip)
      DefVal -> []

// an expression without the paths on which an effect yields, which are not checked
fun unyielding(expr: vexpr): div vexpr
  match expr
    IfYielding(_, _, (_, e)) -> unyielding(e)
    _ -> descend-all(fn(_, e) unyielding(e), expr)

fun alloc-msg(fip: fip, cost: cost): div list<string>
  val n = if cost.loop then AllocUnlimited else cost.alloc
  val boxed = if cost.boxed.is-empty then ""
              else " (it boxes values for polymorphism as " ++ cost.boxed.list.join(", ") ++ ")"
  if cmp(n, fip.alloc) == Gt
    then ["function allocates " ++ pretty-alloc(n) ++ " but was declared as allocating " ++ pretty-alloc(fip.alloc) ++ boxed]
    else []

fun pretty-alloc(a: fip-alloc): string
  match a
    AllocAtMost(0) -> "nothing"
    AllocAtMost(n) -> "at most " ++ n.show
    AllocFinitely -> "a finite amount"
    AllocUnlimited -> "unlimited"

fun may-alloc(fip: fip): bool
  match fip.alloc
    AllocUnlimited -> True
    _ -> False

fun may-dealloc(fip: fip): bool
  match fip
    Fip -> False
    _ -> True

fun may-recurse(fip: fip): bool
  match fip
    Fip -> False
    Fbip(_, t) -> !t
    NoFip(t) -> !t

// `callable(f, g)`: a function annotated with f may be called from one annotated with g
fun callable(f: fip, g: fip): bool
  match (f, g)
    (Fip, _) -> True
    (Fbip, Fbip) -> True
    (_, NoFip) -> True
    _ -> False

fun warn(msg: string): fp ()
  modify(fn(s: fs) s(msgs = s.msgs ++ [msg]))

// report the message unless the annotation allows it
fun require(may: (fip) -> bool, msg: string): fp ()
  val fip = asks(fn(fe: fenv) fe.info.fip)
  if !may(fip) then warn(msg)

fun bind(bs: list<(path,ty)>, action: () -> fp a): fp a
  local(fn(fe: fenv) fe(gamma = bind-all(bs, fe.gamma)), action)

fun with-full(rs: list<path>, action: () -> fp a): fp a
  local(fn(fe: fenv) fe(full = set/from-list(rs).union(fe.full)), action)

fun with-gamma(g: gamma, action: () -> fp a): fp a
  local(fn(fe: fenv) fe(gamma = g), action)

fun type-of-var(x: path): fp ty
  infer-var(asks(fn(fe: fenv) fe.gamma), x)

fun is-full(r: path): fp bool
  val full = asks(fn(fe: fenv) fe.full)
  val t = type-of-var(r)
  full.member(r) || (match t { V(VReuse(Full)) -> True; _ -> False })

// whether a value is a full credit
fun full-v(v: vval): fp bool
  match v
    Var(r) -> is-full(r)
    _ -> False

// values that need no reference counting, and `int`, which the frontend assumes to be small
fun untracked(t: ty): fp bool
  val env = asks(fn(fe: fenv) fe.env)
  fun is-int-a(a: atype): div bool
    a == APrim(PInt)
  trivial-ty(env, t) || (match t { A(a) -> is-int-a(a); V(VPtr(a)) -> is-int-a(a); _ -> False })

// `x` is an immediate value on this path: one of its binders that is all of it (`canonical`)
// is of a trivial type
fun immediate(x: path): fp bool
  val fe = ask()
  fe.gamma.list.any(fn((y, t)) y.within(x) && canonical(y) == canonical(x) && trivial-ty(fe.env, t))

fun is-borrowed(x: path): fp bool
  asks(fn(fe: fenv) fe.info.borrowed.any(fn(b) x.within(b)))

fun fresh-inst(): fp int
  state(fn(s: fs) (s.uniq, s(uniq = s.uniq + 1)))

// the cost of an expression, and whether the credit it returns (if any) is full
fun fip-e(expr: vexpr): fp (cost, bool)
  fun destruct(t: ty, alts: list<(list<path>,vexpr)>): fp (cost, bool)
    val env = asks(fn(fe: fenv) fe.env)
    val tss = alt-types(env, t, expr)
    val alive = alive-paths()
    branches(zip(alts, tss).filter(fn(((_, e), _)) alive(e)).map(fn(((xs, e), ts)) fn() bind(zip(xs, ts), { fip-e(e) })))
  match destruct-a-of(expr)
    Just(ds) -> destruct(type-of-var(ds.scrut), ds.alts)
    Nothing -> match destruct-v-of(expr)
      Just(ds) ->
        val fe = ask()
        val t = infer-v(fe.env, fe.gamma, ds.scrut)
        val c = fip-v(ds.scrut)
        val (c', full) = destruct(V(t), ds.alts)
        (c.seq(c'), full)
      Nothing -> fip-e-other(expr)

fun fip-e-other(expr: vexpr): fp (cost, bool)
  fun operands(vs: list<vval>): fp (cost, bool)
    (seq-all(vs.map(fip-v)), False)
  fun is-fun-a(a: atype): bool
    match a
      AFun -> True
      AForall(_, b) -> is-fun-a(b)
      _ -> False
  fun is-fun(t: ty): bool
    match t
      V(VPtr(a)) -> is-fun-a(a)
      A(a) -> is-fun-a(a)
      _ -> False
  match expr
    Ret(v) ->
      val c = fip-v(v)
      (c, full-v(v))
    // the yielding branch is not taken
    IfYielding(_, _, (k, e2)) -> bind([(k, V(VToken))], { fip-e(e2) })
    Let(x, t, e1, e2) ->
      val (c1, full) = fip-e(e1)
      val (c2, full') = bind([(x, V(t))], { with-full(if full then [x] else [], { fip-e(e2) }) })
      (c1.seq(c2), full')
    Call(fn-name, _, vs) ->
      val cs = vs.map(fip-v)
      val c = call(fn-name)
      (seq-all(cs).seq(c), False)
    App(clo, vs) ->
      val cs = vs.map(fip-v)
      val b = is-borrowed(clo)
      if !b then require(may-dealloc, "owned calls to functions require deallocation: " ++ clo.show)
      (seq-all(cs), False)
    CaseLit(v, alts, def) ->
      val c = fip-v(v)
      val alive = alive-paths()
      val (c', full) = branches((alts.map(snd) ++ [def]).filter(alive).map(fn(e) fn() fip-e(e)))
      (c.seq(c'), full)
    Gen(_, e) -> fip-e(e)
    CastEv(_, _, e) -> fip-e(e)
    // reading a global neither allocates nor frees
    LetGlob(x, g, ts, e) ->
      val env = asks(fn(fe: fenv) fe.env)
      val t = glob-type(env, g, ts)
      bind([(x, V(t))], { fip-e(e) })
    Total(k, e) -> bind([(k, V(VToken))], { fip-e(e) })
    Drop(x, e) ->
      val t = type-of-var(x)
      val u = untracked(t)
      val i = immediate(x)
      if !(u || i) then require(may-dealloc, "dropping " ++ x.show ++ " causes deallocation")
      fip-e(e)
    Free(r, e) ->
      val full = is-full(r)
      if full then require(may-dealloc, "freeing the reuse credit " ++ r.show ++ " causes deallocation")
      fip-e(e)
    Dup(_, x, e) ->
      val t = type-of-var(x)
      val u = untracked(t)
      val b = is-borrowed(x)
      if !(u || (b && is-fun(t))) then
        require(may-alloc, "the variable " ++ x.show ++ " is duplicated (causing sharing and preventing reuse)")
      fip-e(e)
    IsUnique(x, e1, _) -> local(fn(fe: fenv) fe(gamma = unique-gamma(fe.gamma, x)), { fip-e(e1) })
    IfFull(r, e1, e2) ->
      val full = is-full(r)
      val alive = alive-paths()
      if full then fip-e(e1)
      else branches((if alive(e1) then [fn() with-full([r], { fip-e(e1) })] else []) ++ (if alive(e2) then [fn() fip-e(e2)] else []))
    UnboxRu(z, e) ->
      val g' = unbox-ru-gamma(asks(fn(fe: fenv) fe.gamma), z)
      with-gamma(g', { fip-e(e) })
    // only in the shared branch of `if-unique`, which is not taken
    CopyRu(z, r, e) ->
      val g' = copy-ru-gamma(asks(fn(fe: fenv) fe.gamma), z, r)
      with-gamma(g', { fip-e(e) })
    AllocRu(z, r, e) ->
      val g' = alloc-ru-gamma(asks(fn(fe: fenv) fe.gamma), z, r)
      with-gamma(g', { fip-e(e) })
    Lock(z, e) ->
      val g' = lock-gamma(asks(fn(fe: fenv) fe.gamma), z)
      with-gamma(g', { fip-e(e) })
    Join(j, _, ps, e1, e2) ->
      val i = fresh-inst()
      val failing = asks(fn(fe: fenv) fe.failing)
      val failing' = if fails(failing, e1) then failing.add(j) else failing
      local(fn(fe: fenv) fe(joins = fe.joins.set(j, JoinPt(i, ps, e1, fe)), failing = failing'), { fip-e(e2) })
    // the bodies are closed, and a jump to the group in a body is a loop (their parameters
    // are those of the functions they were made from);
    // each body runs from the jumps that enter it
    JoinRec(_, ds, e) ->
      val is = ds.map(fn(_) fresh-inst())
      fun body-env(ps: list<(path,mode,vtype)>, fe: fenv): fenv
        val params-borrowed = ps.filter-map(fn((x, m, _)) match m { Borrowed -> Just(x); _ -> Nothing })
        val outer : info = fe.info
        fe(info = outer(borrowed = params-borrowed ++ outer.borrowed),
           joins = map/from-list(ds.map(fn(d) (d.name, Loop))), failing = set/empty())
      val failing-bodies = set/from-list(ds.filter(fn(d) fails(set/empty(), d.body)).map(fn(d) d.name))
      fun enter(fe: fenv): fenv
        val entered = map/from-list(zip(is, ds).map(fn((i, JoinDef(j, _, ps, e1))) (j, JoinPt(i, ps, e1, body-env(ps, fe)))))
        fe(joins = entered.union(fe.joins), failing = failing-bodies.union(fe.failing))
      local(enter, { fip-e(e) })
    Jump(j, _, vs) ->
      val cs = vs.map(fip-v)
      val (c, full) = jump(j, vs)
      (seq-all(cs).seq(c), full)
    Unreachable -> (cost/empty, False)
    // the operations on contexts cost what their operands do, and memoization writes over the
    // block of its cell: it neither allocates nor frees
    Append(c, d) -> operands([c, d])
    Plug(c, v) -> operands([c, v])
    CtxCopy(c) -> operands([c])
    Memoize(_, _, _, w) -> operands([w])
    _ -> q-fail("unexpected expression: " ++ expr.ppr)

// the expressions that do not fail
fun alive-paths(): fp ((vexpr) -> div bool)
  val failing = asks(fn(fe: fenv) fe.failing)
  fn(e) !fails(failing, e)

// every path of an expression ends in `unreachable`, given the join points whose bodies fail
fun fails(failing: name-set, expr: vexpr): div bool
  match expr
    Unreachable -> True
    Jump(j) -> failing.member(j)
    Let(_, _, e1, e2) -> fails(failing, e1) || fails(failing, e2)
    Join(j, _, _, e1, e2) -> fails(if fails(failing, e1) then failing.add(j) else failing, e2)
    JoinRec(_, ds, e) -> fails(set/from-list(ds.filter(fn(d) fails(set/empty(), d.body)).map(fn(d) d.name)).union(failing), e)
    _ ->
      val es = subexprs(expr)
      !es.is-nil && es.all(fn(e) fails(failing, e))

fun branches(fs: list<() -> fp (cost, bool)>): fp (cost, bool)
  val rs = fs.map(fn(run) run())
  (alternatives(rs.map(fst)), rs.all(snd))

// the body of a join point for the arguments of a jump, once for each fullness of the arguments
fun jump(j: name, vs: list<vval>): fp (cost, bool)
  val js = asks(fn(fe: fenv) fe.joins)
  match js.lookup(j)
    Nothing -> q-fail("unknown join point " ++ j.show)
    Just(Loop) -> (cost/empty(self = True), False)
    Just(JoinPt(i, ps, body, fe)) ->
      val fulls = vs.map(full-v)
      val key = run-key(i, fulls)
      match gets(fn(s: fs) s.runs).lookup(key)
        Just(r) -> r
        Nothing ->
          val now-full = zip(ps, fulls).filter-map(fn(((x, _, _), full)) if full then Just(x) else Nothing)
          val entered = fe(gamma = bind-all(ps.map(fn((x, _, t)) (x, V(t))), fe.gamma),
                           full = set/from-list(now-full).union(fe.full))
          val r = local(fn(_) entered, { fip-e(body) })
          modify(fn(s: fs) s(runs = s.runs.set(key, r)))
          r

fun call(fn-name: name): fp cost
  val info = asks(fn(fe: fenv) fe.info)
  val self = info.group.member(fn-name)
  if self then require(may-recurse, "call to a (mutually) recursive function: " ++ fn-name.show)
  val ann = annotation(fn-name)
  if callable(ann, info.fip) then
    val credits = match ann
      Fip(n) -> cost/empty(alloc = n)
      Fbip(n) -> cost/empty(alloc = n)
      NoFip -> cost/empty
    credits(self = self)
  else
    warn("calling a non-fip function: " ++ fn-name.show)
    cost/empty

fun fip-v(v: vval): fp cost
  match v
    Ptr(t, a) -> fip-a(Just(t), a)
    Context(b, k) -> bind([(name-hole, V(VPtr(b)))], { fip-v(k) })
    _ ->
      var cs := []
      descend-v(fn(a) { cs := Cons(fip-a(Nothing, a), cs); a }, fn(w) { cs := Cons(fip-v(w), cs); w }, v)
      seq-all(cs.reverse)

// the cost of a boxed value, given the type of the pointer to it unless it is the payload of a
// constructor
fun fip-a(ptr: maybe<atype>, value: aval): fp cost
  fun boxing(): div cost
    match ptr
      Nothing -> allocation
      Just(a) -> allocation(boxed = set/empty().add(A(a).ppr))
  match value
    Box(w) -> fip-v(w).seq(boxing())
    BoxAt(r, w) ->
      val c = fip-v(w)
      val full = is-full(r)
      if full then c else c.seq(boxing())
    Roll(_, a) -> fip-a(Nothing, a)
    InjA(_, _, a) -> fip-a(ptr, a)
    InjLazy(_, _, a) -> fip-a(ptr, a)
    OpenCon(_, _, ws) -> seq-all(ws.map(fip-v)).seq(allocation)
    Fun(h) ->
      closure(h)
      cost/empty
    Lam(ps, _, e) ->
      require(may-alloc, "allocating a lambda expression")
      local(fn(fe: fenv) fe(gamma = bind-all(ps.map(fn((x, _, t)) (x, V(t))), fe.gamma), joins = map/empty()), { fip-e(e) }).fst
    _ ->
      var cs := []
      descend-a(fn(p) p, fn(a) { cs := Cons(fip-a(Nothing, a), cs); a }, fn(w) { cs := Cons(fip-v(w), cs); w }, value)
      seq-all(cs.reverse)

// a function passed as a static closure
fun closure(h: name): fp ()
  val info = asks(fn(fe: fenv) fe.info)
  val ann = annotation(h)
  val annotated = if is-fip-top(ann) then "not annotated" else "annotated as " ++ ann.show
  if !fip-subsumes(info.fip, ann) then
    warn("the function " ++ h.show ++ " is passed as a closure, but is " ++ annotated)
  match ann.alloc
    AllocAtMost(0) -> ()
    _ -> require(may-alloc, "the function " ++ h.show ++ " is passed as a closure and may be called an unlimited number of times, but allocates")
  if info.group.member(h) then
    require(may-recurse, "the (mutually) recursive function " ++ h.show ++ " is passed as a closure")

fun annotation(f: name): fp fip
  asks(fn(fe: fenv) fip-of(fe.env.sigs, f))

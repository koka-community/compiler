//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Perceus: insert dup and drop instructions.

  The pass works bottom-up: each expression is processed with the set of variables that are
  used after it (`live`), and returns the variables that it uses besides those. Both sets are
  closed under in-scope alias prefixes: an alias of `z` (its pointer at a boxed type, from `[deref]`,
  `[unroll]`, `[case-a]` or `[split-a]`, or at another pointer type, from `[let-cast]`) is `z` at run time, so a use of it needs `z`.

  At each point, the topmost variables that are still used hold the references (`held`), and
  the variables below them (the paths that pass through them: see `syntax/path`) are borrowed
  from them. Borrowed parameters and variables of a trivial type hold no references. Nor do
  the persistent variables of `[let-glob]` (its binder, and the variables below it with the
  same blocks), whose owned uses need no duplication; the contents of their boxes are borrowed.
  So a variable gives up its reference at one of three places:
  - where it is consumed and not used later, its last owned occurrence moves the reference
    (`consume`). The live descendants of a variable that moves are duplicated before, and any
    other owned occurrence is duplicated;
  - where it is used last, by a borrowed operand of a call, the reference ends after the call;
  - where it is not used at the start of a scope (`enter`): after a binding, at the start of a
    branch that does not use it, or of a function or join point body. A dead variable is
    dropped; one with live descendants hands its reference over to them (`settle`). A product
    hands it over to its fields, another non-pointer to its bound children (`z.fst` and `z.snd`
    once `z` is destructured), and a pointer duplicates its topmost live descendants and is
    dropped. Where these are in the contents of a box `y` on the way to them (an alias of `z`
    or `z` itself), `y` is dropped instead, which drop specialization turns into a move of the
    duplicated descendants (and `y` into a reuse credit) if `y` is unique.
  So a test such as `is-red(r)` does not duplicate `r`, and a nested pattern reuses the inner
  block where the outer value is dead.

  A destructuring of a variable `x` that only reads it (`body`) takes over the references that
  end at its start, and ends them in its branches instead: those of the owners of `x`, so
  that a branch that does not use the descendants of `x` that another branch uses drops the
  owner instead of duplicating them, and all of them after a leading read such as `[proj]`.
  Reading the contents of a box or a scalar is always borrowed.

  Variables are duplicated in place (`[dup]`): a duplicated variable keeps its name and gains
  an owned reference, so the paths always show where a variable comes from. A variable at a
  boxed type is duplicated through its pointer, and a pointer is dropped through its longest
  bound alias.

  A variable of a trivial type needs no references, also in the contents of a box, which
  code generation copies out of the block at `[bunbox]`.

  `[lock]` consumes an owned box like any consumer: its contents `z.contents` become owned,
  and its cell is a new owned root. So `lazy-eval-locked` takes the fields of
  the lazy value under evaluation without duplicating them, as Koka's Parc does. A cell is linear: it is never copied, and a
  dead cell is an error (it must be filled by `memoize`, or freed in the unique branch of a
  test, where it is a credit). So is a token, which is never duplicated or dropped.
  `[if-yielding]` moves its token, and each branch owns its new token.

  A closure captures its free variables, and its body is closed: it holds references to its
  captures and owned parameters, and nothing is used after it. A join point captures the
  topmost variables that its body uses (`captures`): a jump is like a call that passes them
  as owned operands after its arguments (borrowed where they hold no references), and nothing
  follows it. The body of a join point holds references to its captures and owned
  parameters, and nothing is used after it. Nothing is dropped before `unreachable`, which
  consumes everything.
*/
module compiler/lidar/passes/perceus

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/build
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/pretty
import compiler/lidar/passes/common

alias varset = set<path>

// The variables used after a point of the program, closed under in-scope alias prefixes.
alias live = varset

// `joins`: the parameter modes and the captures of the join points in scope; `borrowed`:
// the borrowed roots (borrowed parameters, the binders of destructurings of values that are
// not variables, and those of `[let-glob]`); `globs`: the binders of `[let-glob]` in
// the definition
struct penv
  env: env
  gamma: gamma
  joins: name-map<(list<mode>, list<path>)>
  borrowed: set<name>
  globs: set<name>

// `M () NameSupply`
alias pc = <m-reader<()>,m-state<name-supply>,qfail,div>

fun fresh(s: string): pc path
  state(fn(ns) fresh-path-from("rc" ++ s, ns))

// programs

pub fun perceus-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  per-def(fn(d) match eval-m({ perceus-def(env, d) }, (), fresh-for(d)) { Left(err) -> q-fail(err); Right(d') -> d' }, prog)

fun perceus-def(env: env, d: def): pc def
  val globs = set/from-list(let-globs(d.body).list.map(fn(Path(r, _)) r))
  val body = prepare(env, def-gamma(d), d.body)
  match d
    DefFun(_, _, args) -> d.with-body(closed(param-env(Penv(env, map/empty(), map/empty(), set/empty(), globs), args, map/empty()), owned-params(env, args), body))
    DefVal(x, tvs, ini, t) -> DefVal(x, tvs, ini, t, closed(Penv(env, map/empty(), map/empty(), set/empty(), globs), [], body))

// Bind what the pass would otherwise rewrite and process again: a borrowed argument of a call
// that is not `borrowable` and the scrutinee of a value destructuring that is not a variable;
// and name the binders of a value destructuring by their paths. A closure that captures
// a variable and a path below it (`v` and `v.f`) captures a new variable bound to `v.f` instead,
// so that the body holds a reference to each capture: otherwise `v.f` would be borrowed from `v`
// there, and the body would drop the reference of `v.f` and duplicate it again where it is used.
fun prepare(env: env, g: gamma, expr: vexpr): pc vexpr
  fun next(e: vexpr): pc vexpr
    descend-typed(env, g, fn(v) lams-typed(g, fn(g', b) prepare(env, g', b), v), fn(g', b) prepare(env, g', b), e)
  fun bind-val(stem: string, v: vval, k: (path) -> vexpr): pc vexpr
    val t = infer-v(env, g, v)
    val s = fresh(stem)
    prepare(env, g, Let(s, t, Ret(v), k(s)))
  match nested-captures(env, g, expr)
    Cons(x, _) ->
      val t = match g.lookup(x)
        Just(t) -> t
        Nothing -> q-fail("unknown variable " ++ x.show)
      val c = fresh("c")
      val renamed = descend-e(fn(p) p, fn(v) lams-v(fn(_, _, e) rename-path(x, c, e), v), fn(_, e) e, expr)
      match t
        V(vt) -> prepare(env, g, Let(c, vt, Ret(Var(x)), renamed))
        A -> q-fail("captured boxed variable " ++ x.show)
    Nil -> match expr
      Call(f, tys, vs) ->
        val bad = zip(list(0, vs.length - 1), zip(param-modes(env, f, vs.length), vs)).filter(fn((_, (m, v))) m == Borrowed && !borrowable(v))
        match bad
          Cons((i, (_, v)), _) -> bind-val("a", v, fn(s) Call(f, tys, vs.take(i) ++ [Var(s)] ++ vs.drop(i + 1)))
          Nil -> next(expr)
      _ -> match destruct-v-of(expr)
        Just(ds) -> match ds.scrut
          Var -> next(name-children(expr))
          v -> bind-val("s", v, fn(s) (ds.build)(Var(s), ds.alts.map(snd)))
        Nothing -> next(expr)

// the captures of the closures in the operands of an expression that are below another capture
// of the same closure (and not of a trivial type), and the captures below those. Only those with
// no capture below them are returned: renaming a capture renames the paths below it in the body,
// so the captures below it become captures of the new variable first.
fun nested-captures(env: env, g: gamma, expr: vexpr): div list<path>
  var capss := []
  descend-e(fn(p) p, fn(v) lams-v(fn(ps, r, e) { capss := capss ++ [fv-a(Lam(ps, r, e)).list]; e }, v), fn(_, e) e, expr)
  capss.flatmap fn(caps)
    val nested = caps.filter fn(x)
      prefixes(x).any(fn(p) caps.any(fn(c) c == p)) && (match g.lookup(x) { Just(t) -> !trivial-ty(env, t); Nothing -> False })
    caps.filter fn(x)
      Cons(x, prefixes(x)).any(fn(p) nested.any(fn(n) n == p)) && !caps.any(fn(c) prefixes(c).any(fn(p) p == x))

// the environment of the body of a function or recursive join point in that of the definition
fun param-env(pe: penv, ps: list<(path,mode,vtype)>, js: name-map<(list<mode>, list<path>)>): div penv
  Penv(pe.env, map/from-list(ps.map(fn((x, _, t)) (x, V(t)))), js, borrowed-roots(ps), pe.globs)

fun borrowed-roots(ps: list<(path,mode,vtype)>): set<name>
  set/from-list(ps.flatmap(fn((Path(r, _), m, _)) if m == Borrowed then [r] else []))

// The captures of a join point with the parameters `ps` and the body `e`: the topmost of the
// variables that the body uses besides its parameters (closed under in-scope alias prefixes), including the
// captures of the join points that it jumps to.
fun captures(pe: penv, ps: list<(path,mode,vtype)>, e: vexpr): div list<path>
  val free = fv-e(e).list.filter(fn(x) !ps.any(fn((p, _, _)) x.within(p)))
  val targets = jump-targets(e)
  val jumped = pe.joins.list.filter(fn((k, _)) targets.member(k)).flatmap(fn((_, (_, cs))) cs)
  topmost(uses-of(pe, free ++ jumped))

// A jump passes a capture owned where it can hold a reference, and borrowed otherwise.
fun capture-mode(pe: penv, x: path): div mode
  if ownable(pe, x) then Owned else Borrowed

fun owned-params(env: env, ps: list<(path,mode,vtype)>): div list<path>
  ps.filter(fn((_, m, t)) owning(m) && !trivial-ty(env, V(t))).map(fn((x, _, _)) x)

fun type-of-v(pe: penv, v: vval): pc vtype
  infer-v(pe.env, pe.gamma, v)

fun ty-of-var(pe: penv, x: path): pc ty
  match pe.gamma.lookup(x)
    Just(t) -> t
    Nothing -> q-fail("unknown variable " ++ x.show)

// ownership

// A variable needs references unless its type is trivial or it is persistent, and it can hold
// one unless its root is borrowed.
fun ownable(pe: penv, x: path): div bool
  !pe.borrowed.member(x.root) && !trivial-var(pe, x) && !persistent(pe, x)

// A variable below a binder of `[let-glob]` with the same blocks is persistent: it holds no
// reference, and an owned use of it needs no duplication.
fun persistent(pe: penv, Path(r, ss): path): bool
  pe.globs.member(r) && ss.all(same-block)

fun trivial-var(pe: penv, x: path): div bool
  match pe.gamma.lookup(x)
    Just(t) -> trivial-ty(pe.env, t)
    Nothing -> False

// Where the live set is `live`, the topmost ownable variables in it hold the references (see
// the top), and the variables below them are borrowed from them.
fun held(pe: penv, live: live, x: path): div bool
  ownable(pe, x) && !prefixes(x).any(fn(p) live.member(p))

// the variables that a use of `xs` needs (without those of a trivial type)
fun uses-of(pe: penv, xs: list<path>): div varset
  set/from-list(xs.flatmap(fn(x) if trivial-var(pe, x) then [] else Cons(x, alias-prefixes(pe, x))))

// An alias needs its pointer, up to the outermost alias in scope. A closure
// may capture a cast or a field without capturing the path it came from.
fun alias-prefixes(pe: penv, x: path): div list<path>
  prefixes(x).filter(fn(p) steps-from(p, x).all(keeps-ptr) && pe.gamma.contains-key(p))

// the variable whose reference a use of an alias takes
fun aliased(pe: penv, x: path): div path
  match alias-prefixes(pe, x)
    Cons(p, _) -> p
    Nil -> x

// the steps that keep the pointer of a boxed value (the binder is an alias)
fun keeps-ptr(s: step): bool
  match s
    SDeref -> True
    SCast -> True
    SRoll -> True
    SInjA -> True
    SRest -> True
    SLo -> True
    SHi -> True
    SWhnf -> True
    SDelay -> True
    _ -> False

// a set without `x` and its descendants (which follow it in `ord path`)
fun remove-within(x: path, s: varset): div varset
  s.after-while(x, fn(y) y.within(x)).foldl(s.remove(x), fn(acc, y) acc.remove(y))

// the topmost proper descendants of `z` in a set
fun top-below(z: path, s: varset): div list<path>
  tops(s.after-while(z, fn(y) y.within(z)))

// the variables of a set that are not below another one
fun topmost(s: varset): div list<path>
  tops(s.list)

// the paths of an ascending list that are not below an earlier one
fun tops(xs: list<path>): div list<path>
  match xs
    Cons(x, rest) -> Cons(x, tops(rest.drop-while(fn(y) y.within(x))))
    Nil -> Nil

fun pointer(t: ty): bool
  match t
    V(v) -> is-ptr(v)
    A -> True

// the children of a variable that are bound and not of a trivial type
fun children-of(pe: penv, z: path): div list<path>
  pe.gamma.after-while(z, fn(x) x.within(z)).filter(fn((x, t)) steps-from(z, x).length == 1 && !trivial-ty(pe.env, t)).map(fst)

// scope starts

// A body that nothing follows, which holds the variables `es` at its start.
fun closed(pe: penv, es: list<path>, e: vexpr): pc vexpr
  val (u, b) = perc-b(pe, set/empty(), e)
  enter(pe, u, es, b)

// The start of a scope with the live set `live`, where the variables `es` hold references.
// A live variable keeps its reference, one with live descendants hands it over to them
// (`settle`), and the others are dropped. The drops come first: dropping one can make another
// box unique when its fields are taken. Control never reaches `unreachable`, so nothing is
// dropped before it (also where it is bound by a `let`).
//
// A read defers these to its branches (see `body`): a leading read all of them, so that they
// come after the read; any other destructuring of a variable `x` the dead owners of `x`,
// so that a branch that does not use the descendants of `x` that are live in another one drops
// the owner instead of duplicating them first (in a nested match, for example).
fun enter(pe: penv, live: live, es: list<path>, b: body): pc vexpr
  fun unreachable(e: vexpr): bool
    match e
      Unreachable -> True
      Let(_, _, e1, _) -> unreachable(e1)
      _ -> False
  val zs = set/from-list(es).list.filter(fn(z) !live.member(z))
  val deferred = match b
    Read(x, leading) -> zs.filter(fn(z) leading || x.within(z))
    Done -> []
  val now = zs.filter(fn(z) !deferred.any(fn(d) d == z))
  val expr = build-body(b, deferred)
  if unreachable(expr) then expr
  else
    val expr' = now.filter(fn(z) used-in(z, live)).reverse.foldl(expr, fn(e, z) settle(pe, live, z, e))
    drop-names(pe, now.filter(fn(z) !used-in(z, live)), expr')

// The variable `z` is dead, but some of its descendants are live (an alias of `z` would make
// `z` live, see `uses-of`). A product hands its reference over to its fields (projecting those
// that are not bound), another non-pointer to its bound children. Otherwise its topmost live
// descendants are duplicated and `z` is dropped; or, if they are in the contents of a box on
// the way to them (an alias of `z` or `z` itself), the box is dropped instead, which drop
// specialization turns into a move of the duplicated descendants if the box is unique.
fun settle(pe: penv, live: live, z: path, body: vexpr): pc vexpr
  fun contents-on(x: path): maybe<path>
    val ss = steps-from(z, x)
    val ptrs = ss.take-while(keeps-ptr)
    match ss.drop(ptrs.length)
      Cons(SContents, _) -> Just((ptrs ++ [SContents]).foldl(z, child))
      _ -> Nothing
  val t = ty-of-var(pe, z)
  match t
    V(v as VProd) ->
      val fields = fields-at(z, v).filter(fn((_, _, s)) !trivial-ty(pe.env, V(s)))
      val missing = fields.filter(fn((y, _, _)) !pe.gamma.contains-key(y))
      val inner = enter(bind(pe, missing.map(fn((y, _, s)) (y, V(s)))), live, fields.map(fn((y, _, _)) y), Done(body))
      project-all(map/empty(), z, missing, inner)
    _ | !pointer(t) -> enter(pe, live, children-of(pe, z), Done(body))
    _ ->
      val xs = top-below(z, live)
      val ys = dups-of(pe, xs)
      val body' = match xs.flatmap(fn(x) contents-on(x).list)
        Cons(Path(r, ss), _) -> Drop(Path(r, ss.init), body)
        Nil -> drop-names(pe, [z], body)
      compose(ys.map(fn(y) fn(e) Dup(1, y, e)))(body')

// Discard variables using their types, expanding unboxed aggregates into moves. An
// aggregate whose children are bound is discarded by discarding its children. A product
// may have only one projection in scope, so expand its drop to cover all fields. A pointer
// is discarded through its longest bound alias that is not trivial, whose type shows the most
// of it.
fun drop-names(pe: penv, xs: list<path>, e: vexpr): pc vexpr
  fun longest-alias(x: path): div path
    val ys = pe.gamma.after-while(x, fn(y) y.within(x)).filter(fn((y, _)) steps-from(x, y).all(keeps-ptr) && !trivial-var(pe, y)).map(fst)
    Cons(x, ys).last.default(x)
  fun step(body: vexpr, x: path): pc vexpr
    val t = ty-of-var(pe, x)
    match t
      V(VCell) -> q-fail("a cell that is not filled: " ++ x.show)
      _ -> ()
    fun discard(): pc vexpr
      drop-value(fn(s) trivial-ty(pe.env, s), { fresh("d") }, scope-of(pe.gamma.keys), x, t, body)
    match t
      V(VProd) -> discard()
      _ -> match children-of(pe, x)
        ps as Cons | !pointer(t) -> drop-names(pe, ps, body)
        _ -> discard()
  xs.reverse.foldl(e, fn(body, x) step(body, longest-alias(x)))

// expressions

// An expression with duplications and drops, or a read: a destructuring of a variable, which
// can still take owners whose references end at its start, to end them in its branches
// instead (`enter`). `Read(x, leading, build)`: the scrutinee `x`, whether the read is a leading
// one (it only binds part of `x` for its body), and the expression with the deferred owners.
type body
  Done(e: vexpr)
  Read(x: path, leading: bool, k: (list<path>) -> pc vexpr)

fun build-body(b: body, d: list<path>): pc vexpr
  match b
    Done(e) -> e
    Read(_, _, k) -> k(d)

// `perc-b(pe, live, e)` inserts duplications and drops into `e`, after which the variables `live`
// are used. It returns the variables that `e` uses besides those, closed under in-scope alias prefixes.
fun perc-b(pe: penv, live: live, expr: vexpr): pc (varset, body)
  match read-of(expr)
    Just(x) -> perc-read(pe, live, x, expr)
    Nothing ->
      val (u, e) = perc-expr(pe, live, expr)
      (u, Done(e))

fun perc-e(pe: penv, live: live, expr: vexpr): pc (varset, vexpr)
  val (u, b) = perc-b(pe, live, expr)
  (u, build-body(b, []))

// the scrutinee of a destructuring of a variable that only reads it
fun read-of(expr: vexpr): maybe<path>
  match takes-contents(expr)
    Just -> Nothing
    Nothing -> scrut-var(expr)

// reads of part of a variable for the body (`[proj]`, `[bunbox]`, `[unscalar]`, and `[deref]`
// for an `[unscalar]`)
fun leading-read(expr: vexpr): bool
  match expr
    Proj(Var) -> True
    Unbox -> True
    Unscalar -> True
    Deref(Var, x, Unscalar(z)) -> x == z
    _ -> False

fun one(vs: list<vval>): vval
  match vs
    [v] -> v
    _ -> impossible("compiler/lidar/passes/perceus: expected one operand")

fun two(vs: list<vval>): (vval, vval)
  match vs
    [v, w] -> (v, w)
    _ -> impossible("compiler/lidar/passes/perceus: expected two operands")

fun perc-expr(pe: penv, live: live, expr: vexpr): pc (varset, vexpr)
  match expr
    Unreachable -> (set/empty(), expr)
    Ret(v) -> operation(pe, live, [(Owned, v)], fn(vs) Ret(one(vs)))
    // the duplications at the start of `e1` come before the `let`, so that it binds a value
    // where it can (such as a unique one)
    Let(x, t, e1, e2) ->
      val pe2 = bind(pe, [(x, V(t))])
      val (u2, e2') = perc-b(pe2, live, e2)
      val e2'' = enter(pe2, live.union(u2), owned-of(pe, [(x, V(t))]), e2')
      val u2' = remove-within(x, u2)
      val (u1, e1') = perc-e(pe, live.union(u2'), e1)
      (u1.union(u2'), hoist-dups(fn(e1'') Let(x, t, e1'', e2''), e1'))
    // a persistent root, which holds no reference
    LetGlob(x as Path(r, _), g, ts, e) ->
      val t = glob-type(pe.env, g, ts)
      val pe0 = bind(pe, [(x, V(t))])
      val pe' = pe0(borrowed = pe.borrowed.add(r))
      val (u, e') = perc-e(pe', live, e)
      (remove-within(x, u), LetGlob(x, g, ts, e'))
    Call(f, tys, vs) ->
      val (u, k, vs', ending) = consume(pe, live, zip(param-modes(pe.env, f, vs.length), vs))
      val call = Call(f, tys, vs')
      if ending.is-nil then (u, k(call))
      else
        val r = fresh("r")
        val t = result-of-call(pe, f, tys)
        (u, k(Let(r, t, call, enter(pe, live, ending, Done(Ret(Var(r)))))))
    Jump(j, ts, vs) ->
      val (ms, cs) = match pe.joins.lookup(j)
        Just(jc) -> jc
        Nothing -> q-fail("unknown join point " ++ j.show)
      val n = vs.length
      operation(pe, live, zip(ms, vs) ++ cs.map(fn(c) (capture-mode(pe, c), Var(c))), fn(ws) Jump(j, ts, ws.take(n)))
    App(f, vs) -> operation(pe, live, Cons((Owned, Var(f)), vs.map(fn(v) (Owned, v))), fn(ws) App(f, ws.drop(1)))
    Append(c, d) -> operation(pe, live, [(Unique, c), (Unique, d)], fn(ws) { val (c', d') = two(ws); Append(c', d') })
    Plug(c, v) -> operation(pe, live, [(Unique, c), (Owned, v)], fn(ws) { val (c', v') = two(ws); Plug(c', v') })
    CtxCopy(c) -> operation(pe, live, [(Owned, c)], fn(ws) CtxCopy(one(ws)))
    Memoize(c, d, i, v) -> operation(pe, live, [(Owned, c), (Owned, v)], fn(ws) { val (c', v') = two(ws); Memoize(c', d, i, v') })
    // a body that holds references to its captures, which every jump passes
    Join(j, tvs, ps, e1, e2) ->
      val cs = captures(pe, ps, e1)
      val pb = bind(pe, ps.map(fn((x, _, t)) (x, V(t))))
      val pe1 = pb(borrowed = borrowed-roots(ps).union(pe.borrowed))
      val e1' = closed(pe1, owned-params(pe.env, ps) ++ cs.filter(fn(c) ownable(pe, c)), e1)
      val js = pe.joins.set(j, (ps.map(fn((_, m, _)) m), cs))
      val (u, e2') = perc-e(pe(joins = js), live, e2)
      (u, Join(j, tvs, ps, e1', e2'))
    // closed bodies, in which only the group is in scope
    JoinRec(t, ds, e) ->
      val group : name-map<(list<mode>, list<path>)> = map/from-list(ds.map(fn(JoinDef(j, _, ps, _)) (j, (ps.map(fn((_, m, _)) m), []))))
      val ds' = ds.map(fn(jd) jd(body = closed(param-env(pe, jd.params, group), owned-params(pe.env, jd.params), jd.body)))
      val (u, e') = perc-e(pe(joins = group.union(pe.joins)), live, e)
      (u, JoinRec(t, ds', e'))
    Gen(tvs, e) ->
      val (u, e') = perc-e(pe, live, e)
      (u, Gen(tvs, e'))
    CastEv(u0, t, e) ->
      val (u, e') = perc-e(pe, live, e)
      (u, CastEv(u0, t, e'))
    Total(k, e) ->
      val pe' = bind(pe, [(k, V(VToken))])
      val (u, e') = perc-b(pe', live, e)
      (remove-within(k, u), Total(k, enter(pe', live.union(u), [k], e')))
    // the token moves into the test, and each branch owns its new token
    IfYielding(v, (k3, e3), (k2, e2)) ->
      fun token(k: path, e: vexpr): div branch
        Branch(bind(pe, [(k, V(VToken))]), [k], [k], e)
      val (u, es) = branches(pe, live, uses-of(pe, fv-v(v).list), [token(k3, e3), token(k2, e2)], [])
      match es
        [e3', e2'] -> (u, IfYielding(v, (k3, e3'), (k2, e2')))
        _ -> impossible("compiler/lidar/passes/perceus: two branches")
    CaseLit(v, alts, dflt) ->
      val (u, es) = branches(pe, live, uses-of(pe, fv-v(v).list), (alts.map(snd) ++ [dflt]).map(fn(e) Branch(pe, [], [], e)), [])
      (u, CaseLit(v, zip(alts.map(fst), es), es.last.default(dflt)))
    // `lazy` frees a unique cell: the cell becomes a credit, which `free` consumes
    IsUnique(x, e1, e2) ->
      val (u, es) = branches(pe, live, uses-of(pe, [x]), [Branch(pe(gamma = unique-gamma(pe.gamma, x)), [], [], e1), Branch(pe, [], [], e2)], [])
      match es
        [e1', e2'] -> (u, IsUnique(x, e1', e2'))
        _ -> impossible("compiler/lidar/passes/perceus: two branches")
    Free(r, e) ->
      val (u, e') = perc-e(pe, live, e)
      (u.union(uses-of(pe, [r]).difference(live)), Free(r, e'))
    // the box splits into its contents and its cell, which hold references in its place
    Lock(z, e) ->
      val g' = lock-gamma(pe.gamma, z)
      val pe' = pe(gamma = g')
      val kids = [child(z, SContents), child(z, SCredit)].filter(fn(x) g'.contains-key(x))
      val (u, e') = perc-b(pe', live, e)
      val uses = remove-within(z, u).union(uses-of(pe, [z]).difference(live))
      val owner = aliased(pe, z)
      if !(held(pe, live.union(uses), owner) && !used-in(owner, live)) then
        q-fail("lock of a box that is not owned: " ++ z.show)
      (uses, Lock(z, enter(pe', live.union(u), owned-of(pe', kids.flatmap(fn(x) g'.lookup(x).list.map(fn(t) (x, t)))), e')))
    // only Perceus inserts these
    Dup -> unexpected(expr)
    Drop -> unexpected(expr)
    IfFull -> unexpected(expr)
    UnboxRu -> unexpected(expr)
    CopyRu -> unexpected(expr)
    AllocRu -> unexpected(expr)
    // the binders of a destructuring of a value that is not a variable are roots that borrow it
    _ -> match destruct-v-of(expr)
      Just(ds) ->
        val v = ds.scrut
        val t = type-of-v(pe, v)
        val tss = alt-types(pe.env, V(t), expr)
        fun branch-of((xs, e): (list<path>, vexpr), ts: list<ty>): div branch
          val pb = pe(borrowed = set/from-list(xs.map(fn(Path(r, _)) r)).union(pe.borrowed))
          Branch(bind(pb, zip(xs, ts)), xs, [], e)
        val (u, es) = branches(pe, live, uses-of(pe, fv-v(v).list), zip(ds.alts, tss).map(fn((a, ts)) branch-of(a, ts)), [])
        (u, (ds.build)(v, es))
      Nothing -> q-fail("unexpected destructuring form")

fun unexpected(expr: vexpr): pc a
  q-fail("unexpected form before Perceus: " ++ expr.ppr)

// A read of `x`, whose branches end the owners deferred to it (`enter`); the descendants of
// these do not hold references.
fun perc-read(pe: penv, live: live, x: path, expr: vexpr): pc (varset, body)
  match destruct-a-of(expr)
    Just(ds) ->
      val t = ty-of-var(pe, x)
      val tss = alt-types(pe.env, t, expr)
      val (u, k) = branches-b(pe, live, uses-of(pe, [x]), zip(ds.alts, tss).map(fn(((xs, e), ts)) Branch(bind(pe, zip(xs, ts)), xs, [], e)))
      (u, Read(x, leading-read(expr), fn(d) (ds.build)(x, k(d))))
    Nothing -> match destruct-v-of(expr)
      Just(ds) ->
        val t = type-of-v(pe, Var(x))
        val tss = alt-types(pe.env, V(t), expr)
        val (u, k) = branches-b(pe, live, uses-of(pe, [x]), zip(ds.alts, tss).map(fn(((xs, e), ts)) Branch(bind(pe, zip(xs, ts)), xs, [], e)))
        (u, Read(x, leading-read(expr), fn(d) (ds.build)(Var(x), k(d))))
      Nothing -> q-fail("not a read: " ++ expr.ppr)

// the duplications at the start of an expression, before the rest of it
fun hoist-dups(k: kont, expr: vexpr): vexpr
  match expr
    Dup(n, x, e) -> Dup(n, x, hoist-dups(k, e))
    _ -> k(expr)

// branches

// A branch of a node: its environment, its binders, those of them that enter it with a
// reference (roots), and its body. The binders of a destructuring of a variable are below it.
struct branch
  benv: penv
  binders: list<path>
  roots: list<path>
  bbody: vexpr

// A node that inspects `scrut` and continues in one of its branches, after which the variables
// `live` are used. The variables that hold references at the node and are used only in some
// branches (or only by the node) end in the others, at their starts.
// The owners deferred to the node (`deferred`) end in the branches as well.
fun branches(pe: penv, live: live, scrut: varset, bs: list<branch>, deferred: list<path>): pc (varset, list<vexpr>)
  val (u, k) = branches-b(pe, live, scrut, bs)
  (u, k(deferred))

// the uses of a branching node, and its branches given the owners deferred to it
fun branches-b(pe: penv, live: live, scrut: varset, bs: list<branch>): pc (varset, (list<path>) -> pc list<vexpr>)
  val rs = bs.map(fn(b) perc-b(b.benv, live, b.bbody))
  val uses = unions(Cons(scrut.difference(live), zip(bs, rs).map(fn((b, (u, _))) b.binders.foldr(u, remove-within))))
  fun enter-all(d: list<path>): pc list<vexpr>
    zip(bs, rs).map(fn((b, (u, body))) enter(b.benv, live.union(u), ending-below(pe, live, uses, d) ++ b.roots, body))
  (uses, enter-all)

// The variables that hold references before a node with the uses `uses`, but not after it,
// with the owners `deferred` to the node, whose descendants do not hold references.
fun ending-below(pe: penv, live: live, uses: varset, deferred: list<path>): div list<path>
  val before = live.union(uses)
  deferred ++ uses.list.filter(fn(x) held(pe, before, x) && !deferred.any(fn(d) x.within(d)))

// duplications

// the variables among `xs` that need a reference to be duplicated
fun dups-of(pe: penv, xs: list<path>): pc list<path>
  xs.flatmap fn(x)
    val t = ty-of-var(pe, x)
    if trivial-ty(pe.env, t) || persistent(pe, x) then []
    else match t
      V(VCell) -> q-fail("duplication of a cell: " ++ x.show)
      _ -> [x]

fun dups(ys: list<path>): kont
  compose(ys.map(fn(y) fn(e) Dup(1, y, e)))

// values

// A node that consumes its owned operands, after which `live` is used.
fun operation(pe: penv, live: live, mvs: list<(mode,vval)>, build: (list<vval>) -> vexpr): pc (varset, vexpr)
  val (u, k, vs, ending) = consume(pe, live, mvs)
  if !ending.is-nil then q-fail("borrowed operands that are not used later: " ++ ending.map(show).join(", "))
  (u, k(build(vs)))

// The owned operands of a node, after which `live` is used, and its borrowed operands, which
// are used while it runs. Each variable that holds a reference before the node and is not used
// during or after it moves at one of its owned occurrences (`movers`); the other occurrences
// are duplicated. The live descendants of a variable that moves (those used during or after the
// node) are duplicated before. Returns the uses, the duplications, the operands, and the
// variables that hold references while the node runs but not after it.
fun consume(pe: penv, live: live, mvs: list<(mode,vval)>): pc (varset, kont, list<vval>, list<path>)
  val owned = mvs.flatmap(fn((m, v)) if owning(m) then occurrences(v) else [])
  val borrowed = uses-of(pe, mvs.flatmap(fn((m, v)) if m == Borrowed then occurrences(v) else []))
  val uses = uses-of(pe, owned).union(borrowed).difference(live)
  val during = live.union(borrowed)
  val moving = movers(pe, live.union(uses), during, owned)
  val ys = dups-of(pe, moving.keys.flatmap(fn(x) top-below(aliased(pe, x), during)))
  val (k, vs) = use-vals(pe, moving, mvs)
  val dk = dups(ys)
  (uses, fn(e) dk(k(e)), vs, borrowed.list.filter(fn(x) !live.member(x) && held(pe, during, x)))

// The owned occurrence (by its index) that moves the reference of each variable that holds one
// before a node (live set `before`) and is not used during or after it (`during`). A use of an
// alias takes the reference of the variable it is an alias of; the shortest alias moves, at
// its last occurrence.
fun movers(pe: penv, before: live, during: live, owned: list<path>): div map<path,int>
  fun later(old: (path, int), new: (path, int)): (path, int)
    if old.fst.steps.length < new.fst.steps.length then old else new
  val candidates = zip(list(0, owned.length - 1), owned).foldl(map/empty()) fn(m, (i, x))
    val a = aliased(pe, x)
    m.set(a, match m.lookup(a) { Just(old) -> later(old, (x, i)); Nothing -> (x, i) })
  map/from-list(candidates.list.filter(fn((z, _)) held(pe, before, z) && !during.member(z)).map(fn((_, xi)) xi))

fun use-vals(pe: penv, moving: map<path,int>, mvs: list<(mode,vval)>): pc (kont, list<vval>)
  var k : kont := (fn(e) e)
  var i := 0
  val vs = mvs.map fn((m, v))
    val (k', i', v') = use-val(pe, moving, m, i, v)
    val k0 = k
    k := (fn(e) k0(k'(e)))
    i := i'
    v'
  (k, vs)

// Variable occurrences in owned positions; closures capture their free variables.
fun occurrences(v: vval): div list<path>
  match v
    Var(x) -> [x]
    _ ->
      var acc := []
      descend-v(fn(a) { acc := acc ++ occurrences-a(a); a }, fn(w) { acc := acc ++ occurrences(w); w }, v)
      acc

fun occurrences-a(v: aval): div list<path>
  match v
    Lam -> fv-a(v).list
    _ ->
      var acc := []
      descend-a(fn(x) { acc := acc ++ [x]; x }, fn(b) { acc := acc ++ occurrences-a(b); b }, fn(w) { acc := acc ++ occurrences(w); w }, v)
      acc

fun use-val(pe: penv, moving: map<path,int>, m: mode, i: int, v: vval): pc (kont, int, vval)
  match m
    Borrowed -> (fn(e) e, i, v)
    _ -> match v
      Var(x) ->
        if moving.lookup(x) == Just(i) then (fn(e) e, i + 1, v)
        else (dups(dups-of(pe, [x])), i + 1, v)
      _ ->
        var k : kont := (fn(e) e)
        var j := i
        val v' = descend-v(fn(a) { val (k', j', w) = use-a(pe, moving, j, a); val k0 = k; k := (fn(e) k0(k'(e))); j := j'; w },
                           fn(w) { val (k', j', w') = use-val(pe, moving, Owned, j, w); val k0 = k; k := (fn(e) k0(k'(e))); j := j'; w' }, v)
        (k, j, v')

// A closure captures its free variables, and its body holds references to them and to its
// parameters (no capture is below another one, see `prepare`). Only the captures are in scope
// in the body (`lam-gamma`), so that its drops do not name aliases bound outside it.
fun use-a(pe: penv, moving: map<path,int>, i: int, v: aval): pc (kont, int, aval)
  match v
    Lam(ps, r, e) ->
      val caps = fv-a(v).list
      val inner = Penv(pe.env, lam-gamma(ps, e, pe.gamma), map/empty(), set/empty(), pe.globs)
      val own = caps.filter(fn(x) !trivial-var(pe, x) && !persistent(pe, x))
      val ys = dups-of(pe, zip(caps, list(i, i + caps.length - 1)).filter(fn((x, j)) moving.lookup(x) != Just(j)).map(fst))
      val e' = closed(inner, owned-params(pe.env, ps) ++ own, e)
      (dups(ys), i + caps.length, Lam(ps, r, e'))
    _ ->
      var k : kont := (fn(e) e)
      var j := i
      val v' = descend-a(fn(x) { j := j + 1; x },
                         fn(a) { val (k', j', w) = use-a(pe, moving, j, a); val k0 = k; k := (fn(e) k0(k'(e))); j := j'; w },
                         fn(w) { val (k', j', w') = use-val(pe, moving, Owned, j, w); val k0 = k; k := (fn(e) k0(k'(e))); j := j'; w' }, v)
      (k, j, v')

// a borrowed argument that needs no binding: an atom, or an upcast of one (the same pointer, as
// an argument of type `any`), which stays borrowed: binding it would own it, so a call of
// Lean's `isExclusiveUnsafe` would see the extra reference
fun borrowable(v: vval): bool
  match v
    Var -> True
    Lit -> True
    UnitV -> True
    Up(w) -> borrowable(w)
    _ -> False

fun result-of-call(pe: penv, f: name, tys: list<atype>): pc vtype
  match pe.env.sigs.lookup(f)
    Just(SigFun(tvs, _, _, r)) -> vtype/inst(tvs, tys, r)
    _ -> q-fail("unknown function " ++ f.show)

// environment

fun bind(pe: penv, bs: list<(path,ty)>): penv
  pe(gamma = bind-all(bs, pe.gamma))

fun owned-of(pe: penv, bs: list<(path,ty)>): div list<path>
  bs.filter(fn((_, t)) !trivial-ty(pe.env, t)).map(fst)

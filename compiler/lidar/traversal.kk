//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Traversals, structural queries and path operations for the typed IR.
//
// The one-level traversals take effectful callbacks, which run in the order of the operands and
// subexpressions. Upstream's are polymorphic in an `Applicative` (`Const` for folds, `Identity` for
// maps, `State` for passes that thread a name supply); here a fold accumulates into a local `var`,
// and a pass threads its state with an effect.
module compiler/lidar/traversal

import std/core/unsafe
import std/data/set
import compiler/common/name
import compiler/common/failure
import compiler/lidar/syntax

// the steps from the scrutinee of a `[case-open]` alternative for `c` to its binders: the
// fields of the product `v.C` (`[proj]`), or `v.C` itself if there is one field
pub fun open-steps(c: name, xs: list<path>): list<list<step>>
  match xs
    [_] -> [[SOpen(c)]]
    _ -> xs.map-indexed(fn(i, x) [SOpen(c), proj-step(i, x)])

// one-level traversals

// Names are operands, not values: a traversal must preserve their variable form.
// Lambda bodies are handled separately from the values directly inside a value.
pub fun descend-a(fnm: (path) -> e path, fa: (aval) -> e aval, fv: (vval) -> e vval, v: aval): e aval
  match v
    InjA(i, a, x) -> InjA(i, a, fa(x))
    Roll(a, x) -> Roll(a, fa(x))
    InjLazy(d, a, x) -> InjLazy(d, a, fa(x))
    Box(x) -> Box(fv(x))
    Scalar(x) -> Scalar(fv(x))
    OpenCon(c, ts, vs) -> OpenCon(c, ts, vs.map(fv))
    BoxAt(r, x) -> { val r' = fnm(r); BoxAt(r', fv(x)) }
    Fun -> v
    UnitA -> v
    Constant -> v
    Lam -> v

pub fun descend-v(fa: (aval) -> e aval, fv: (vval) -> e vval, v: vval): e vval
  match v
    Inj(i, t, x) -> Inj(i, t, fv(x))
    Tuple(vs) -> Tuple(vs.map(fv))
    Ptr(a, x) -> Ptr(a, fa(x))
    Pack(t, ts, x) -> Pack(t, ts, fv(x))
    TyApp(x, ts) -> TyApp(fv(x), ts)
    Up(x) -> Up(fv(x))
    Context(b, x) -> Context(b, fv(x))
    Some(x) -> Some(fv(x))
    Null -> v
    Hole -> v
    Var -> v
    UnitV -> v
    Lit -> v
    NoReuse -> v   // a description is not an operand

// the bodies of the lambdas in a value (but not in their bodies), with their parameters and
// result types
pub fun lams-v(f: (list<(path,mode,vtype)>, vtype, vexpr) -> <div|e> vexpr, v: vval): <div|e> vval
  lams-go-v(f, v)

fun lams-go-v(f: (list<(path,mode,vtype)>, vtype, vexpr) -> <div|e> vexpr, x: vval): <div|e> vval
  descend-v(fn(a) lams-go-a(f, a), fn(y) lams-go-v(f, y), x)

fun lams-go-a(f: (list<(path,mode,vtype)>, vtype, vexpr) -> <div|e> vexpr, a: aval): <div|e> aval
  match a
    Lam(ps, r, e) -> Lam(ps, r, f(ps, r, e))
    _ -> descend-a(fn(p) p, fn(b) lams-go-a(f, b), fn(y) lams-go-v(f, y), a)

// the operands and subexpressions of an expression, with the variables bound in each subexpression
pub fun descend-e(fnm: (path) -> e path, fv: (vval) -> e vval, fe: (list<path>, vexpr) -> e vexpr, expr: vexpr): e vexpr
  descend-b(fnm, fv, fn(bs, e) { val xs = bs.map(fst); (xs, fe(xs, e)) }, expr)

// `descendE` that also applies `fe` to the bodies of the lambdas in the operands, with their
// parameters
pub fun descend-all(fe: (list<path>, vexpr) -> <div|e> vexpr, expr: vexpr): <div|e> vexpr
  descend-e(fn(p) p, fn(v) lams-v(fn(ps, _, e) fe(ps.map(fn((x, _, _)) x), e), v), fe, expr)

// the subexpressions of an expression, in the order of `descendE`
pub fun subexprs(expr: vexpr): list<vexpr>
  var acc := Nil
  descend-e(fn(p) p, fn(v) v, fn(_, e) { acc := Cons(e, acc); e }, expr)
  acc.reverse

// Whether an expression has a `[total]` region, outside of its lambdas. Such an expression
// cannot be inlined into token-threaded code.
pub fun has-region(expr: vexpr): div bool
  match expr
    Total -> True
    _ -> expr.subexprs.any(fn(e) e.has-region)

// Like `descendE`, but each binder comes with its steps from the scrutinee, and `fb` gives new
// binders for a subexpression. The binders of a `let`, a dup, a join point, the credit of
// `[unbox-ru]` and `[copy-ru]`, the cell of `[lock]` and the tokens of `[if-yielding]` and
// `[total]` have no steps, and neither has that of `[unscalar]`, which copies the contents of
// a scalar.
pub fun descend-b(fnm: (path) -> e path, fv: (vval) -> e vval, fb: (list<(path,list<step>)>, vexpr) -> e (list<path>, vexpr), expr: vexpr): e vexpr
  fun plain(e: vexpr)
    fb([], e).snd
  fun params(ps: list<(path,mode,vtype)>, e: vexpr)
    val (xs, e') = fb(ps.map(fn((x, _, _)) (x, [])), e)
    (zip(xs, ps).map(fn((x', (_, m, t))) (x', m, t)), e')
  fun one(x: path, s: list<step>, e: vexpr)
    val (xs, e') = fb([(x, s)], e)
    match xs
      [x'] -> (x', e')
      _ -> impossible("compiler/lidar/traversal/descend-b: expecting one binder")
  match expr
    Ret(v) -> Ret(fv(v))
    Let(x, t, e1, e2) -> { val e1' = plain(e1); val (x', e2') = one(x, [], e2); Let(x', t, e1', e2') }
    LetGlob(x, g, ts, e) -> { val (x', e') = one(x, [], e); LetGlob(x', g, ts, e') }
    Unreachable -> expr
    Call(f, ts, vs) -> Call(f, ts, vs.map(fv))
    App(f, vs) -> { val f' = fnm(f); App(f', vs.map(fv)) }
    Proj(v, i, x, e) -> { val v' = fv(v); val (x', e') = one(x, [proj-step(i, x)], e); Proj(v', i, x', e') }
    CaseV(v, alts) ->
      val v' = fv(v)
      CaseV(v', alts.map(fn((i, x, e)) { val (x', e') = one(x, [inj-v-step(i, x)], e); (i, x', e') }))
    CaseA(v, alts, def) ->
      val v' = fnm(v)
      val alts' = alts.map(fn((i, x, e)) { val (x', e') = one(x, [inj-a-step(i, x)], e); (i, x', e') })
      val def' = match def
                   Just((x, e)) -> Just(one(x, [SRest], e))
                   Nothing -> Nothing
      CaseA(v', alts', def')
    SplitA(v, k, (x, e1), (y, e2)) -> { val v' = fnm(v); val lo = one(x, [SLo], e1); SplitA(v', k, lo, one(y, [SHi], e2)) }
    IfWhnf(v, (x, e1), (y, e2)) -> { val v' = fnm(v); val w = one(x, [SWhnf], e1); IfWhnf(v', w, one(y, [SDelay], e2)) }
    Deref(v, x, e) -> { val v' = fv(v); val (x', e') = one(x, [SDeref], e); Deref(v', x', e') }
    LetCast(v, b, x, e) -> { val v' = fv(v); val (x', e') = one(x, [SCast], e); LetCast(v', b, x', e') }
    Unroll(v, x, e) -> { val v' = fnm(v); val (x', e') = one(x, [SRoll], e); Unroll(v', x', e') }
    Unbox(v, x, e) -> { val v' = fnm(v); val (x', e') = one(x, [SContents], e); Unbox(v', x', e') }
    Unscalar(v, x, e) -> { val v' = fnm(v); val (x', e') = one(x, [], e); Unscalar(v', x', e') }
    Unpack(v, tvs, x, e) -> { val v' = fv(v); val (x', e') = one(x, [SPack], e); Unpack(v', tvs, x', e') }
    IsNull(v, n, (x, e)) -> { val v' = fv(v); val n' = plain(n); IsNull(v', n', one(x, [SSome], e)) }
    IfYielding(v, (k3, e3), (k2, e2)) -> { val v' = fv(v); val y = one(k3, [], e3); IfYielding(v', y, one(k2, [], e2)) }
    CaseLit(v, alts, def) -> { val v' = fv(v); val alts' = alts.map(fn((l, e)) (l, plain(e))); CaseLit(v', alts', plain(def)) }
    CaseOpen(v, alts, def) ->
      val v' = fnm(v)
      val alts' = alts.map(fn((c, xs, e)) { val (xs', e') = fb(zip(xs, open-steps(c, xs)), e); (c, xs', e') })
      CaseOpen(v', alts', plain(def))
    Gen(tvs, e) -> Gen(tvs, plain(e))
    Drop(x, e) -> { val x' = fnm(x); Drop(x', plain(e)) }
    Free(r, e) -> { val r' = fnm(r); Free(r', plain(e)) }
    Dup(n, x, e) -> { val x' = fnm(x); Dup(n, x', plain(e)) }
    IsUnique(x, e1, e2) -> { val x' = fnm(x); val e1' = plain(e1); IsUnique(x', e1', plain(e2)) }
    IfFull(r, e1, e2) -> { val r' = fnm(r); val e1' = plain(e1); IfFull(r', e1', plain(e2)) }
    UnboxRu(v, e) -> { val v' = fnm(v); val (_, e') = one(child(v, SCredit), [SCredit], e); UnboxRu(v', e') }
    CopyRu(v, r, e) -> { val v' = fnm(v); val (r', e') = one(r, [], e); CopyRu(v', r', e') }
    AllocRu(v, r, e) -> { val v' = fnm(v); val (r', e') = one(r, [], e); AllocRu(v', r', e') }
    Lock(z, e) -> { val z' = fnm(z); val (_, e') = one(child(z, SCredit), [SCredit], e); Lock(z', e') }
    Join(j, tvs, ps, e1, e2) -> { val (ps', e1') = params(ps, e1); Join(j, tvs, ps', e1', plain(e2)) }
    JoinRec(t, ds, e) ->
      val ds' = ds.map(fn(JoinDef(j, tvs, ps, e1)) { val (ps', e1') = params(ps, e1); JoinDef(j, tvs, ps', e1') })
      JoinRec(t, ds', plain(e))
    Jump(j, ts, vs) -> Jump(j, ts, vs.map(fv))
    Append(c, d) -> { val c' = fv(c); Append(c', fv(d)) }
    Plug(c, v) -> { val c' = fv(c); Plug(c', fv(v)) }
    CtxCopy(c) -> CtxCopy(fv(c))
    CastEv(u, t, e) -> CastEv(u, t, plain(e))
    Total(k, e) -> { val (k', e') = one(k, [], e); Total(k', e') }
    Memoize(c, d, k, v) -> { val c' = fv(c); Memoize(c', d, k, fv(v)) }

// the binder at a step from a variable
pub fun child(Path(x, ss): path, s: step): path
  Path(x, ss ++ [s])

// tag(z): the tag of the block of a box `z`, the alternative of a sum that it was reached
// through (`[case-a]`), or 0 if it is the only one
pub fun box-tag(Path(_, ss): path): int
  match ss.reverse
    Cons(SInjA(i, _), _) -> i
    _ -> 0

// the step to the alternative i of a `[case]` from its binder x, which names its constructor if
// it is a path to that alternative (`FromCore.valueAlt`): not if the scrutinee is not a variable
pub fun inj-v-step(i: int, Path(_, ss): path): step
  match ss.reverse
    Cons(SInjV(_, c), _) -> SInjV(i, c)
    _ -> SInjV(i, tag-con(i))

// the step to the field i of a product from its binder x, which names the field if it is a
// path to that field: not if the scrutinee is not a variable
pub fun proj-step(i: int, Path(_, ss): path): step
  match ss.reverse
    Cons(SField(_, f), _) -> SField(i, f)
    _ -> SField(i, pos-field(i))

// the step to the alternative i of a `[case-a]` from its binder x, which is a path to that
// alternative and so names its constructor (`FromCore.boxedAlt`)
pub fun inj-a-step(i: int, x: path): step
  match x.steps.reverse
    Cons(SInjA(_, c), _) -> SInjA(i, c)
    _ -> impossible("compiler/lidar/traversal/inj-a-step: the binder " ++ x.show ++ " is not an alternative")

// the other child of the parent of a child of a box
pub fun sibling(s: step): maybe<step>
  match s
    SContents -> Just(SCredit)
    SCredit -> Just(SContents)
    _ -> Nothing

// A child without a sibling is all of its parent (in its alternative), so a use of it is a use
// of the parent. A field of a product has siblings, as products have at least two fields where
// elaboration generates them (`[proj]`).
pub fun canonical(Path(x, ss): path): path
  fun has-sibling(s: step): bool
    match s
      SField -> True
      _ -> s.sibling.is-just
  Path(x, ss.reverse.drop-while(fn(s) !s.has-sibling).reverse)

// Whether the binder at a step from a variable has the same blocks: all but the contents and
// the block of a box and the fields of `[case-open]`. Below a persistent variable, these are
// persistent (see "Structural rules" in `Syntax`).
pub fun same-block(s: step): bool
  match s
    SContents -> False
    SCredit -> False
    SOpen -> False
    _ -> True

// `x` is `y` or one of its descendants
pub fun within(Path(x, ss): path, Path(y, ts): path): bool
  x == y && is-prefix-of(ts, ss)

// the steps from a variable to one of its descendants
pub fun steps-from(Path(_, ts): path, Path(_, ss): path): list<step>
  ss.drop(ts.length)

// The path of a binder with steps (`descendB`) from the scrutinee `scrutVar`; the other
// binders are roots.
pub fun path-of(z: maybe<path>, ss: list<step>): maybe<path>
  match ss
    Nil -> Nothing
    _ -> z.map(fn(x) ss.foldl(x, child))

// the fields of a product variable (`[proj]`), named by their paths
pub fun fields-at(x: path, t: vtype): list<(path,int,vtype)>
  match t
    VProd(fs) -> fs.map-indexed(fn(i, (f, s)) (child(x, SField(i, f)), i, s))
    _ -> []

// `[unbox-ru]` and `[lock]` of a box `z` take its contents out of its block and bind its
// block `z.credit`: the box and the body
pub fun takes-contents(expr: vexpr): maybe<(path, vexpr)>
  match expr
    UnboxRu(z, e) -> Just((z, e))
    Lock(z, e) -> Just((z, e))
    _ -> Nothing

// the variable that a destructuring form destructures
pub fun scrut-var(expr: vexpr): maybe<path>
  match expr.takes-contents
    Just((z, _)) -> Just(z)
    Nothing -> match expr.destruct-a-of
      Just(ds) -> Just(ds.scrut)
      Nothing -> match expr.destruct-v-of
        Just(Destruct(Var(z))) -> Just(z)
        _ -> Nothing

// the type arguments and arguments of each jump to a join point; jumps are never inside
// values, and an inner join of the same name shadows it (also in its body if it is recursive)
pub fun jumps(j: name, expr: vexpr): div list<(list<atype>, list<vval>)>
  match expr
    Jump(k, ts, vs) | k == j -> [(ts, vs)]
    Join(k, _, _, e1, _) | k == j -> jumps(j, e1)
    JoinRec(_, ds, _) | ds.any(fn(d) d.name == j) -> []
    _ ->
      var acc := Nil
      descend-e(fn(p) p, fn(v) v, fn(_, e) { acc := acc ++ jumps(j, e); e }, expr)
      acc

// the arguments of each jump to a join point
pub fun jump-args(j: name, expr: vexpr): div list<list<vval>>
  jumps(j, expr).map(snd)

// the join points that an expression jumps to (those `k` with `jumps k expr` non-empty), in one
// traversal; same shadowing as `jumps`
pub fun jump-targets(expr: vexpr): div set<name>
  match expr
    Jump(k) -> std/data/set/empty().add(k)
    Join(k, _, _, e1, e2) -> e1.jump-targets.union(e2.jump-targets.remove(k))
    JoinRec(_, ds, e) -> unions(Cons(e.jump-targets, ds.map(fn(d) d.body.jump-targets))).difference(from-list(ds.map(fn(d) d.name)))
    _ ->
      var acc := std/data/set/empty()
      descend-e(fn(p) p, fn(v) v, fn(_, e) { acc := acc.union(e.jump-targets); e }, expr)
      acc

// free variables

pub fun fv-a(v: aval): div set<path>
  match v
    Lam(ps, _, e) -> e.fv-e.difference(from-list(ps.map(fn((x, _, _)) x)))
    _ ->
      var acc := std/data/set/empty()
      descend-a(fn(p) { acc := acc.add(p); p }, fn(a) { acc := acc.union(a.fv-a); a }, fn(x) { acc := acc.union(x.fv-v); x }, v)
      acc

pub fun fv-v(v: vval): div set<path>
  match v
    Var(x) -> std/data/set/empty().add(x)
    _ ->
      var acc := std/data/set/empty()
      descend-v(fn(a) { acc := acc.union(a.fv-a); a }, fn(x) { acc := acc.union(x.fv-v); x }, v)
      acc

pub fun fv-e(expr: vexpr): div set<path>
  var acc := std/data/set/empty()
  descend-e(fn(p) { acc := acc.add(p); p }, fn(v) { acc := acc.union(v.fv-v); v },
            fn(xs, e) { acc := acc.union(e.fv-e.difference(from-list(xs))); e }, expr)
  acc

// the top-level functions and values that an expression refers to: those it calls, and its
// globals and functions as values
pub fun globals-e(expr: vexpr): div set<name>
  var acc := match expr
               Call(f) -> std/data/set/empty().add(f)
               LetGlob(_, x) -> std/data/set/empty().add(x)
               _ -> std/data/set/empty()
  descend-e(fn(p) p, fn(v) { acc := acc.union(v.globals-v); v }, fn(_, e) { acc := acc.union(e.globals-e); e }, expr)
  acc

pub fun globals-v(v: vval): div set<name>
  var acc := std/data/set/empty()
  descend-v(fn(a) { acc := acc.union(a.globals-a); a }, fn(x) { acc := acc.union(x.globals-v); x }, v)
  acc

pub fun globals-a(v: aval): div set<name>
  match v
    Fun(f) -> std/data/set/empty().add(f)
    Lam(_, _, e) -> e.globals-e
    _ ->
      var acc := std/data/set/empty()
      descend-a(fn(p) p, fn(a) { acc := acc.union(a.globals-a); a }, fn(x) { acc := acc.union(x.globals-v); x }, v)
      acc

// The free variables of an expression, given those of its subexpressions in the order of
// `descendE`. A pass that rebuilds an expression bottom-up can keep them as it goes, rather
// than calling `fvE`, which is quadratic in the length of a `let` chain.
pub fun fv-from(fvs: list<set<path>>, expr: vexpr): div set<path>
  var operands := std/data/set/empty()
  var binders := Nil
  descend-e(fn(p) { operands := operands.add(p); p }, fn(v) { operands := operands.union(v.fv-v); v }, fn(xs, e) { binders := Cons(xs, binders); e }, expr)
  unions(Cons(operands, zip(binders.reverse, fvs).map(fn((xs, fv)) fv.difference(from-list(xs)))))

// Whether `x` or a path below it is in a set of free variables. The paths below `x` follow it
// in `Ord Path`.
pub fun used-in(x: path, fvs: set<path>): bool
  match fvs.lookup-ge(x)
    Just(y) -> y.within(x)
    Nothing -> False

// the occurrences of the hole, except in nested contexts and closures (which do not bind it)
pub fun holes(v: vval): div int
  holes-v(v)

fun holes-v(x: vval): div int
  match x
    Hole -> 1
    Context -> 0
    _ ->
      var n := 0
      descend-v(fn(a) { n := n + holes-a(a); a }, fn(y) { n := n + y.holes-v; y }, x)
      n

fun holes-a(a: aval): div int
  match a
    Lam -> 0
    _ ->
      var n := 0
      descend-a(fn(p) p, fn(b) { n := n + b.holes-a; b }, fn(y) { n := n + holes-v(y); y }, a)
      n

// all bound variables (with repetitions)
pub fun binders-e(expr: vexpr): div list<path>
  var acc := Nil
  descend-e(fn(p) p, fn(v) { acc := acc ++ v.binders-v; v }, fn(xs, e) { acc := acc ++ xs ++ e.binders-e; e }, expr)
  acc

pub fun binders-a(v: aval): div list<path>
  match v
    Lam(ps, _, e) -> ps.map(fn((x, _, _)) x) ++ e.binders-e
    _ ->
      var acc := Nil
      descend-a(fn(p) p, fn(a) { acc := acc ++ a.binders-a; a }, fn(x) { acc := acc ++ x.binders-v; x }, v)
      acc

pub fun binders-v(v: vval): div list<path>
  var acc := Nil
  descend-v(fn(a) { acc := acc ++ a.binders-a; a }, fn(x) { acc := acc ++ x.binders-v; x }, v)
  acc

// destructuring forms: the scrutinee, the alternatives with their binders, and a rebuild function.
// Boxed scrutinees are names; unboxed scrutinees are values.
pub struct destruct<v>
  scrut: v
  alts: list<(list<path>, vexpr)>
  build: (v, list<vexpr>) -> vexpr

fun last-of(es: list<vexpr>): vexpr
  match es.last
    Just(e) -> e
    Nothing -> impossible("compiler/lidar/traversal: no alternatives")

fun head-of(es: list<vexpr>): vexpr
  match es
    Cons(e, _) -> e
    Nil -> impossible("compiler/lidar/traversal: no alternatives")

pub fun destruct-a-of(expr: vexpr): maybe<destruct<path>>
  match expr
    SplitA(v, k, (x, e1), (y, e2)) -> Just(Destruct(v, [([x], e1), ([y], e2)], fn(v', es) SplitA(v', k, (x, es.head-of), (y, es.last-of))))
    IfWhnf(v, (x, e1), (y, e2)) -> Just(Destruct(v, [([x], e1), ([y], e2)], fn(v', es) IfWhnf(v', (x, es.head-of), (y, es.last-of))))
    CaseA(v, alts, def) ->
      val dalts = alts.map(fn((_, x, e)) ([x], e)) ++ (match def { Just((x, e)) -> [([x], e)]; Nothing -> [] })
      Just(Destruct(v, dalts, fn(v', es) CaseA(v', zip(alts, es).map(fn(((i, x, _), e)) (i, x, e)), def.map(fn((x, _)) (x, es.last-of)))))
    Unroll(v, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Unroll(v', x, es.head-of)))
    Unbox(v, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Unbox(v', x, es.head-of)))
    Unscalar(v, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Unscalar(v', x, es.head-of)))
    CaseOpen(v, alts, def) ->
      Just(Destruct(v, alts.map(fn((_, xs, e)) (xs, e)) ++ [([], def)], fn(v', es) CaseOpen(v', zip(alts, es).map(fn(((c, xs, _), e)) (c, xs, e)), es.last-of)))
    _ -> Nothing

pub fun destruct-v-of(expr: vexpr): maybe<destruct<vval>>
  match expr
    Proj(v, i, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Proj(v', i, x, es.head-of)))
    CaseV(v, alts) -> Just(Destruct(v, alts.map(fn((_, x, e)) ([x], e)), fn(v', es) CaseV(v', zip(alts, es).map(fn(((i, x, _), e)) (i, x, e)))))
    Deref(v, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Deref(v', x, es.head-of)))
    LetCast(v, b, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) LetCast(v', b, x, es.head-of)))
    Unpack(v, tvs, x, e) -> Just(Destruct(v, [([x], e)], fn(v', es) Unpack(v', tvs, x, es.head-of)))
    IsNull(v, n, (x, e)) -> Just(Destruct(v, [([], n), ([x], e)], fn(v', es) IsNull(v', es.head-of, (x, es.last-of))))
    _ -> Nothing

// An alternative of a test with two alternatives (`[case]`, `[case-a]` or `[split-a]`), taken
// against the other one: whether it is the first, both alternatives, and the test with new
// bodies for them.
pub struct test-side
  test: vexpr
  first: bool
  taken: (path, vexpr)
  other: (path, vexpr)
  rebuild: (vexpr, vexpr) -> vexpr

pub fun test-sides(expr: vexpr): list<test-side>
  fun both(l: (path, vexpr), r: (path, vexpr), build: (vexpr, vexpr) -> vexpr): list<test-side>
    [TestSide(expr, True, l, r, build), TestSide(expr, False, r, l, fn(a, b) build(b, a))]
  match expr
    CaseV(v, [(i, x, a), (j, y, b)]) -> both((x, a), (y, b), fn(a', b') CaseV(v, [(i, x, a'), (j, y, b')]))
    CaseA(v, [(i, x, a), (j, y, b)], Nothing) -> both((x, a), (y, b), fn(a', b') CaseA(v, [(i, x, a'), (j, y, b')], Nothing))
    CaseA(v, [(i, x, a)], Just((y, b))) -> both((x, a), (y, b), fn(a', b') CaseA(v, [(i, x, a')], Just((y, b'))))
    SplitA(v, k, (x, a), (y, b)) -> both((x, a), (y, b), fn(a', b') SplitA(v, k, (x, a'), (y, b')))
    _ -> []

// The side of a test whose other alternative is `failure`, which does not use its binder:
// consecutive tests with one failure form a conjunction.
pub fun failing-to(failure: vexpr, expr: vexpr): div maybe<test-side>
  expr.test-sides.find fn(s)
    val (y, other) = s.other
    other == failure && !other.fv-e.list.any(fn(z) z.within(y))

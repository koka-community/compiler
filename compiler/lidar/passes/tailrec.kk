//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Tail calls within a group of functions become loops (right after Perceus).

  A function whose body calls itself in tail position becomes a recursive join point
  (`[join-rec]`) whose parameters are those of the function, with the same modes:

    fun f⟨ā⟩(x̄ :q̄ V̄) : W = e   ~>   fun f⟨ā⟩(ȳ :q̄ V̄) : W = join rec j⟨b̄⟩(x̄ :q̄ V̄) : W = e' in jump j[b̄](ȳ)

  where e' replaces the self tail calls `f[B̄](v̄)` of e by `jump j[B̄ restricted to b̄](v̄)`.
  The join point quantifies over the type parameters b̄ of f that the calls change (for
  polymorphic recursion). These must not occur in W (`[join-rec]` requires b̄ ∉ ftv(W)), so
  a call can only become a jump if it passes the parameters in W unchanged. The others stay
  those of f, so that `joinargs` can capture variables whose types mention them. The body
  of the function only has its parameters in scope, so the join point is closed.

  Functions f₁, ..., fₙ (n ≥ 2) that call each other in tail position share a worker, which
  takes the owned arguments of one of them as an unboxed sum, and whose group of join points
  has a body for each function:

    fun w⟨ā,b̄₁,...,b̄ₙ⟩(s :q ⊕ᵢ ⊗V̄ᵢ, z̄ :p̄ Ū) : W
      = join rec : W { j₁⟨c̄₁⟩(x̄₁ :q V̄₁, ȳ₁ :p̄ Ū₁) = e₁'; ...; jₙ⟨c̄ₙ⟩(x̄ₙ :q V̄ₙ, ȳₙ :p̄ Ūₙ) = eₙ' }
        in case s of { injᵢ y -> jump jᵢ[c̄ᵢ](y.field₀, ..., z̄) }
    inline fun fᵢ⟨āᵢ,b̄ᵢ⟩(x̄ᵢ :q V̄ᵢ, ȳᵢ :p̄ Ūᵢ) : Wᵢ = w[āᵢ,any,...,b̄ᵢ,...,any](injᵢ (x̄ᵢ), ȳᵢ)

  where eᵢ' replaces the tail calls to the functions of the group by jumps, as above. The
  parameters ȳᵢ, which the worker takes as its own z̄ (in their order, but in the join points
  at their positions among x̄ᵢ), are the borrowed ones and those that hold a token, which a sum
  cannot. The results Wᵢ and the types Ūᵢ are W and Ū up to a renaming of their type
  parameters āᵢ to ā, and the other type parameters b̄ᵢ of the functions are distinct; the
  other functions' are `any` in a wrapper. The parameters in the sum have the same mode q, the
  others the same modes p̄, and the results the same mode and `fip` annotation.
  The bodies are renamed apart, as the names of a definition are unique. The other calls
  to fᵢ stay calls of its wrapper, which is `inline` (even if fᵢ is `noinline`): C generation
  defines it in the header, where the C compiler can inline it into its callers.

  A worker whose sum of packed arguments has no valid C layout (a raw field inside the
  scanned prefix of another alternative, `layout/check-layout`) is not formed, so the group
  keeps its calls and each function loops only on its own tail calls. This differs from
  `Lidar.Passes.TailRec` upstream, which forms every worker; the reference compiler carries the
  same stopgap (typed-ref local patch) until upstream lays such sums out.
*/
module compiler/lidar/passes/tailrec

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lib/scc
import compiler/lidar/syntax
import compiler/lidar/types
import compiler/lidar/build
import compiler/lidar/layout
import compiler/lidar/traversal
import compiler/lidar/passes/common

// Upstream's partial selectors of `DefFun`: TailRec only takes functions (`shares-loops`).
fun def-args(d: def): list<(path,mode,vtype)>
  match d
    DefFun(args = a) -> a
    DefVal -> []

fun def-res(d: def): vtype
  match d
    DefFun(res = r) -> r
    DefVal(vtype = t) -> t

fun def-res-mode(d: def): mode
  match d
    DefFun(res-mode = q) -> q
    DefVal -> Owned

// the worker of a group of functions, named after its first one
fun loop-worker-name(n: name): name
  make-hidden-name("loop", n)

pub fun tailrec-program(prog: program): div program
  val sigs = prog.sigs
  val funs : name-map<def> = map/from-list(prog.defs.filter(shares-loops).map(fn(d) (d.name, d)))
  val sccs = scc(funs.values.map(fn(d) (d.name, mutual-calls(sigs, funs, d))))
  val groups = sccs.filter(fn(c) c.length >= 2).flatmap fn(c)
    val ds = prog.defs.filter(fn(d) c.any(fn(n) n == d.name))   // in program order
    val tvs = ds.flatmap(fn(d) d.params)
    val modes = ds.flatmap(fn(d) d.def-args.filter(packs).map(fn((_, m, _)) m))
    if tvs.length == tvs.nub.length && modes.nub.length <= 1 then [ds] else []
  fun packed-lays-out(w: def): div bool
    match w.def-args
      Cons((_, _, t), _) -> check-layout(layout(t)).is-nil
      Nil -> True
  val mutuals = groups.map(mutual).filter(fn((w, _)) packed-lays-out(w))
  val workers : name-map<def> = map/from-list(mutuals.flatmap(fn((w, vs)) match vs { Cons(v, _) -> [(v.name, w)]; Nil -> [] }))
  val wrappers : name-map<def> = map/from-list(mutuals.flatmap(fn((_, vs)) vs.map(fn(v) (v.name, v))))
  fun sig-of(w: def, fip: fip): sig
    match w
      DefFun(_, tvs, args, q, r) -> SigFun(tvs, args.map(fn((_, m, t)) (m, t)), q, r, fip)
      DefVal(_, tvs, _, t) -> SigVal(tvs, t)
  fun place(d: def): div list<def>
    workers.lookup(d.name).list ++ [match wrappers.lookup(d.name) { Just(v) -> v; Nothing -> tailrec-def(d) }]
  val new-sigs = mutuals.flatmap(fn((w, vs)) match vs { Cons(v, _) -> [(w.name, sig-of(w, fip-of(sigs, v.name)))]; Nil -> [] })
  prog(sigs = map/from-list(new-sigs).union(sigs), defs = prog.defs.flatmap(place))

fun tailrec-def(d: def): div def
  match d
    DefFun(f, tvs, args, q, res, body, inl, pa) -> if !args.all(fn((_, _, t)) mentioned-t(t).is-nil) then d else
      val (j, supply') = fresh-name-from("loop", fresh-for(d))
      // the type parameters that a loop over the body may quantify over
      val cands = loose([res], d)
      val body0 = tail-jumps(map/empty().set(f, (tvs, cands, j)), body)
      if body0 == body then d else
        var s := supply'
        val ys0 = args.map fn(_)
          val (p, s') = fresh-path-from("arg", s)
          s := s'
          p
        val ys = ys0.reverse   // the last parameter takes the first name
        val (bs, bodies) = restrict(j, cands, [body0])
        DefFun(f, tvs, zip(ys, args).map(fn((y, (_, m, t))) (y, m, t)), q, res,
               JoinRec(res, bodies.map(fn(e) JoinDef(j, bs, args, e)), Jump(j, bs.map(AVar), ys.map(Var))), inl, pa)
    _ -> d

// the type parameters of a function that are not in the given types
fun loose(ts: list<vtype>, d: def): div list<tvar>
  val fvs = ts.flatmap(ftv)
  d.params.filter(fn(a) !fvs.any(fn(b) a == b))

// restrict the jumps to `j` in the bodies to the candidates `cs` that some jump changes, which
// the join point quantifies over
fun restrict(j: name, cs: list<tvar>, bodies: list<vexpr>): div (list<tvar>, list<vexpr>)
  val js = bodies.flatmap(fn(b) jumps(j, b))
  val bs = zip(list(0, cs.length - 1), cs).filter(fn((i, c)) js.any(fn((ts, _)) match ts.drop(i) { Cons(t, _) -> !(t == AVar(c)); Nil -> True })).map(snd)
  fun keep(ts: list<atype>, vs: list<vval>): div vexpr
    Jump(j, zip(ts, cs).filter(fn((_, c)) bs.any(fn(b) b == c)).map(fst), vs)
  (bs, bodies.map(fn(b) subst-jump(j, keep, b)))

// Whether a function can share a worker: its parameters are not renamed.
fun shares-loops(d: def): div bool
  match d
    DefFun(_, _, args) -> args.all(fn((_, _, t)) mentioned-t(t).is-nil)
    DefVal -> False

// whether a parameter goes into the sum of a worker: the others (borrowed or holding a token)
// are parameters of the worker of their own
fun packs((_, m, t): (path,mode,vtype)): div bool
  m != Borrowed && !holds-token(t)

// the types that the functions of a worker's group share up to a renaming: the result and the
// parameters that the worker takes as its own
fun shared(d: def): div list<vtype>
  Cons(d.def-res, d.def-args.filter(fn(p) !packs(p)).map(fn((_, _, t)) t))

// the functions that a function calls in tail position, if they can share a worker: with the
// same shared types up to a renaming of their type parameters, which the call passes unchanged
fun mutual-calls(sigs: sigs, funs: name-map<def>, d: def): div list<name>
  fun own-modes(x: def): div list<mode>
    x.def-args.filter(fn(p) !packs(p)).map(fn((_, m, _)) m)
  var calls := []
  tail-calls(fn(g, tys, vs) { calls := calls ++ [(g, tys)]; Call(g, tys, vs) }, d.body)
  fun can-share((g, tys): (name, list<atype>)): div list<name>
    match funs.lookup(g)
      Just(e) ->
        if tys.length == e.params.length && fip-of(sigs, g) == fip-of(sigs, d.name) && e.def-res-mode == d.def-res-mode
           && own-modes(e) == own-modes(d) && renaming(shared(e), shared(d)).is-just
           && zip(shared(e).map(fn(t) vtype/inst(e.params, tys, t)), shared(d)).all(fn((s, t)) vtype/alpha-eq(s, t))
          then [g] else []
      Nothing -> []
  calls.flatmap(can-share).nub

// the renaming of the type variables of `ts` that gives `us`
fun renaming(ts: list<vtype>, us: list<vtype>): div maybe<map<tvar,tvar>>
  val xs = ts.flatmap(ftv).nub
  val bs = us.flatmap(ftv).nub
  val sub : sub = map/from-list(zip(xs, bs.map(AVar)))
  if xs.length == bs.length && ts.length == us.length && zip(ts.map(fn(t) vtype/subst(sub, t)), us).all(fn((s, u)) vtype/alpha-eq(s, u))
    then Just(map/from-list(zip(xs, bs))) else Nothing

// the worker of a group of functions, and their wrappers
fun mutual(ds: list<def>): div (def, list<def>)
  val d1 = match ds
    Cons(d, _) -> d
    Nil -> impossible("compiler/lidar/passes/tailrec/mutual: an empty group")
  val res = d1.def-res
  val w = loop-worker-name(d1.name)
  val q = (ds.flatmap(fn(d) d.def-args.filter(packs).map(fn((_, m, _)) m)) ++ [Owned]).head.default(Owned)
  // the shared type parameters (those of the first function), then the others
  val wtvs = shared(d1).flatmap(ftv).nub
  fun others(d: def): div list<tvar>
    loose(shared(d), d)
  val tvs = wtvs ++ ds.flatmap(others)
  val sigmas = ds.map(fn(d) renaming(shared(d), shared(d1)).default(map/empty()))
  // the parameters and bodies with the type parameters of the worker, those after the first
  // renamed apart
  var supply := NameSupply(0, unions(ds.map(fn(d) fresh-for(d).used)))
  fun fresh-path(stem: string)
    val (p, s') = fresh-path-from(stem, supply)
    supply := s'
    p
  fun apart(i: int, d: def, sigma: map<tvar,tvar>)
    val sub : sub = sigma.map(fn(b) AVar(b))
    val ps = d.def-args.map(fn((x, m, t)) (x, m, vtype/subst(sub, t)))
    val body = subst-types-e(sub, d.body)
    if i == 0 then (ps, body)
    else
      val ys = ps.map(fn(_) fresh-path("x"))
      val body' = clone-e({ fresh-path("x") }, rename-e(map/from-list(zip(ps.map(fn((x, _, _)) x), ys)), body))
      (zip(ps, ys).map(fn(((_, m, t), y)) (y, m, t)), body')
  val renamed = zip(list(0, ds.length - 1), zip(ds, sigmas)).map(fn((i, (d, sigma))) apart(i, d, sigma))
  val js = ds.map fn(_)
    val (n, s') = fresh-name-from("loop", supply)
    supply := s'
    n
  val s = fresh-path("args")
  val own-args = d1.def-args.filter(fn(p) !packs(p))
  val zs = own-args.map(fn(_) fresh-path("arg"))
  // the parameters that the worker takes as its own
  val own = zip(zs, own-args).map(fn((z, (_, m, t))) (z, m, t))
  // the type parameters of each function in the worker, and those its join may quantify over
  val targets = map/from-list(zip(ds, zip(sigmas, js)).map(fn((d, (sigma, j))) (d.name, (d.params.map(fn(a) sigma.lookup(a).default(a)), others(d), j))))
  val (css, bodies) = zip(ds, js).foldr((Nil, renamed.map(fn((_, body)) tail-jumps(targets, body)))) fn((d, j), (cs, bs))
    val (c, bs') = restrict(j, others(d), bs)
    (Cons(c, cs), bs')
  val points = zip(zip(js, css), zip(renamed, bodies)).map(fn(((j, c), ((ps, _), body))) JoinDef(j, c, ps, body))
  val sum-t = VSum(zip(list(0, points.length - 1), points).map(fn((i, p)) (tag-con(i), prod-v(p.params.filter(packs).map(fn((_, _, t)) t)))))
  // the entry of an alternative: its fields and the worker's own parameters are the arguments
  fun enter(i: int, j: name, p: join-def): div (int, path, vexpr)
    val y = child(s, SInjV(i, tag-con(i)))
    val packed = p.params.filter(packs).map(fn((_, _, t)) t)
    val fields = if packed.length > 1 then fields-at(y, prod-v(packed)) else []
    val vals = if packed.length == 1 then [Var(y)] else fields.map(fn((x, _, _)) Var(x))
    val jump = Jump(j, p.tvars.map(AVar), interleave(p.params, vals, own.map(fn((z, _, _)) Var(z))))
    (i, y, fields.foldr(jump, fn((x, k, _), e) Proj(Var(y), k, x, e)))
  fun wrapper(i: int, d: def): div def
    val sigma = sigmas.drop(i).head.default(map/empty())
    val inverse : map<tvar,tvar> = map/from-list(sigma.list.map(fn((a, b)) (b, a)))
    val tys = wtvs.map(fn(b) AVar(inverse.lookup(b).default(b)))
              ++ zip(list(0, ds.length - 1), ds).flatmap(fn((k, e)) others(e).map(fn(a) if k == i then AVar(a) else at-any))
    val args = d.def-args.filter(packs).map(fn((x, _, _)) Var(x))
    val call = Call(w, tys, Cons(Inj(i, vtype/inst(tvs, tys, sum-t), prod-val(args)), d.def-args.filter(fn(p) !packs(p)).map(fn((x, _, _)) Var(x))))
    match d
      DefFun(f, ps, as0, q0, r0, _, _, pa) -> DefFun(f, ps, as0, q0, r0, call, InlineAlways, pa)
      DefVal -> d
  val entries = zip(list(0, points.length - 1), zip(js, points)).map(fn((i, (j, p))) enter(i, j, p))
  (DefFun(w, tvs, Cons((s, q, sum-t), own), d1.def-res-mode, res, JoinRec(res, points, CaseV(Var(s), entries)), InlineAuto, passes-of(d1)),
   zip(list(0, ds.length - 1), ds).map(fn((i, d)) wrapper(i, d)))

// the arguments of parameters, taken from the first list for those in a sum and from the second
// for the others
fun interleave(ps: list<(path,mode,vtype)>, xs: list<a>, ys: list<a>): div list<a>
  match ps
    Cons(p, ps') ->
      if packs(p) then match xs
        Cons(x, xs') -> Cons(x, interleave(ps', xs', ys))
        Nil -> []
      else match ys
        Cons(y, ys') -> Cons(y, interleave(ps', xs, ys'))
        Nil -> []
    Nil -> []

// replace the tail calls to the functions of `points` by jumps to their join points, with the
// type parameters of the functions in the join and those that the join may quantify over:
// the calls must pass the others unchanged
fun tail-jumps(points: name-map<(list<tvar>, list<tvar>, name)>, expr: vexpr): div vexpr
  fun call(g: name, tys: list<atype>, vs: list<vval>): div vexpr
    match points.lookup(g)
      Just((tvs, bs, j)) ->
        val in-b = fn(a: tvar) bs.any(fn(b) b == a)
        if tys.length == tvs.length && zip(tvs, tys).all(fn((a, ty)) in-b(a) || ty == AVar(a))
          then Jump(j, zip(tvs, tys).filter(fn((a, _)) in-b(a)).map(snd), vs)
          else Call(g, tys, vs)
      Nothing -> Call(g, tys, vs)
  tail-calls(call, expr)

// apply a function to the calls in tail position
fun tail-calls(f: (name, list<atype>, list<vval>) -> <div|e> vexpr, expr: vexpr): <div|e> vexpr
  match expr
    Call(g, tys, vs) -> f(g, tys, vs)
    // not in tail position
    Let(x, t, e1, e2) -> Let(x, t, e1, tail-calls(f, e2))
    Gen -> expr
    CastEv -> expr
    Total -> expr
    JoinRec(t, ds, e) -> JoinRec(t, ds, tail-calls(f, e))
    _ -> descend-e(fn(p) p, fn(v) v, fn(_, e) tail-calls(f, e), expr)

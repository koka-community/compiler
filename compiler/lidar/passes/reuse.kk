//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Drop-guided reuse (after Perceus).

  A drop of a box that is a heap block becomes a drop-reuse: if the box was unique,
  its fields are dropped and its block is kept as a reuse credit (`drop-reuse`). A
  `free` of a credit (from drop specialization) keeps the credit instead. A box of the same
  size that is allocated in the continuation of the drop uses that block. A credit
  that is used in some branch of a case is freed in the other branches.
  Credit descriptions follow payload destructuring and credit aliases, allowing
  code generation to specialize `box@r` by omitting unchanged field stores.
  Closures get no credits. The body of a join point (which runs at most once) asks
  its jumps for the credits it needs as extra parameters: an allocation that finds
  no credit adds one. A jump passes an available credit of each size, or an empty one.
  Drop specialization reserves its own block for its join body: if used, the unique branch
  passes that block and the shared branch passes an empty credit, never an unrelated outer
  credit. If unused, the block is still freed before the jump.
  Other credit parameters get a description when their nonempty arguments agree on it.
  The body of a recursive join point, like a closure, gets no credits from its jumps.
  A uniqueness test gives its unique branch priority: its shared branch may use incoming
  credits only where the unique branch uses them too, and may not ask for more. Otherwise
  a shared-only fallback could spend an outer credit and free it on the unique path.
  A join body asks for its credits before its jumps are seen, so all of them may pass empty
  ones. Such credits are removed at the end (`empty-credits`).
*/
module compiler/lidar/passes/reuse

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/passes/common

// credits with the size of their block
alias credits = list<(path,int)>

// `re-joins`: the sizes of the credits that each join point in scope asks for
struct renv
  re-env: env
  re-gamma: gamma
  re-joins: name-map<list<int>>
  re-ask: bool

// `rs-credits`: the available credits, newest first;
// `rs-asked`: in the body of a join point, the credits that it asks for;
// `rs-passed`: for each credit that a join point asks for, the descriptions of the credits
// that its jumps pass (not the empty ones)
struct rstate
  rs-uniq: name-supply
  rs-credits: credits
  rs-asked: maybe<credits>
  rs-passed: name-map<list<list<maybe<contents>>>>

// `M REnv RS`
alias ru = <m-reader<renv>,m-state<rstate>,qfail,div>

fun fresh(): ru path
  val s : rstate = get()
  val (x, u) = fresh-path-from("ru", s.rs-uniq)
  put(s(rs-uniq = u))
  x

fun credits(): ru credits
  get().rs-credits

fun set-credits(cs: credits): ru ()
  val s : rstate = get()
  put(s(rs-credits = cs))

fun asked(): ru credits
  get().rs-asked.default([])

// use up a credit
fun spend(r: path): ru ()
  set-credits(credits().filter(fn((r', _)) r' != r))

fun has-credit(cs: credits, r: path): bool
  cs.any(fn((r', _)) r' == r)

// the credits of the first list without (one occurrence of each of) those of the second
fun minus(xs: credits, ys: credits): credits
  ys.foldl(xs, fn(acc, (y, m)) remove-first(acc, y, m))

fun remove-first(xs: credits, y: path, m: int): credits
  match xs
    Cons((x, n), xs') -> if x == y && n == m then xs' else Cons((x, n), remove-first(xs', y, m))
    Nil -> Nil

// a credit for a block of n bytes: an available one, or one asked for by a join point body
fun take-credit(n: int): ru maybe<path>
  match credits().filter(fn((_, m)) m == n)
    Cons((r, _), _) ->
      spend(r)
      Just(r)
    Nil ->
      val can-ask = ask().re-ask
      val mb-asked = if can-ask then get().rs-asked else Nothing
      match mb-asked
        Just(xs) ->
          val r = fresh()
          val s : rstate = get()
          put(s(rs-asked = Just(xs ++ [(r, n)])))
          Just(r)
        Nothing -> Nothing

// closures start without credits; a join point body may ask for them
fun scope(asks0: maybe<credits>, action: () -> ru a): ru (a, maybe<credits>)
  val s : rstate = get()
  put(s(rs-credits = [], rs-asked = asks0))
  val re : renv = ask()
  val re' = re(re-ask = True)
  val x = local(fn(_) re', action)
  val s' : rstate = get()
  put(s'(rs-credits = s.rs-credits, rs-asked = s.rs-asked))
  (x, s'.rs-asked)

// Reuse in the definitions that do not opt out of it.
pub fun reuse-program(prog: program): div (program, list<string>)
  val env = env-of(prog)
  fun reuse-def(d: def): <qfail,div> vexpr
    if !passes-of(d).pass-reuse then d.body
    else match eval-m({ ru-e(d.body) }, Renv(env, def-gamma(d), map/empty(), True), Rstate(fresh-for(d), [], Nothing, map/empty()))
      Left(err) -> q-fail(err)
      Right(e) -> empty-credits(e)
  per-body(reuse-def, prog)

fun bind(bs: list<(path,ty)>, action: () -> ru a): ru a
  val re : renv = ask()
  val re' = re(re-gamma = bind-all(bs, re.re-gamma))
  local(fn(_) re', action)

fun with-gamma(g: gamma, action: () -> ru a): ru a
  val re : renv = ask()
  val re' = re(re-gamma = g)
  local(fn(_) re', action)

fun with-joins(js: name-map<list<int>>, action: () -> ru a): ru a
  val re : renv = ask()
  val re' = re(re-joins = js)
  local(fn(_) re', action)

fun type-of-v(v: vval): ru vtype
  val re : renv = ask()
  infer-v(re.re-env, re.re-gamma, v)

fun type-of-name(x: path): ru ty
  infer-var(ask().re-gamma, x)

// expressions

fun ru-e(expr: vexpr): ru vexpr
  match destruct-v-of(expr)
    Just(ds) ->
      val t = type-of-v(ds.scrut)
      val env = ask().re-env
      val tss = alt-types(env, V(t), expr)
      val v = ru-v(ds.scrut)
      val es = branches(zip(ds.alts, tss).map(fn(((xs, e), ts)) (zip(xs, ts), e)))
      (ds.build)(v, es)
    Nothing -> match destruct-a-of(expr)
      Just(ds) ->
        val t = type-of-name(ds.scrut)
        val env = ask().re-env
        val tss = alt-types(env, t, expr)
        val es = branches(zip(ds.alts, tss).map(fn(((xs, e), ts)) (zip(xs, ts), e)))
        (ds.build)(ds.scrut, es)
      Nothing -> ru-other(expr)

fun ru-other(expr: vexpr): ru vexpr
  fun plain()
    descend-e(fn(p) p, ru-v, fn(_, e) ru-e(e), expr)
  match expr
    Let(x, t, e1, e2) ->
      val e1' = ru-e(e1)
      // Keep descriptions that are still in scope through credit aliases.
      val re : renv = ask()
      val t' = match t
                 VReuse(_, _, Nothing) -> infer-e(re.re-env, re.re-gamma, no-joins, e1')
                 _ -> t
      Let(x, t', e1', bind([(x, V(t'))], { ru-e(e2) }))
    LetGlob(x, g, ts, e) ->
      val t = glob-type(ask().re-env, g, ts)
      LetGlob(x, g, ts, bind([(x, V(t))], { ru-e(e) }))
    IfYielding(v, (k3, e3), (k2, e2)) ->
      match branches([([(k3, V(VToken))], e3), ([(k2, V(VToken))], e2)])
        [e3', e2'] -> IfYielding(v, (k3, e3'), (k2, e2'))
        _ -> impossible("compiler/lidar/passes/reuse: two branches")
    Join(j, tvs, ps, e1, e2) -> match spec-join(j, tvs, ps, e2)
      Just((z, u, u', s)) -> ru-spec-join(j, z, u, u', s, e1)
      Nothing ->
        val (e1', xs) = scope(Just([]), { bind(ps.map(fn((x, _, t)) (x, V(t))), { ru-e(e1) }) })
        finish-join(j, tvs, ps, e1', xs.default([]), e2)
    JoinRec(t, ds, e) ->
      val group : name-map<list<int>> = map/from-list(ds.map(fn(d) (d.name, [])))
      fun one(d: join-def): ru join-def
        val (e1, _) = scope(Nothing, { with-joins(group, { bind(d.params.map(fn((x, _, t')) (x, V(t'))), { ru-e(d.body) }) }) })
        JoinDef(d.name, d.tvars, d.params, e1)
      val ds' = ds.map(one)
      val js = group.union(ask().re-joins)
      JoinRec(t, ds', with-joins(js, { ru-e(e) }))
    Jump(j, ts, vs) ->
      val vs' = vs.map(ru-v)
      val ns = ask().re-joins.lookup(j).default([])
      val rs = ns.map(take-credit)
      val g = ask().re-gamma
      fun described(r: path): list<maybe<contents>>
        match g.lookup(r)
          Just(V(VReuse(_, _, d))) -> [d]
          _ -> [Nothing]
      val new = rs.map(fn(mr) match mr { Just(r) -> described(r); Nothing -> [] })
      val s : rstate = get()
      val passed = match s.rs-passed.lookup(j)
                     Just(old) -> zipwith(new, old, fn(a, b) a ++ b)
                     Nothing -> new
      put(s(rs-passed = s.rs-passed.set(j, passed)))
      Jump(j, ts, vs' ++ zip(rs, ns).map(fn((mr, n)) match mr { Just(r) -> Var(r); Nothing -> NoReuse(n, Nothing) }))
    CaseLit(v, alts, def) ->
      val es = branches((alts.map(snd) ++ [def]).map(fn(e) ([], e)))
      CaseLit(v, zip(alts.map(fst), es), es.last.default(def))
    Drop(x, e) ->
      val g = ask().re-gamma
      val env = ask().re-env
      match infer-var(g, x)
        V -> Drop(x, ru-e(e))   // a context, whose block is not reused
        A(a) -> match run-q({ reuse-size(box-contents(a)) })
          Right(n) ->
            val r = fresh()
            offer(r, n, fn(e') drop-reuse(x, r, n, e'), fn(e') Drop(x, e'), e)
          // A single-constructor datatype (such as FIP padding) can hide
          // a reusable box. Unrolling transfers ownership without copying.
          Left -> match run-q({ unrolled-box(env, a) })
            Right(Just(b)) ->
              val y = child(x, SRoll)
              val body = bind([(y, A(b))], { ru-e(Drop(y, e)) })
              reuse-children(scope-of(g.keys), Unroll(x, y, body))
            _ -> Drop(x, ru-e(e))
    Free(r, e) -> match type-of-name(r)
      V(VReuse(_, n, _)) -> offer(r, n, fn(e') e', fn(e') Free(r, e'), e)
      _ -> q-fail("free of a non-credit: " ++ r.show)
    IsUnique(x, e1, e2) ->
      val g = ask().re-gamma
      match branch-actions-with(True, [{ with-gamma(unique-gamma(g, x), { ru-e(e1) }) }, { shared-drop(x, e2) }])
        [e1', e2'] -> IsUnique(x, e1', e2')
        _ -> impossible("compiler/lidar/passes/reuse: two branches")
    IfFull(r, e1, e2) ->
      match branches([([], e1), ([], e2)])
        [e1', e2'] -> IfFull(r, e1', e2')
        _ -> impossible("compiler/lidar/passes/reuse: two branches")
    UnboxRu(v, e) ->
      val g' = unbox-ru-gamma(ask().re-gamma, v)
      UnboxRu(v, with-gamma(g', { ru-e(e) }))
    CopyRu(z, r, e) ->
      val g' = copy-ru-gamma(ask().re-gamma, z, r)
      CopyRu(z, r, with-gamma(g', { ru-e(e) }))
    AllocRu(z, r, e) ->
      val g' = alloc-ru-gamma(ask().re-gamma, z, r)
      AllocRu(z, r, with-gamma(g', { ru-e(e) }))
    Lock(z, e) ->
      val g' = lock-gamma(ask().re-gamma, z)
      Lock(z, with-gamma(g', { ru-e(e) }))
    Total(k, e) -> Total(k, bind([(k, V(VToken))], { ru-e(e) }))
    Dup(n, x, e) -> Dup(n, x, ru-e(e))
    // destructuring forms are handled by `ru-e`
    _ -> plain()

// the body of a single-constructor datatype, if it is a box of a reusable size
fun unrolled-box(env: env, a: atype): <div,qfail> maybe<atype>
  val b = data-body(env, a)
  match b
    ABox(s) ->
      reuse-size(s)
      Just(b)
    _ -> Nothing

// The join point of a drop specialization (`passes/dropspec`): its block `z`, the unique branch
// and that branch passing the freed block, and the shared branch.
fun spec-join(j: name, tvs: list<tvar>, ps: list<(path,mode,vtype)>, entry: vexpr): div maybe<(path, vexpr, vexpr, vexpr)>
  match (tvs, ps, entry)
    (Nil, Nil, IsUnique(z, u, s)) -> match u
      UnboxRu(z') -> if z != z' || !shared-jump(j, z, s) then Nothing else match pass-freed(j, child(z, SCredit), u)
        Just(u') -> Just((z, u, u', s))
        Nothing -> Nothing
      _ -> Nothing
    _ -> Nothing

fun ru-spec-join(j: name, z: path, u: vexpr, u': vexpr, s: vexpr, e: vexpr): ru vexpr
  val g = ask().re-gamma
  val contents = box-contents(infer-a-var(g, z))
  val n = reuse-size(contents)
  val r = fresh()
  val desc = Just(Contents(Just(box-tag(z)), Just(Var(child(z, SContents))), contents))
  val t = VReuse(MaybeEmpty, n, desc)
  fun body()
    set-credits([(r, n)])
    val b = ru-e(e)
    val used = !credits().has-credit(r)
    (b, used)
  val ((e', used), xs) = scope(Just([]), { bind([(r, V(t))], body) })
  val ps = if used then [(r, Owned, t)] else []
  val entry = if used then IsUnique(z, u', subst-jump(j, fn(ts, vs) Jump(j, ts, vs ++ [NoReuse(n, desc)]), s))
              else IsUnique(z, u, s)
  finish-join(j, [], ps, e', xs.default([]), entry)

// DropSpec can nest specializations before the original free/jump. Only accept jumps
// that release this block, so the reserved parameter always has its own source.
fun pass-freed(j: name, r: path, e: vexpr): div maybe<vexpr>
  match e
    Free(r', Jump(k, ts, vs)) | r == r' && j == k -> Just(Jump(k, ts, vs ++ [Var(r)]))
    Jump(k) | j == k -> Nothing
    _ ->
      var ok := True
      fun sub(b: vexpr)
        match pass-freed(j, r, b)
          Just(b') -> b'
          Nothing ->
            ok := False
            b
      val e' = descend-e(fn(p) p, fn(v) v, fn(_, b) sub(b), e)
      if ok then Just(e') else Nothing

fun shared-jump(j: name, z: path, e: vexpr): bool
  match e
    Dup(_, _, e') -> shared-jump(j, z, e')
    Drop(x, Jump(k, Nil, Nil)) -> x == z && k == j
    _ -> False

// Finish the ordinary credit requests after any source-specific parameters.
fun finish-join(j: name, tvs: list<tvar>, ps: list<(path,mode,vtype)>, body: vexpr, rs: credits, entry: vexpr): ru vexpr
  val js = ask().re-joins.set(j, rs.map(snd))
  val entry' = with-joins(js, { ru-e(entry) })
  val s : rstate = get()
  val ds = s.rs-passed.lookup(j).default([])
  put(s(rs-passed = s.rs-passed.remove(j)))
  val g = ask().re-gamma
  fun describe(d: list<maybe<contents>>): div maybe<contents>
    match nub-descs(d)
      [Just(c)] ->
        val fvs = match c.value
                    Just(v) -> fv-v(v).list
                    Nothing -> []
        if fvs.all(fn(x) g.lookup(x).is-just) then Just(c) else Nothing
      _ -> Nothing
  val extra = rs.map-indexed(fn(i, (r, n)) (r, Owned, VReuse(MaybeEmpty, n, describe(ds.drop(i).head.default([])))))
  Join(j, tvs, ps ++ extra, body, entry')

fun nub-descs(ds: list<maybe<contents>>): div list<maybe<contents>>
  fun same(x: maybe<contents>, y: maybe<contents>): div bool
    match (x, y)
      (Just(c1), Just(c2)) -> c1 == c2
      (Nothing, Nothing) -> True
      _ -> False
  ds.foldl([], fn(acc, d) if acc.any(fn(d') same(d', d)) then acc else acc ++ [d])

// Make a credit available in the continuation; retain the original operation if unused.
fun offer(r: path, n: int, use-it: (vexpr) -> ru vexpr, unused-op: (vexpr) -> vexpr, e: vexpr): ru vexpr
  set-credits(Cons((r, n), credits()))
  val t = ask().re-gamma.lookup(r).default(V(VReuse(MaybeEmpty, n, Nothing)))
  val e' = bind([(r, t)], { ru-e(e) })
  if credits().has-credit(r) then
    spend(r)
    unused-op(e')
  else use-it(e')

// the paper's `[dropru]`, derived from `[if-unique]` and `[unbox-ru]`
fun drop-reuse(x: path, r: path, n: int, e: vexpr): ru vexpr
  val g = ask().re-gamma
  val env = ask().re-env
  val s = box-contents(infer-a-var(g, x))
  val y = child(x, SContents)
  // as in `dropspec`, both branches describe the block, so that `fillcredits` can fill it
  val desc = Just(Contents(Just(box-tag(x)), Just(Var(y)), s))
  val body = drop-value(fn(t) trivial-ty(env, t), fresh, scope-of(g.keys), y, V(s), Ret(Var(child(x, SCredit))))
  val inner = Let(r, VReuse(MaybeEmpty, n, desc), IsUnique(x, UnboxRu(x, body), Drop(x, Ret(NoReuse(n, desc)))), e)
  // the contents are read once
  if g.lookup(y).is-just then inner else Unbox(x, y, inner)

// every branch starts with the same credits, plus those that earlier branches asked for;
// credits used in some branch are freed in the others
fun branches(alts: list<(list<(path,ty)>, vexpr)>): ru list<vexpr>
  branch-actions-with(False, alts.map(fn((bs, e)) fn() bind(bs, { ru-e(e) })))

// DropSpec's shared arm only duplicates fields before releasing the tested box. Duplication cannot make that box unique, so do not offer its block for reuse.
// Stop at any other operation: a release or call could change its reference count.
fun shared-drop(z: path, e: vexpr): ru vexpr
  match e
    Dup(n, x, e') -> Dup(n, x, shared-drop(z, e'))
    Drop(x, e') | x == z -> Drop(x, ru-e(e'))
    _ -> ru-e(e)

fun branch-actions-with(unique: bool, alts: list<() -> ru vexpr>): ru list<vexpr>
  val cs = credits()
  val as0 = asked()
  fun run(prior: list<list<path>>, actions: list<() -> ru vexpr>): ru list<(vexpr, list<path>)>
    match actions
      Nil -> Nil
      Cons(action, rest) ->
        val xs = asked()
        val shared = unique && !prior.is-nil
        val incoming = if shared then cs.filter(fn((r, _)) prior.concat.any(fn(p) p == r)) else cs
        val avail = incoming ++ xs.minus(as0)
        set-credits(avail)
        val re : renv = ask()
        val re' = re(re-ask = re.re-ask && !shared)
        val e' = local(fn(_) re', action)
        val left = credits()
        val xs' = asked()
        val used = (avail ++ xs'.minus(xs)).map(fst).filter(fn(r) !left.has-credit(r))
        Cons((e', used), run(Cons(used, prior), rest))
  val rs = run([], alts)
  val used-any = rs.flatmap(snd).foldl([], fn(acc, r) if acc.any(fn(r') r' == r) then acc else acc ++ [r])
  set-credits(cs.filter(fn((r, _)) !used-any.any(fn(u) u == r)))
  rs.map(fn((e, used)) free-all(e, used-any.filter(fn(r) !used.any(fn(u) u == r))))

fun free-all(e: vexpr, rs: list<path>): vexpr
  match e
    Unreachable -> e
    _ -> rs.foldr(e, fn(r, b) Free(r, b))

// Remove the credit parameters of join points whose jumps all pass empty credits, top down, so
// that a credit that a body passes on to a nested join point is empty there too. Allocations in
// an empty credit are fresh, its `free`s vanish, and where it is passed, it is an empty credit
// of the same type.
fun empty-credits(e: vexpr): div vexpr
  empty-e(map/empty(), e)

// `es`: the credits in scope that are empty, with their types
fun empty-e(es: map<path,vtype>, expr: vexpr): div vexpr
  match expr
    Join(j, tvs, ps, e1, e0) ->
      val e0' = empty-e(es, e0)
      val jas = jump-args(j, e0')
      fun is-empty(i: int, (_, _, t): (path,mode,vtype)): bool
        match t
          VReuse -> jas.flatmap(fn(vs) vs.drop(i).take(1)).all(is-no-reuse)
          _ -> False
      val gone = ps.map-indexed(is-empty)
      fun keep(xs: list<a>): list<a>
        zip(xs, gone).filter(fn((_, g)) !g).map(fst)
      val es' = map/from-list(zip(ps, gone).filter(snd).map(fn(((x, _, t), _)) (x, t))).union(es)
      Join(j, tvs, keep(ps), empty-e(es', e1), subst-jump(j, fn(ts, vs) Jump(j, ts, keep(vs)), e0'))
    Free(r, e) | es.lookup(r).is-just -> empty-e(es, e)
    IfFull(r, _, e2) | es.lookup(r).is-just -> empty-e(es, e2)
    _ -> descend-e(fn(p) p, fn(v) empty-v(es, v), fn(_, e) empty-e(es, e), expr)

fun is-no-reuse(v: vval): bool
  match v
    NoReuse -> True
    _ -> False

fun empty-v(es: map<path,vtype>, v: vval): div vval
  match v
    Var(r) -> match es.lookup(r)
      Just(VReuse(_, n, p)) -> NoReuse(n, p)
      _ -> v
    _ -> descend-v(fn(a) empty-a(es, a), fn(w) empty-v(es, w), v)

fun empty-a(es: map<path,vtype>, a: aval): div aval
  match a
    BoxAt(r, v) | es.lookup(r).is-just -> Box(empty-v(es, v))
    Lam(ps, t, e) -> Lam(ps, t, empty-e(es, e))
    _ -> descend-a(fn(p) p, fn(b) empty-a(es, b), fn(w) empty-v(es, w), a)

// values: inner boxes are allocated first

fun ru-v(v: vval): ru vval
  match v
    Context(b, k) -> Context(b, bind([(name-hole, V(VPtr(b)))], { ru-v(k) }))
    _ -> descend-v(ru-a, ru-v, v)

fun ru-a(a: aval): ru aval
  match a
    Lam(ps, r, e) ->
      val g = ask().re-gamma
      val g' = lam-gamma(ps, e, g)
      Lam(ps, r, scope(Nothing, { with-gamma(g', { ru-e(e) }) }).fst)
    Box(w) ->
      val tw = type-of-v(w)
      val w' = ru-v(w)
      match run-q({ reuse-size(tw) })
        Right(n) -> match take-credit(n)
          Just(r) -> BoxAt(r, w')
          Nothing -> Box(w')
        Left -> Box(w')
    _ -> descend-a(fn(p) p, ru-a, ru-v, a)

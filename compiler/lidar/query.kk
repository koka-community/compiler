//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Type inference and typing-context queries shared by typed IR consumers.
// Keep inference in sync with the typing rules in `compiler/lidar/syntax`.
module compiler/lidar/query

import std/core/unsafe
import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/failure
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/pretty
import compiler/lidar/env

pub alias gamma = map<path, ty>

// J: the join points that can be jumped to (the variables they capture, including those of
// the join points they jump to, their parameter types and their result type)
pub struct joins
  points: name-map<(set<path>, list<tvar>, list<vtype>, vtype)>

pub val no-joins: joins = Joins(map/empty())

pub fun bind-all(bs: list<(path, ty)>, g: gamma): gamma
  bs.foldr(g, fn((x, t), m) m.set(x, t))

fun unless(ok: bool, msg: string): qfail ()
  if !ok then q-fail(msg)

fun when(bad: bool, msg: string): qfail ()
  if bad then q-fail(msg)

fun lift-e(r: either<string, a>): qfail a
  match r
    Left(msg) -> q-fail(msg)
    Right(x) -> x

fun mismatch(expected: string, actual: string): qfail ()
  q-fail("type mismatch:\n  expected: " ++ expected ++ "\n  actual  : " ++ actual)

fun ty/expect(t1: ty, t2: ty): <div,qfail> ()
  if !alpha-eq(t1, t2) then mismatch(t1.ppr, t2.ppr)

fun vtype/expect(t1: vtype, t2: vtype): <div,qfail> ()
  if !alpha-eq(t1, t2) then mismatch(t1.ppr, t2.ppr)

fun atype/expect(t1: atype, t2: atype): <div,qfail> ()
  if !alpha-eq(t1, t2) then mismatch(t1.ppr, t2.ppr)

fun maybe-then(a: maybe<x>, b: maybe<y>): maybe<y>
  match a
    Nothing -> Nothing
    Just -> b

fun names-show(xs: list<name>): string
  "[" ++ xs.map(show).join(",") ++ "]"

// Haskell's derived `Show` of a literal, for the range error
fun lit-show(lit: lit): string
  fun integer(n: int): string
    if n < 0 then "(" ++ n.show ++ ")" else n.show
  fun sign-show(s: sign): string
    match s
      Signed -> "Signed"
      Unsigned -> "Unsigned"
  fun width-show(w: width): string
    match w
      W8 -> "W8"
      W16 -> "W16"
      W32 -> "W32"
      W64 -> "W64"
      WSize -> "WSize"
      WPtr -> "WPtr"
  match lit
    LitSmallInt(n) -> "LitSmallInt " ++ n.integer
    LitInt(IntType(s, w), n) -> "LitInt (IntType {intSign = " ++ s.sign-show ++ ", intWidth = " ++ w.width-show ++ "}) " ++ n.integer
    LitChar(c) -> "LitChar " ++ c.hs-show-char
    LitFloat(d) -> "LitFloat " ++ unsafe-total { d.hs-show-double }

// jumps are only allowed in tail position: the joins are not visible in a let-bound
// expression, a lambda or a generalization
pub fun check-e(env: env, g: gamma, js: joins, e: vexpr, t: vtype): <div,qfail> ()
  g.values.foreach(check-ty)
  check-ty(V(t))
  match e
    Ret(v) -> check-v(env, g, v, t)
    _ -> expect-v(env, t, infer-e(env, g, js, e))

pub fun infer-e(env: env, g: gamma, js: joins, e: vexpr): <div,qfail> vtype
  g.values.foreach(check-ty)
  infer-expr(env, g, js, e)

// Forgetting a description, its tag, its contents, or that a credit is full or a context nonempty
// is allowed; inventing any is not. A cell can be used as a smaller one.
fun expect-v(_env: env, expected: vtype, actual: vtype): <div,qfail> ()
  fun forget-desc(p: maybe<contents>, q: maybe<contents>): maybe<contents>
    match (p, q)
      (Just(Contents(k, v, _)), Just(Contents(l, w, s))) -> Just(Contents(k.maybe-then(l), v.maybe-then(w), s))
      (Just, _) -> q
      (Nothing, _) -> Nothing
  fun forget(e: vtype, a: vtype): div vtype
    match (e, a)
      (VReuse(f, _, p), VReuse(g, n, q)) -> VReuse(if f.is-full then g else f, n, forget-desc(p, q))
      (VCtx(f), VCtx(g, a1, b1)) -> VCtx(if f.is-full then g else f, a1, b1)
      (VCell(m), VCell(n, a1)) | m <= n -> VCell(m, a1)
      (VOrNull(a1), VOrNull(b1)) -> VOrNull(forget(a1, b1))
      (VProd(fs), VProd(gs)) | fs.length == gs.length -> VProd(zip(fs, gs).map(fn(((f, t), (_, u))) (f, forget(t, u))))
      (VSum(ts), VSum(us)) | ts.length == us.length -> VSum(zip(ts, us).map(fn(((c, t), (_, u))) (c, forget(t, u))))
      (VExists(as1, a1), VExists(bs, b1)) | as1.length == bs.length
        -> VExists(as1, forget(a1, vtype/inst(bs, as1.map(AVar), b1)))
      _ -> a
  vtype/expect(expected, forget(expected, actual))

// Forget only credits and contexts carried by a value, not contracts behind a pointer.
fun map-credits(f: fill -> fill, g: maybe<contents> -> maybe<contents>, t: vtype): div vtype
  match t
    VReuse(fl, n, p) -> VReuse(f(fl), n, g(p))
    VCtx(fl, a, b) -> VCtx(f(fl), a, b)
    VProd(fs) -> VProd(fs.map(fn((l, s)) (l, map-credits(f, g, s))))
    VSum(ts) -> VSum(ts.map(fn((c, s)) (c, map-credits(f, g, s))))
    VExists(vs, b) -> VExists(vs, map-credits(f, g, b))
    _ -> t

// the descriptions of the credits carried by a value
fun descriptions(t: vtype): div list<contents>
  match t
    VReuse(_, _, p) -> match p { Just(c) -> [c]; Nothing -> [] }
    VProd(fs) -> fs.flatmap(fn((_, s)) s.descriptions)
    VSum(ts) -> ts.flatmap(fn((_, s)) s.descriptions)
    VExists(_, b) -> b.descriptions
    _ -> []

fun infer-expr(env: env, g: gamma, js: joins, expr: vexpr): <div,qfail> vtype
  match destruct-a-of(expr)
    Just(ds) -> infer-destruct(env, g, js, expr, infer-var(g, ds.scrut), ds.alts)
    Nothing -> match destruct-v-of(expr)
      Just(ds) -> infer-destruct(env, g, js, expr, V(infer-v(env, g, ds.scrut)), ds.alts)
      Nothing -> infer-expr-other(env, g, js, expr)

fun infer-expr-other(env: env, g: gamma, js: joins, expr: vexpr): <div,qfail> vtype
  match expr
    Ret(v) -> infer-v(env, g, v)
    Let(x, t, e1, e2) ->
      check-e(env, g, no-joins, e1, t)
      infer-e(env, g.set(x, V(t)), js, e2)
    LetGlob(x, y, tys, e) ->
      val t = glob-type(env, y, tys)
      infer-e(env, g.set(x, V(t)), js, e)
    IfYielding(v, (k3, e3), (k2, e2)) ->
      check-v(env, g, v, VToken)
      branches(env, [fn() infer-e(env, g.set(k3, V(VToken)), js, e3), fn() infer-e(env, g.set(k2, V(VToken)), js, e2)])
    Unreachable(_, t) -> t
    Call(f, tys, vs) ->
      val (ps, r) = fun-sig(env, f, tys)
      check-args(env, g, ps, vs)
      r
    App(f, vs) ->
      val ft = infer-a-var(g, f)
      match ft
        AFun(ps, r) ->
          check-args(env, g, ps.map(snd), vs)
          r
        _ -> q-fail("applying a non-function: " ++ ft.ppr)
    CaseLit(v, alts, def) ->
      val vt = infer-v(env, g, v)
      match vt
        VRaw -> ()
        _ -> q-fail("a case on literals of a type that is not raw: " ++ vt.ppr)
      alts.foreach fn((l, _))
        check-lit(l)
        vtype/expect(vt, lit-type(l))
      branches(env, Cons(fn() infer-e(env, g, js, def), alts.map(fn((_, e)) fn() infer-e(env, g, js, e))))
    Drop(x, e) ->
      val t = infer-var(g, x)
      match t
        V(VCtx) -> ()
        V -> q-fail("drop of an unboxed value: " ++ t.ppr)
        A -> ()
      infer-e(env, g, js, e)
    Free(r, e) ->
      val t = infer-v(env, g, Var(r))
      match t
        VReuse -> infer-e(env, g, js, e)
        _ -> q-fail("free of a non-credit: " ++ t.ppr)
    Dup(n, x, e) ->
      unless(n > 0, "dup count must be positive")
      lift-e(check-dup-type(infer-var(g, x)))
      infer-e(env, g, js, e)
    IsUnique(x, e1, e2) ->
      val t = infer-var(g, x)
      match t
        V(VCell) -> ()
        _ -> { reuse-size(box-contents(infer-a-var(g, x))); () }
      branches(env, [fn() infer-e(env, unique-gamma(g, x), js, e1), fn() infer-e(env, g, js, e2)])
    // the credit is full in the first branch and empty in the second
    IfFull(r, e1, e2) ->
      val t = infer-v(env, g, Var(r))
      match t
        VReuse(_, n, p) -> branches(env, [fn() infer-e(env, g.set(r, V(VReuse(Full, n, p))), js, e1), fn() infer-e(env, g.remove(r), js, e2)])
        _ -> q-fail("test of a non-credit: " ++ t.ppr)
    UnboxRu(v, e) -> infer-e(env, unbox-ru-gamma(g, v), js, e)
    CopyRu(z, r, e) -> infer-e(env, copy-ru-gamma(g, z, r), js, e)
    AllocRu(z, r, e) -> infer-e(env, alloc-ru-gamma(g, z, r), js, e)
    Lock(z, e) -> infer-e(env, lock-gamma(g, z), js, e)
    Join(j, tvs, ps, e1, e2) ->
      val xs = ps.map(fn((x, _, _)) x)
      unless(disjoint(fv-e(e1).difference(set/from-list(xs)), set/from-list(binders-e(e2))),
             "join point " ++ j.show ++ " captures a variable that is bound again in its scope")
      join-descriptions(j, ps)
      val t = infer-e(env, bind-all(ps.map(fn((x, _, p)) (x, V(p))), g), js, e1)
      unbound(tvs, t.ftv ++ ftv-ctx(g, e1))
      val targets = jump-targets(e1)
      val caps = unions(Cons(fv-e(e1).difference(set/from-list(xs)),
                             js.points.list.filter(fn((k, _)) targets.member(k)).map(fn((_, (cs, _, _, _))) cs)))
      check-e(env, g, Joins(js.points.set(j, (caps, tvs, ps.map(fn((_, _, p)) p), t))), e2, t)
      t
    // only the group is in scope in its bodies (their captures are borrowed, see `CheckLinear`)
    JoinRec(t, ds, e) ->
      val xss = ds.map(fn(d) d.params.map(fn((x, _, _)) x))
      val caps = unions(zip(xss, ds).map(fn((xs, d)) fv-e(d.body).filter(fn(y) !xs.any(fn(x) y.within(x)))))
      unless(disjoint(caps, set/from-list(binders-e(e))) && !caps.list.any(fn(y) xss.concat.any(fn(x) y.within(x))),
             "recursive join points " ++ ds.map(fn(d) d.name).names-show ++ " capture a variable that is bound again in their scope")
      ds.foreach fn(JoinDef(j, tvs, ps, e1))
        join-descriptions(j, ps)
        unbound(tvs, t.ftv ++ ftv-ctx(g, e1))
      val group = map/from-list(ds.map(fn(JoinDef(j, tvs, ps, _)) (j, (caps, tvs, ps.map(fn((_, _, p)) p), t))))
      ds.foreach fn(JoinDef(_, _, ps, e1))
        check-e(env, bind-all(ps.map(fn((x, _, p)) (x, V(p))), g), Joins(group), e1, t)
      check-e(env, g, Joins(group.union(js.points)), e, t)
      t
    // the captured variables must still be in scope (`[unbox-ru]` and `[lock]` split a box into its children)
    Jump(j, ts, vs) -> match js.points.lookup(j)
      Just((caps, tvs, ps, t)) ->
        caps.list.foreach fn(x)
          unless(g.contains-key(x), "jump to " ++ j.show ++ ", which captures " ++ x.show ++ ", out of its scope")
        unless(ts.length == tvs.length, "jump to " ++ j.show ++ " with " ++ ts.length.show ++ " type arguments")
        check-args(env, g, ps.map(fn(p) vtype/inst(tvs, ts, p)), vs)
        t
      Nothing -> q-fail("jump to " ++ j.show ++ " outside of its scope or not in tail position")
    Plug(c, v) ->
      val t = infer-v(env, g, c)
      match t
        VCtx(_, a, b) ->
          check-v(env, g, v, VPtr(b))
          VPtr(a)
        _ -> q-fail("plugging a non-context: " ++ t.ppr)
    Append(c, d) ->
      val tc = infer-v(env, g, c)
      val td = infer-v(env, g, d)
      val bad = "appending " ++ td.ppr ++ " to " ++ tc.ppr
      match (tc, td)
        (VCtx(f, a, b), VCtx(f', b', c')) -> if alpha-eq(b, b') then VCtx(if f.is-full then f else f', a, c') else q-fail(bad)
        _ -> q-fail(bad)
    CastEv(u, t, e) ->
      check-ty(V(u))
      check-ty(V(t))
      check-e(env, g, no-joins, e, u)
      unless(alpha-eq(erase-ev(u), erase-ev(t)), "cast-ev of an expression of type " ++ u.ppr ++ " to " ++ t.ppr)
      unless(holds-token(u) == holds-token(t), "cast-ev that makes or drops a token: " ++ u.ppr ++ " to " ++ t.ppr)
      t
    Total(k, e) ->
      match g.list.filter(fn((_, t)) token-ty(t))
        Cons((x, _), _) -> q-fail("total region where the token " ++ x.show ++ " is in scope")
        Nil -> ()
      val t = infer-e(env, g.set(k, V(VToken)), no-joins, e)
      match un-token(t)
        Just(r) -> r
        Nothing -> q-fail("total region whose body has the type " ++ t.ppr ++ " without a token")
    CtxCopy(c) ->
      val t = infer-v(env, g, c)
      match t
        VCtx -> t
        _ -> q-fail("unsharing a non-context: " ++ t.ppr)
    Memoize(c, d, k, v) ->
      val tc = infer-v(env, g, c)
      val (a, size) = match tc
                        VCell(n, a) -> (a, Just(n))
                        VPtr(a) -> (a, Nothing)   // `[memoize-ptr]`
                        _ -> q-fail("memoizing into a non-cell: " ++ tc.ppr)
      val (l, ss) = lazy-sides(env, a)
      val side-alts = match d
                        Whnf -> ss
                        Delay -> l
      val s = match side-alts.lookup(fn(i) i == k)
                Just(ABox(s)) -> s
                _ -> q-fail("memoizing alternative " ++ k.show ++ " of " ++ A(a).ppr ++ ", which is not a box on its side")
      check-v(env, g, v, s)
      no-heap-credit(s)
      val m = reuse-size(s)
      match size
        Just(n) -> unless(m <= n, "memoizing " ++ m.show ++ " bytes in a cell of " ++ n.show ++ " bytes")
        Nothing -> ()
      VPtr(a)
    Gen(tvs, e) ->
      unbound(tvs, ftv-ctx(g, e))
      val t = infer-e(env, g.filter(fn(_, u) !token-ty(u)), no-joins, e)
      match t
        VPtr(a) -> VPtr(AForall(tvs, a))
        _ -> q-fail("generalization of a non-pointer: " ++ t.ppr)
    _ -> q-fail("unexpected destructuring form")

// the descriptions in the parameters of a join point do not name its parameters
fun join-descriptions(j: name, ps: list<(path,mode,vtype)>): <div,qfail> ()
  val described = ps.flatmap(fn((_, _, p)) p.descriptions.flatmap(fn(Contents(_, v, _)) match v { Just(w) -> fv-v(w).list.map(fn(Path(n, _)) root(n)); Nothing -> [] }))
  unless(disjoint(set/from-list(ps.map(fn((x, _, _)) x)), set/from-list(described)),
         "a description in the parameters of join point " ++ j.show ++ " names a parameter")

// Descriptions are local to a definition: the parameters and results of functions and
// closures carry none, as their names would denote values of another scope.
pub fun signature(ps: list<vtype>, r: vtype): <div,qfail> ()
  unless(Cons(r, ps).flatmap(descriptions).is-nil, "a description in the signature of a function or closure")

// The two scrutinee categories share branch checking and existential escape checks.
fun infer-destruct(env: env, g: gamma, js: joins, expr: vexpr, t: ty, alts: list<(list<path>,vexpr)>): <div,qfail> vtype
  val tss = alt-types(env, t, expr)
  unless(alts.length == tss.length, "wrong number of alternatives")
  val r = branches(env, zip(alts, tss).map(fn(((xs, e), ts)) fn() infer-e(env, bind-all(zip(xs, ts), g), js, e)))
  match expr
    Unpack(_, tvs, x, e) -> unbound(tvs, r.ftv ++ ftv-ctx(g.remove(x), e))
    _ -> ()
  r

// type variables bound by `gen` and `unpack` must not occur free in the context (or the result)
fun unbound(tvs: list<tvar>, free: list<tvar>): <div,qfail> ()
  match tvs.filter(fn(v) free.any(fn(w) w == v))
    Nil -> ()
    Cons(v, _) -> q-fail("bound type variable escapes: " ++ AVar(v).ppr)

// the free type variables of the types of the free variables of an expression
fun ftv-ctx(g: gamma, e: vexpr): div list<tvar>
  fv-e(e).list.flatmap(fn(x) match g.lookup(x) { Just(t) -> t.ftv; Nothing -> [] })

// the types of the binders of each alternative of a destructuring form, given the type of its scrutinee
pub fun alt-types(env: env, t: ty, expr: vexpr): <div,qfail> list<list<ty>>
  match (expr, t)
    (Proj(_, i), V(VProd(fs))) | 0 <= i && i < fs.length -> [[V(fs.nth-snd(i))]]
    (CaseV(_, alts), V(VSum(ts))) ->
      val indices = alts.map(fn((i, _, _)) i)
      unless(set/from-list(indices) == set/from-list(list(0, ts.length - 1)) && indices.length == ts.length,
             "invalid value case indices")
      indices.map(fn(i) [V(ts.nth-snd(i))])
    (SplitA(_, k), A(a as ASum(ts))) ->
      check-shape(a)
      val (ls, rs) = ts.span(fn((i, _)) i < k)
      unless(!ls.is-nil && !rs.is-nil, "invalid boxed sum partition")
      [[A(ASum(ls))], [A(ASum(rs))]]
    (IfWhnf, A(ALazy(l, a))) -> [[A(a)], [A(l)]]
    (CaseA(_, alts, def), A(a as ASum(ts))) ->
      check-shape(a)
      val indices = alts.map(fn((i, _, _)) i)
      val rest = ts.filter(fn((i, _)) !indices.any(fn(j) j == i))
      unless(indices.all(fn(i) ts.any(fn((j, _)) j == i)) && set/from-list(indices).size == indices.length,
             "invalid boxed case indices")
      unless(if def.is-just then !rest.is-nil else rest.is-nil, "incomplete boxed case")
      indices.flatmap(fn(i) match ts.lookup(fn(j) j == i) { Just(s) -> [[A(s)]]; Nothing -> [] })
        ++ (if def.is-just then [[A(ASum(rest))]] else [])
    (Deref, V(VPtr(a))) -> [[A(a)]]
    (LetCast(_, b), V(a)) | a.is-ptr ->
      check-ty(V(VPtr(b)))
      [[V(VPtr(b))]]
    (Unroll, A(a)) -> [[A(data-body(env, a))]]
    (Unbox, A(ABox(s))) -> [[V(s)]]
    (Unscalar, A(AScalar(r))) -> [[V(VRaw(r))]]
    (IsNull, V(VOrNull(s))) -> [[], [V(s)]]
    (Unpack(_, tvs), V(VExists(bs, s))) | bs.length == tvs.length -> [[V(vtype/inst(bs, tvs.map(AVar), s))]]
    (CaseOpen(_, alts), A(a)) ->
      val fss = alts.map(fn((c, _, _)) open-fields(env, c, a))
      fss.map(fn(fs) fs.map(V)) ++ [[]]
    _ -> q-fail("cannot destructure a value of type " ++ t.ppr)

fun nth-snd(xs: list<(a, b)>, i: int): b
  match xs.drop(i)
    Cons((_, x), _) -> x
    Nil -> impossible("compiler/lidar/query: index out of range")

// the one-hole values `K` of `[ctx]`: the hole occurs once, in a field of a block that `K`
// allocates, or `K` is the hole itself (the empty context)
fun is-ctx-value(k: vval): div bool
  holes(k) == 1 && (k.is-hole || ctx-path(k))

fun ctx-path(v: vval): div bool
  match v
    Ptr(_, a) -> ctx-block(a)
    _ -> False

fun ctx-block(a: aval): div bool
  match a
    Roll(_, b) -> ctx-block(b)
    InjA(_, _, b) -> ctx-block(b)
    InjLazy(_, _, b) -> ctx-block(b)
    Box(v) -> ctx-field(v)
    BoxAt(_, v) -> ctx-field(v)
    _ -> False

fun ctx-field(v: vval): div bool
  match v
    Hole -> True
    Tuple(ws) -> ws.filter(fn(w) holes(w) == 1).any(fn(w) ctx-field(w))
    _ -> ctx-path(v)

// the context of the body `e` of a lambda with parameters `ps`: its captures, which hold no
// token, and its parameters (`[lam]`)
pub fun lam-gamma(ps: list<(path,mode,vtype)>, e: vexpr, g: gamma): div gamma
  val fvs = fv-e(e)
  bind-all(ps.map(fn((x, _, t)) (x, V(t))), g.filter(fn(x, t) fvs.member(x) && x != name-hole && !token-ty(t)))

// a type that holds a token
pub fun token-ty(t: ty): div bool
  match t
    V(u) -> holds-token(u)
    A -> False

// The context of the body of `[unbox-ru]`: the contents `z.contents` of the box must have
// been read, and the box `z` splits into them and the credit `z.credit` of its block, whose
// tag follows from the path of the box.
pub fun unbox-ru-gamma(g: gamma, z: path): <div,qfail> gamma
  val s = box-contents(infer-a-var(g, z))
  val n = reuse-size(s)
  val x = child(z, SContents)
  val read = match g.lookup(x)
               Just(V(s')) -> alpha-eq(s, s')
               _ -> False
  unless(read, "taking the block of " ++ z.show ++ " whose contents are not read")
  g.remove(z).set(child(z, SCredit), V(VReuse(Full, n, Just(Contents(Just(box-tag(z)), Just(Var(x)), s)))))

// The context of the body of `[copy-ru]`: the binder is a credit with the description of the
// block of `z`, a new root.
pub fun copy-ru-gamma(g: gamma, z: path, r: path): <div,qfail> gamma
  val s = box-contents(infer-a-var(g, z))
  val n = reuse-size(s)
  g.set(r, V(VReuse(Full, n, Just(Contents(Just(box-tag(z)), Just(Var(child(z, SContents))), s)))))

// The context of the body of `[alloc-ru]`: the binder is a credit with the tag of `z` and unknown
// contents, a new root.
pub fun alloc-ru-gamma(g: gamma, z: path, r: path): <div,qfail> gamma
  val s = box-contents(infer-a-var(g, z))
  val n = reuse-size(s)
  g.set(r, V(VReuse(Full, n, Just(Contents(Just(box-tag(z)), Nothing, s)))))

// The context of the body of `[lock]`: as for `[unbox-ru]`, the contents `z.contents` of the
// box must have been read, and the box splits into them and the cell `z.credit` of its
// block. The box is a thunk of a value `y` of a lazy type, also after `[split-a]`.
pub fun lock-gamma(g: gamma, z: path): <div,qfail> gamma
  fun is-split(s: step): bool
    match s
      SLo -> True
      SHi -> True
      _ -> False
  val s = box-contents(infer-a-var(g, z))
  val Path(r, ss) = z
  val t = match ss.reverse
            Cons(SInjA, splits) | (match splits.drop-while(is-split) { Cons(SDelay, Cons(SRoll, _)) -> True; _ -> False })
              -> infer-a-var(g, Path(r, splits.drop-while(is-split).drop(2).reverse))
            _ -> q-fail("locking " ++ z.show ++ ", which is not a thunk of a lazy value")
  val n = reuse-size(s)
  val read = match g.lookup(child(z, SContents))
               Just(V(s')) -> alpha-eq(s, s')
               _ -> False
  unless(read, "locking " ++ z.show ++ " whose contents are not read")
  g.remove(z).set(child(z, SCredit), V(VCell(n, t)))

// The context of the first branch of `[if-unique]`: a unique cell is a full credit.
pub fun unique-gamma(g: gamma, x: path): gamma
  match g.lookup(x)
    Just(V(VCell(n, _))) -> g.set(x, V(VReuse(Full, n, Nothing)))
    _ -> g

fun branches(_env: env, cs: list<() -> <div,qfail> vtype>): <div,qfail> vtype
  // disagreeing branches forget the contents or the descriptions of credits, or that credits
  // and contexts are full or nonempty, or both
  fun uncontent(t: vtype): div vtype
    map-credits(fn(f) f, fn(p) p.map(fn(Contents(k, _, s)) Contents(k, Nothing, s)), t)
  fun undescribe(t: vtype): div vtype
    map-credits(fn(f) f, fn(_) Nothing, t)
  fun weaken(t: vtype): div vtype
    map-credits(fn(_) MaybeEmpty, fn(p) p, t)
  fun erase(t: vtype): div vtype
    map-credits(fn(_) MaybeEmpty, fn(_) Nothing, t)
  fun agree(t: vtype, rest: list<vtype>, f: vtype -> div vtype): div bool
    val ft = f(t)
    rest.all(fn(u) alpha-eq(ft, f(u)))
  val ts = cs.map(fn(c) c())
  match ts
    Nil -> q-fail("case without branches")
    Cons(t, rest) ->
      if rest.all(fn(u) alpha-eq(t, u)) then t
      elif agree(t, rest, uncontent) then t.uncontent
      elif agree(t, rest, undescribe) then t.undescribe
      elif agree(t, rest, weaken) then t.weaken
      else
        rest.foreach(fn(u) vtype/expect(t.erase, u.erase))
        t.erase

fun check-args(env: env, g: gamma, ps: list<vtype>, vs: list<vval>): <div,qfail> ()
  if ps.length == vs.length then zip(ps, vs).foreach(fn((p, v)) check-v(env, g, v, p))
  else q-fail("expecting " ++ ps.length.show ++ " arguments but got " ++ vs.length.show)

pub fun lit-type(lit: lit): vtype
  match lit
    LitSmallInt -> vt-int
    LitInt(t) -> VRaw(RInt(t))
    LitChar -> vt-char
    LitFloat -> vt-float

// an integer literal is in the range of its form (`is-small-int`, `int-range`)
fun check-lit(lit: lit): qfail ()
  val ok = match lit
             LitSmallInt(n) -> n.is-small-int
             LitInt(t, n) -> { val (lo, hi) = t.int-range; lo <= n && n <= hi }
             _ -> True
  unless(ok, "literal out of the range of its form: " ++ lit.lit-show)

// `type(c)`; a big integer is not small (`int-lit` builds it)
fun constant-type(c: constant): qfail atype
  match c
    ConstInt(n) | n.is-small-int -> q-fail("a small integer as a constant: " ++ n.show)
    _ -> APrim(c.const-prim)

fun check-a(env: env, g: gamma, v: aval, t: atype): <div,qfail> ()
  atype/expect(t, infer-a(env, g, v))

fun check-v(env: env, g: gamma, v: vval, t: vtype): <div,qfail> ()
  check-ty(V(t))
  match (v, t)
    // an empty credit satisfies every description
    (NoReuse(n), VReuse(MaybeEmpty, m)) | n == m -> { infer-v(env, g, v); () }
    _ -> expect-v(env, t, infer-v(env, g, v))

// the checks of a type at the top: its descriptions, and where it has `?`
fun check-ty(ty: ty): <div,qfail> ()
  check-reuse-ty(ty)
  unless(well-null(ty), "ill-formed nullable type: " ++ ty.ppr)

// Descriptions are checked for layout, but never used as owned values. Their names need not be in
// scope: the type of a description is part of it.
fun check-reuse-ty(ty: ty): <div,qfail> ()
  // a cell only occurs on its own
  fun inner(t: vtype): <div,qfail> ()
    match t
      VCell -> q-fail("a cell inside another type: " ++ ty.ppr)
      _ -> check-reuse-ty(V(t))
  fun structural(v: vval): <div,qfail> ()
    match v
      Var -> ()
      UnitV -> ()
      Tuple(vs) -> vs.foreach(structural)
      Inj(_, _, x) -> structural(x)
      Pack(_, _, x) -> structural(x)
      TyApp(x) -> structural(x)
      Up(x) -> structural(x)
      _ -> q-fail("reuse contents must be a structural value")
  match ty
    V(t) -> match t
      VReuse(_, n, p) ->
        when(n < 0, "negative reuse size")
        match p
          Nothing -> ()
          Just(Contents(k, v, s)) ->
            when(match k { Just(i) -> i < 0; Nothing -> False }, "reuse contents with an invalid tag")
            match v
              Just(w) -> structural(w)
              Nothing -> ()
            no-heap-credit(s)
            val m = reuse-size(s)
            unless(n == m, "reuse contents do not match the block size")
      VPtr(a) -> check-reuse-ty(A(a))
      VProd(fs) ->
        when(fs.is-nil, "a product without fields")
        fs.foreach(fn((_, s)) inner(s))
      VSum(ts) -> ts.foreach(fn((_, s)) inner(s))
      VExists(_, b) -> inner(b)
      VCtx(_, a, b) ->
        check-reuse-ty(A(a))
        check-reuse-ty(A(b))
      VCell(n, a) ->
        when(n < 0, "negative cell size")
        check-reuse-ty(A(a))
      VOrNull(b) -> inner(b)
      VToken -> ()
      VUnit -> ()
      VRaw -> ()
    A(a) -> match a
      ABox(t) -> inner(t)
      AScalar -> ()
      ASum(ts) -> ts.foreach(fn((_, s)) check-reuse-ty(A(s)))
      AFun(ps, r) -> (ps.map(snd) ++ [r]).foreach(fn(s) check-reuse-ty(V(s)))
      AForall(_, b) -> check-reuse-ty(A(b))
      ALam(_, b) -> check-reuse-ty(A(b))
      ALazy(l, b) ->
        check-lazy(a)
        check-reuse-ty(A(l))
        check-reuse-ty(A(b))
      ACon(_, ts) -> ts.foreach(fn(s) check-reuse-ty(A(s)))
      AApp(_, ts) -> ts.foreach(fn(s) check-reuse-ty(A(s)))
      AVar -> ()
      AUnit -> ()
      AAny -> ()
      APrim -> ()

// Look up a named operand; boxed eliminations and `drop` require A.
pub fun infer-var(g: gamma, x: path): <div,qfail> ty
  match g.lookup(x)
    Just(t) -> t
    Nothing -> q-fail("unbound variable " ++ x.show)

pub fun infer-a-var(g: gamma, x: path): <div,qfail> atype
  val t = infer-var(g, x)
  match t
    A(a) -> a
    V -> q-fail("boxed operand " ++ x.show ++ " at the unboxed type " ++ t.ppr)

fun check-shape(a: atype): <div,qfail> ()
  unless(a.is-shape, "sum alternatives must be shapes: " ++ a.ppr)

// A lazy sum `L ~> S` consists of two sums, of thunks and of strict alternatives.
fun check-lazy(a: atype): <div,qfail> ()
  fun is-box(t: atype): bool
    match t
      ABox -> True
      _ -> False
  match a
    ALazy(l as ASum(ls), s as ASum) ->
      check-shape(l)
      check-shape(s)
      unless(ls.all(fn((_, t)) t.is-box), "the thunks of a lazy sum must be boxes: " ++ a.ppr)
    _ -> q-fail("ill-formed lazy sum: " ++ a.ppr)

pub fun infer-a(env: env, g: gamma, v: aval): <div,qfail> atype
  match v
    Fun(f) -> match env.sigs.lookup(f)
      Just(SigFun(tvs, ps, _, r, _)) -> forall-a(tvs, AFun(ps, r))
      _ -> q-fail("unknown function " ++ f.show)
    UnitA -> AUnit
    InjA(i, a, w) -> match a
      ASum(ts) | ts.lookup(fn(j) j == i).is-just ->
        check-shape(a)
        match ts.lookup(fn(j) j == i)
          Just(t) -> check-a(env, g, w, t)
          Nothing -> ()
        a
      _ -> q-fail("invalid boxed injection into " ++ a.ppr)
    Roll(a, w) ->
      check-a(env, g, w, data-body(env, a))
      a
    InjLazy(d, a, w) -> match a
      ALazy(l, s) ->
        check-lazy(a)
        check-a(env, g, w, match d { Whnf -> s; Delay -> l })
        a
      _ -> q-fail("invalid injection into the lazy sum " ++ a.ppr)
    Box(w) ->
      val t = infer-v(env, g, w)
      no-heap-credit(t)
      ABox(t)
    Constant(c) -> constant-type(c)
    Scalar(w) ->
      val t = infer-v(env, g, w)
      match t
        VRaw(r) -> AScalar(r)
        _ -> q-fail("not a raw value: " ++ t.ppr)
    OpenCon(c, tys, vs) -> match env.sigs.lookup(c)
      Just(SigCon(tvs, fs, n)) | tvs.length == tys.length && fs.length == vs.length ->
        zip(vs, fs).foreach fn((w, f))
          val ft = vtype/inst(tvs, tys, f)
          no-heap-credit(ft)
          check-v(env, g, w, ft)
        ACon(n, tys)
      _ -> q-fail("unknown open constructor " ++ c.show)
    Lam(ps, r, e) ->
      when(fv-a(v).list.any(fn(x) match g.lookup(x) { Just(t) -> contains-linear(t); Nothing -> False }),
           "cannot capture reuse credits, cells or tokens in a closure")
      signature(ps.map(fn((_, _, t)) t), r)
      check-e(env, lam-gamma(ps, e, g), no-joins, e, r)
      AFun(ps.map(fn((_, m, t)) (m, t)), r)
    BoxAt(r, w) ->
      val tr = infer-v(env, g, Var(r))
      check-reuse-ty(V(tr))
      val tv = infer-v(env, g, w)
      no-heap-credit(tv)
      match tr
        VReuse(_, n, _) ->
          val m = reuse-size(tv)
          unless(n == m, "reuse of a block of " ++ n.show ++ " bytes for " ++ m.show ++ " bytes")
          ABox(tv)
        _ -> q-fail("allocation at " ++ tr.ppr ++ " of " ++ tv.ppr)

// the type of a top-level value at type arguments
pub fun glob-type(env: env, x: name, tys: list<atype>): <div,qfail> vtype
  match env.sigs.lookup(x)
    Just(SigVal(tvs, t)) | tvs.length == tys.length -> vtype/inst(tvs, tys, t)
    _ -> q-fail("unknown global value " ++ x.show)

pub fun infer-v(env: env, g: gamma, v: vval): <div,qfail> vtype
  match v
    Var(x) ->
      val t = infer-var(g, x)
      match t
        V(u) -> u
        A -> q-fail("variable " ++ x.show ++ " at the boxed type " ++ t.ppr)
    UnitV -> VUnit
    Lit(l) ->
      check-lit(l)
      lit-type(l)
    NoReuse(n, p) ->
      val t = VReuse(MaybeEmpty, n, p)
      check-reuse-ty(V(t))
      t
    Inj(i, t, w) -> match t
      VSum(ts) | 0 <= i && i < ts.length ->
        check-v(env, g, w, ts.nth-snd(i))
        t
      _ -> q-fail("injection into " ++ t.ppr)
    Tuple(Nil) -> q-fail("a tuple without fields")
    Tuple(vs) -> VProd(vs.map-indexed(fn(i, w) (pos-field(i), infer-v(env, g, w))))
    Ptr(a, w) ->
      check-a(env, g, w, a)
      VPtr(a)
    Pack(t, tys, w) -> match t
      VExists(bs, b) | bs.length == tys.length ->
        check-v(env, g, w, vtype/inst(bs, tys, b))
        t
      _ -> q-fail("pack into " ++ t.ppr)
    Hole -> match g.lookup(name-hole)
      Just(V(t)) -> t
      _ -> q-fail("hole outside of a context")
    Context(b, k) ->
      unless(is-ctx-value(k), "ill-formed context: " ++ v.ppr)
      val t = infer-v(env, g.set(name-hole, V(VPtr(b))), k)
      match t
        VPtr(a) -> VCtx(if k.is-hole then MaybeEmpty else Full, a, b)
        _ -> q-fail("context of a non-pointer: " ++ t.ppr)
    Some(w) ->
      val t = or-null(infer-v(env, g, w))
      check-ty(V(t))
      t
    Null(t) ->
      val t' = or-null(t)
      check-ty(V(t'))
      t'
    TyApp(w, tys) ->
      val tv = infer-v(env, g, w)
      match tv
        VPtr(AForall(tvs, a)) | tvs.length == tys.length -> VPtr(atype/inst(tvs, tys, a))
        _ -> q-fail("type application of " ++ tv.ppr)
    Up(w) ->
      val t = infer-v(env, g, w)
      unless(t.is-ptr, "upcast of a value that is not a pointer: " ++ t.ppr)
      VPtr(at-any)

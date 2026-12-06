//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Linearity checker for programs after Perceus.

  Variables of a trivial type (without pointers, also through named types: `trivial-ty`) are
  unrestricted. Every other variable is a path (see `syntax/path`) and has the mode of its owner, the longest variable on its path that is a
  root (or, in the body of a join point, a variable it captures). An owned root holds one
  reference, which must be consumed exactly once on every path; a borrowed root (a borrowed
  parameter, or a binder of a destructuring of a value that is not a variable) holds a
  reference that may only be inspected.

  The variables one step below a variable are its children: a reference to a variable is one
  reference to each of its children (all fields of a product, the contents and the credit of a
  box, and the only child at any other step), so consuming a child takes it out of its parent,
  and a parent is consumed once all of its children are. The binder of `[deref]`, `[unroll]`,
  `[case-a]` or `[split-a]` of a boxed value is the pointer of its scrutinee, and that of
  `[unpack]` is its scrutinee, so consuming or testing it consumes or tests the scrutinee (`key`). So does a child whose
  siblings are of a trivial type, which is determined from the type of the parent: a `[case-open]`
  binds only its fields, not the product around them. In an alternative whose binder of a trivial type is all of
  the scrutinee (`Nothing`), the scrutinee needs no references: it counts as consuming as many
  as the other alternatives, or as it holds if they all diverge. A destructuring of a variable
  therefore needs no mode: it only reads the scrutinee, and its alternatives consume the children
  they take over. `Unscalar` copies the trivial contents of a scalar into a root and only reads
  the scalar. The binders of a destructuring of a value that is
  not a variable are borrowed roots, which borrow the variables of the value for the whole
  alternative.

  `dup x` gives `x` one more reference under the same name, so a variable may hold several:
  the references are counted (`counts`), where a reference to a variable stands for one to
  each of its children (`refine`). After `dup z.left; drop z`, for example, `z.left` still holds
  a reference, and so does `z.left` after a `let` that consumes the other children of `z`.

  The binder of `[let-glob]` is a borrowed root whose blocks are never counted: it and the
  variables below it with the same blocks are persistent (`persistent`), so their uses need no
  references (an owned use needs no `dup`), and a dup, a drop or a unique use of them is an
  error. They are borrowed owners, also in closures and join points that capture them
  (`owner-of`), so the contents of their boxes are borrowed children.

  A unique variable is owned and holds the only reference to its block, so `UnboxRu` may
  take its contents and keep its block as a credit: it splits `z` into its contents and its
  block `z.credit`, which the body consumes as the children of `z` (`z` itself is out of
  scope). `CopyRu` only reads the block of `z` and binds a copy of it as a new root. `Lock`
  is checked like `UnboxRu`, but needs an owned box, and its block is a cell. A cell is
  linear: it is owned and not trivial, so it must be consumed (as `check-types` rejects a dup or a
  drop of it, by `memoize`, a uniqueness test or a call or jump), and it must not be live
  across an `[if-yielding]`, whose yielding branch could not consume it. A token is linear
  too, and `[if-yielding]` consumes it. An owned variable is unique in the
  first branch of `IsUnique`; unique parameters and a `let` whose bound
  expression has a unique result are unique too, and so are the binders that are the pointer
  of a unique variable (`key`). An expression has a unique result (its result mode `q`, which
  follows the join points in scope) if it returns a unique value (a unique variable or a fresh
  context), appends or copies a context, calls a function with a unique result, or is
  `ret (pure null)`, in every tail position (the dummy is unique enough).
  The body of a definition has the definition's result mode. A context is plugged or appended only
  through a unique value. Any borrowed use of a unique variable, or of a variable on its path,
  may duplicate the reference, after which it is only owned.

  The check is bottom-up: a term gives the references it consumes (negative for those it
  creates with `dup`), the references that must exist before it (a consumed or inspected
  variable needs one), and the variables it borrows and consumes as unique (`usage`).
  The variables below an alternative of a destructuring exist only in it, and those below
  different alternatives of a variable are the same parts of it, so the references that an
  alternative needs below it count, outside it, as references to the scrutinee (`lift-peak`).
  Sequencing (`and-then`) adds them up and rejects a unique use after a borrowed one. Branches
  must consume the same references. A root must be consumed once in its scope (a borrowed one
  not at all), it must never be needed when no reference is left, and only a unique one may
  be consumed as unique (`leave`). A term whose every path ends in `unreachable` diverges: it
  counts as consuming every reference it does not use, so it need not consume its roots. A
  jump to a join point whose body diverges diverges as well.

  The body of a join point is checked like the body of a function whose parameters include
  the variables it captures, including those of the join points it jumps to: unique if the
  body uses them as unique, borrowed if the body does not consume them (a join point is not
  recursive and runs in the scope of its definition), and owned otherwise, with as many
  references as the body consumes (Γ_c is a multiset). The jumps use them in the same way, so a `let` before the join point is unique if the body uses its variable as
  unique. A recursive join point captures its variables only borrowed, as its body may run
  any number of times. A jump is checked like a call that also passes the captured variables.

  Descriptions need no check here: a root is bound only once in a definition (`check-types`)
  and the variables at its paths always denote its descendants, so a name in a description denotes
  the same value everywhere. Only a jump binds variables again, the parameters of its join
  point, which descriptions in their types do not name (`[join]`), and descriptions do not
  cross definitions, as signatures of functions and closures carry none (`query/signature`).

  This checks the modes of the typing rules in `syntax` (the types are checked by `check-types`).
  Keep it in sync with the rules: a change here must be reflected there, and vice versa.
*/
module compiler/lidar/passes/check-linear

import std/data/map
import std/data/set
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/env
import compiler/lidar/query
import compiler/lidar/pretty
import compiler/lidar/passes/common

// the mode of the variables at and below each owner: the roots in scope, and in the body of a
// join point the variables it captures
alias owners = map<path,mode>

// the children recorded where a destructuring binds a child of their parent: those of a
// trivial type, and the fields of each product. A path denotes the same child in the whole
// definition (see `syntax/path`), except below a cast, which another alternative can cast to
// another type, so each destructuring records its children again (`record`). Also the roots
// bound by `[let-glob]` (see `persistent`).
struct children
  ch-trivial: set<path>
  ch-fields: map<path,list<path>>
  ch-persistent: set<name>

// record whether paths are of a trivial type, and the fields of products
fun record(trivial: list<(path,bool)>, fields: list<(path,list<path>)>, tr: children): div children
  tr(ch-trivial = trivial.foldl(tr.ch-trivial, fn(s, (p, b)) if b then s.add(p) else s.remove(p)),
     ch-fields = map/from-list(fields).union(tr.ch-fields))

// A variable below a root bound by `[let-glob]`, at steps that keep its blocks (`same-block`), is
// persistent: its uses need no references, and it is never duplicated, dropped or used as
// unique. The other variables below such a root are borrowed children (`owner-of`).
fun persistent(tr: children, Path(r, ss): path): bool
  tr.ch-persistent.member(r) && ss.all(same-block)

// the mode of an owner: a persistent one is borrowed, also where a closure or join point
// captures it
fun owner-of(tr: children, p: path, m: mode): mode
  if persistent(tr, p) then Borrowed else m

// numbers of references to variables (`key`) that do not overlap, without zeros; a reference
// to a variable is one to each of its children (`refine`)
alias counts = map<path,int>

// How a term uses variables: the references it consumes (negative for those it creates with
// `dup`), the references that must exist before it (a consumed or inspected variable needs
// one), the variables that it borrows and that it consumes as unique, and whether every path
// ends in `unreachable`, which consumes all other references (`diverges`).
struct usage
  net: counts
  peak: counts
  borrowed: set<path>
  unique: set<path>
  diverges: bool

// The owners in scope and the scrutinees known to be trivial in this alternative.
struct linear-env
  owners: owners
  trivial-scruts: list<path>

// `M LinearEnv Children`
alias lin = <m-reader<linear-env>,m-state<children>,qfail,div>

// the modes of the parameters of the join points in scope, the variables they capture with
// their modes, and whether their body diverges
alias joins = name-map<(list<mode>, list<(path,mode)>, bool)>

pub fun check-linear(prog: program): div list<string>
  val env = env-of(prog)
  prog.defs.flatmap fn(d)
    match check-def(env, d)
      Left(err) -> [d.name.show ++ ": " ++ err]
      Right -> []

fun check-def(env: env, d: def): div either<string, ()>
  fun run(g: gamma, ps: list<(path,mode)>, q: mode, body: vexpr): div either<string, ()>
    eval-m({ closed(ps, { check-e(env, g, map/empty(), q, body) }) }, LinearEnv(map/empty(), []), Children(set/empty(), map/empty(), set/empty()))
  match d
    DefFun(_, _, args, q, _, body) -> run(map/from-list(args.map(fn((x, _, t)) (x, V(t)))), params(env, args), q, body)
    DefVal(_, _, _, _, body) -> run(map/empty(), [], Owned, body)

// the parameters that are not of a trivial type
fun params(env: env, ps: list<(path,mode,vtype)>): div list<(path,mode)>
  ps.filter(fn((_, _, t)) !trivial-ty(env, V(t))).map(fn((x, m, _)) (x, m))

// The product that a destructuring of `z` with binders `bs` takes apart, with its type: `z`
// for a projection, and `z.C`, the fields of the binders, for `[case-open]`.
fun destructed(g: gamma, z: path, bs: list<(path,ty)>): div maybe<(path, vtype)>
  match g.lookup(z)
    Just(V(t)) -> Just((z, t))
    _ -> match bs
      Cons((Path(_, ss), _), Cons) -> match ss.drop(z.steps.length)
        Cons(SOpen(c), _) -> Just((child(z, SOpen(c)), prod-v(bs.flatmap(fn((_, t)) match t { V(u) -> [u]; _ -> [] }))))
        _ -> Nothing
      _ -> Nothing

// references

// the other children of the parent of a variable that are not of a trivial type
fun siblings-of(tr: children, p: path): div list<path>
  match p
    Path(x, ss) | !ss.is-nil ->
      val parent = Path(x, ss.init)
      val others = match ss.last
        Just(SField) -> tr.ch-fields.get-default(parent, []).filter(fn(q) q != p)
        Just(s) -> s.sibling.list.map(fn(t) child(parent, t))
        Nothing -> []
      others.filter(fn(q) !tr.ch-trivial.member(q))
    _ -> []

// A child without siblings (that are not of a trivial type) is all of its parent, so a use of
// it is a use of the parent: references are counted for the parent.
fun key(tr: children, p: path): div path
  match p
    Path(x, ss) | !ss.is-nil -> if siblings-of(tr, p).is-nil then key(tr, Path(x, ss.init)) else p
    _ -> p

fun key-of(x: path): lin path
  gets(fn(tr) key(tr, x))

// Counts never overlap: no count is for a path below another. A path comes right after its
// prefixes, as every path between them has the same prefix, so the only count above a path
// `q` is the largest one before it, and the counts below `q` come right after it. This lets
// `insert-count` resolve the overlaps an insertion would create in O(log n), plus the counts
// below the new path.

fun add-count(m: counts, (p, x): (path, int)): div counts
  val c = m.lookup(p).default(0) + x
  if c == 0 then m.remove(p) else m.set(p, c)

// Add `n` references to `k`: a count above `k` is split toward it, and the references to `k`
// are split toward the counts below it.
fun insert-count(tr: children, k: path, n: int, m: counts): div counts
  if n == 0 then m
  else match m.lookup-lt(k)
    Just((a, c)) | k.within(a) -> add-count(split(tr, a, c, [k]).foldl(m.remove(a), add-count), (k, n))
    _ -> split(tr, k, n, below(k, m).map(fst)).foldl(m, add-count)

// counts from references to paths that can overlap
fun from-counts(tr: children, ps: list<(path,int)>): div counts
  ps.foldl(map/empty(), fn(m, (p, n)) insert-count(tr, p, n, m))

// the references to `k`, which a count above it includes
fun count(m: counts, k: path): int
  match m.lookup-le(k)
    Just((p, n)) | k.within(p) -> n
    _ -> 0

// Count the references to a variable with one of the `keys` below it as references to its
// children. One lookup per key, so `keys` should be the smaller side.
fun refine(tr: children, keys: list<path>, m: counts): div counts
  keys.foldl(m) fn(m', q)
    match m'.lookup-lt(q)
      Just((p, n)) | q.within(p) -> split(tr, p, n, [q]).foldl(m'.remove(p), fn(m'', (r, x)) insert-count(tr, r, x, m''))
      _ -> m'

// `refine` of a small `m` by the paths of `big`: for each count, a range query for the paths
// below it (they come right after it)
fun refine-from(tr: children, big: map<path,a>, m: counts): div counts
  from-counts(tr, m.list.flatmap(fn((p, n)) split(tr, p, n, below(p, big).map(fst))))

// the entries of `m` strictly below `p`
fun below(p: path, m: map<path,a>): div list<(path,a)>
  m.after-while(p, fn(q) q.within(p))

// `n` references to `p` as references to the children on the way to each path `qs` below it.
// The paths are grouped by their child of `p` once, as products can have hundreds of fields.
fun split(tr: children, p: path, n: int, qs: list<path>): div list<(path,int)>
  val sqs = qs.flatmap fn(q)
    if !q.within(p) then [] else match steps-from(p, q)
      Cons(s, _) -> [(s, q)]
      Nil -> []
  match sqs
    Nil -> [(p, n)]
    Cons((s, _), _) ->
      val by-step = sqs.foldl(map/empty(), fn(m, (t, q)) m.set(t, Cons(q, m.lookup(t).default([]))))
      val c0 = child(p, s)
      Cons(c0, siblings-of(tr, c0)).flatmap fn(c)
        steps-from(p, c).flatmap fn(t)
          match by-step.lookup(t)
            Just(rs) -> split(tr, c, n, rs)
            Nothing -> [(key(tr, c), n)]

// The counts `f a1 a2 b1 b2` at each variable, from the counts of the small side `(a1,a2)`
// and the large side `(b1,b2)`, where `f` gives `b1` wherever `a1` and `a2` have none. Only
// the variables of the small side change, so this costs O(s · log b) for the sizes `s` and `b`
// of the two sides, plus the paths of the large side below a path of the small one. The small
// side is refined by the paths of the large side below it and by its own, then the large side
// by the result. Each result replaces the count at its path through `insert-count`.
fun pointwise(tr: children, keep: (int) -> bool, f: (int, int, int, int) -> int, (a1, a2): (counts, counts), (b1, b2): (counts, counts)): div counts
  fun in-big(m: counts): div counts
    refine-from(tr, b1, refine-from(tr, b2, m))
  val a1s = in-big(a1)
  val a2s = in-big(a2)
  val a1' = refine(tr, a2s.keys, a1s)
  val a2' = refine(tr, a1s.keys, a2s)
  val ks = set/from-list(a1'.keys).union(set/from-list(a2'.keys)).list
  val b1' = refine(tr, ks, b1)
  val b2' = refine(tr, ks, b2)
  ks.foldl(b1') fn(m, k)
    val v = f(count(a1', k), count(a2', k), count(b1', k), count(b2', k))
    insert-count(tr, k, (if keep(v) then v else 0) - count(m, k), m)

// the smaller and the larger of two counts
fun by-size(a: counts, b: counts): (counts, counts)
  if a.size <= b.size then (a, b) else (b, a)

// Count the references to all children of a variable as references to the variable. Like
// `[own-pair]` and `[own-child]` of the paper, read bottom-up, this happens only where a
// destructuring binds the children, so that alternatives that take a variable apart differently
// agree on it.
fun roll-up(tr: children, m: counts): div counts
  val found = m.list.find-maybe fn((p, n))
    val qs = siblings-of(tr, p)
    if !qs.is-nil && qs.all(fn(q) m.lookup(q) == Just(n)) then Just((p, qs, n)) else Nothing
  match found
    Just((p as Path(x, ss), qs, n)) -> roll-up(tr, insert-count(tr, key(tr, Path(x, ss.init)), n, Cons(p, qs).foldl(m, fn(m', q) m'.remove(q))))
    Nothing -> m

// The steps to an alternative of a variable: the variables below one exist only in it.
fun alternative(s: step): bool
  match s
    SInjV -> True
    SInjA -> True
    SRest -> True
    SLo -> True
    SHi -> True
    SWhnf -> True
    SDelay -> True
    SOpen -> True
    SSome -> True
    SField -> False
    SPack -> False
    SDeref -> False
    SCast -> False
    SRoll -> False
    SContents -> False
    SCredit -> False

// The references needed at and below the alternative `a` of a variable, as references needed at
// its key, the scrutinee's. No term outside the alternative names the variables below it, so
// there each has as many references as the scrutinee, but `split` would take them for parts
// other than those below another alternative of the scrutinee, which are the same.
fun lift-peak(tr: children, a: path, m: counts): div counts
  val in-a = m.lookup(a).map(fn(n) (a, n)).list ++ below(a, m)
  match in-a.map(snd)
    Nil -> m
    Cons(n0, ns) -> upper(tr, in-a.foldl(m, fn(m', (p, _)) m'.remove(p)), map/empty().set(key(tr, a), ns.foldl(n0, max)))

fun plus(tr: children, a: counts, b: counts): div counts
  val (s, lg) = by-size(a, b)
  pointwise(tr, fn(v) v != 0, fn(x, _, y, _) x + y, (s, map/empty()), (lg, map/empty()))

fun minus(tr: children, a: counts, b: counts): div counts
  plus(tr, a, b.map(fn(n) 0 - n))

// the larger number of references to each variable (a missing one is 0) of two counts that
// are not negative
fun upper(tr: children, a: counts, b: counts): div counts
  val (s, lg) = by-size(a, b)
  pointwise(tr, fn(v) v > 0, fn(x, _, y, _) max(x, y), (s, map/empty()), (lg, map/empty()))

// uses

val no-use = Usage(map/empty(), map/empty(), set/empty(), set/empty(), False)

// `u1` is evaluated before `u2`
fun and-then(u1: usage, u2: usage): lin usage
  u2.unique.list.foreach fn(p)
    if Cons(p, prefixes(p)).any(fn(r) u1.borrowed.member(r)) then
      q-fail("unique use of a variable after a borrowed use: " ++ p.show)
  val tr = get()
  // The references needed before `u1` (`max p1 (n1 + p2)` at each variable) only change
  // where the smaller side has counts. Where `u2` has none, they are those of `u1`, as no
  // term consumes more references than it needs before it (`net` is at most `peak`).
  val peak = if u1.net.size + u1.peak.size <= u2.peak.size
    then pointwise(tr, fn(v) v > 0, fn(n1, p1, p2, _) max(p1, n1 + p2), (u1.net, u1.peak), (u2.peak, map/empty()))
    else pointwise(tr, fn(v) v > 0, fn(p2, _, p1, n1) max(p1, n1 + p2), (u2.peak, map/empty()), (u1.peak, u1.net))
  Usage(plus(tr, u1.net, u2.net), peak, u1.borrowed.union(u2.borrowed), u1.unique.union(u2.unique), u1.diverges || u2.diverges)

// the uses of terms that are evaluated in order
fun uses(cs: list<() -> lin usage>): lin usage
  cs.foldl(no-use, fn(u, c) and-then(u, c()))

// a term is evaluated before another
fun before(c1: () -> lin usage, c2: () -> lin usage): lin usage
  uses([c1, c2])

// Every returning branch must consume the same references. A scrutinee known to
// be trivial has none, even when one branch consumes a product containing it.
fun branches(us: list<usage>): lin usage
  fun joined(c: counts, d: bool): lin usage
    val tr = get()
    Usage(c, us.foldr(map/empty(), fn(u, m) upper(tr, u.peak, m)), unions(us.map(borrowed)), unions(us.map(unique)), d)
  match us.filter(fn(u) !u.diverges)
    Cons(u, rest) ->
      val tr = get()
      val trivial = ask().trivial-scruts
      fun relevant(c: counts): div counts
        refine(tr, trivial, c).filter(fn(p, _) !trivial.any(fn(t) p.within(t)))
      rest.foreach fn(u')
        if !relevant(minus(tr, u.net, u'.net)).is-empty then
          q-fail("branches consume different variables: " ++ u.net.list.show-counts ++ " vs. " ++ u'.net.list.show-counts)
      joined(u.net, False)
    Nil -> joined(map/empty(), !us.is-nil)

fun show-counts(cs: list<(path,int)>): string
  "[" ++ cs.map(fn((p, n)) "(" ++ p.show ++ "," ++ n.show ++ ")").join(",") ++ "]"

// Leaving the scope of owners with their mode: an owned one must be consumed once (as unique
// only if it is unique), unless the use diverges, and a borrowed one not at all, and neither
// may be needed when no reference is left. An owner given several times holds as many
// references.
fun leave(xs: list<(path,mode)>, u: usage): lin usage
  val tr = get()
  val zs = xs.map(fn((x, m)) (key(tr, x), owner-of(tr, x, m)))
  fun mine(p: path): bool
    zs.any(fn((z, _)) p.within(z))
  val held = from-counts(tr, zs.map(fn((z, _)) (z, 1)))
  val left = refine(tr, held.keys, minus(tr, u.net, from-counts(tr, zs.filter(fn((_, m)) owning(m)).map(fn((z, _)) (z, 1)))))
  val peak = refine(tr, held.keys, u.peak)
  left.list.foreach fn((p, n))
    if mine(p) && (n > 0 || !u.diverges) then
      q-fail((if n < 0 then "owned variable is not consumed: " else "variable is consumed more often than it is owned: ") ++ p.show)
  peak.list.foreach fn((p, n))
    if mine(p) && n > count(held, p) then q-fail("use of a consumed variable: " ++ p.show)
  u.unique.list.foreach fn(p)
    zs.foreach fn((z, m))
      if p.within(z) && child-mode(tr, z, m, p) != Unique then
        q-fail("unique use of a variable that is not unique: " ++ p.show)
  Usage(left.filter(fn(p, _) !mine(p)), peak.filter(fn(p, _) !mine(p)),
      u.borrowed.filter(fn(p) !mine(p)), u.unique.filter(fn(p) !mine(p)), u.diverges)

fun with-owners(xs: list<(path,mode)>, action: () -> lin a): lin a
  val os = map/from-list(xs).union(ask().owners)
  local(fn(le: linear-env) le(owners = os), action)

// the scope of binders that are new roots with a mode
fun roots(env: env, m: mode, bs: list<(path,ty)>, check: () -> lin usage): lin usage
  val xs = bs.filter(fn((_, t)) !trivial-ty(env, t)).map(fn((x, _)) (x, m))
  leave(xs, with-owners(xs, check))

// a body (of a function or closure) whose only variables are its parameters
fun closed(ps: list<(path,mode)>, check: () -> lin usage): lin ()
  val os = map/from-list(ps)
  val u = local(fn(le: linear-env) le(owners = os), check)
  leave(ps, u)
  ()

// variables

// The mode of a variable `x` below an owner `z` of mode `m`, as in the structural rules of the
// paper: a descendant that is all of `z` (`key`) has the mode of `z`, and any other is at most
// owned. In particular, the contents of a unique box are not unique, as they are not all of
// it: only the box holds the only reference to its block (the paper's `[box]`).
fun child-mode(tr: children, z: path, m: mode, x: path): div mode
  if m == Unique && key(tr, x) != key(tr, z) then Owned else m

// the mode of a variable: its mode as a descendant of the longest variable on its path that is
// an owner
fun owner-mode(x: path): lin mode
  val os = ask().owners
  val tr = get()
  val found = Cons(x, prefixes(x).reverse).find-maybe fn(p)
    os.lookup(p).map(fn(m) child-mode(tr, p, owner-of(tr, p, m), x))
  match found
    Just(m) -> m
    Nothing -> q-fail("unbound variable " ++ x.show)

fun trivial-var(env: env, g: gamma, x: path): div bool
  match g.lookup(x)
    Just(t) -> trivial-ty(env, t)
    Nothing -> False

// A use of a reference that is not of a trivial type: it consumes `n` references (as unique
// if the mode is) and borrows the variable if `b`. A persistent variable needs none, and is
// neither duplicated nor used as unique.
fun use-var(env: env, g: gamma, m: mode, n: int, b: bool, x: path): lin usage
  if trivial-var(env, g, x) then no-use
  elif persistent(get(), x) then
    if m == Unique then q-fail("unique use of a persistent variable: " ++ x.show)
    if n < 0 then q-fail("duplication of a persistent variable: " ++ x.show)
    no-use
  else
    val o = owner-mode(x)
    if m == Unique && o == Borrowed then q-fail("unique use of a variable that is not unique: " ++ x.show)
    val p = key-of(x)
    Usage(if n == 0 then map/empty() else map/empty().set(p, n), map/empty().set(p, 1),
        if b then set/empty().add(p) else set/empty(), if m == Unique then set/empty().add(p) else set/empty(), False)

// consume a reference
fun consume(env: env, g: gamma, x: path): lin usage
  use-var(env, g, Owned, 1, False, x)

fun unique-name(env: env, g: gamma, x: path): lin usage
  use-var(env, g, Unique, 1, False, x)

// borrow a variable, or only read it
fun inspect(env: env, g: gamma, x: path): lin usage
  use-var(env, g, Borrowed, 0, True, x)

fun read-var(env: env, g: gamma, x: path): lin usage
  use-var(env, g, Borrowed, 0, False, x)

// values

fun owned-v(env: env, g: gamma, v: vval): lin usage
  fun children-of(): lin usage
    var cs := []
    descend-v(fn(a) { cs := Cons(fn() owned-a(env, g, a), cs); a }, fn(w) { cs := Cons(fn() owned-v(env, g, w), cs); w }, v)
    uses(cs.reverse)
  match v
    Var(x) -> consume(env, g, x)
    UnitV -> no-use
    Lit -> no-use
    NoReuse -> no-use
    Inj -> children-of()
    Tuple -> children-of()
    Ptr -> children-of()
    Pack -> children-of()
    TyApp -> children-of()
    Up -> children-of()
    Hole -> no-use
    Context(_, k) -> owned-v(env, g, k)
    Some(w) -> owned-v(env, g, w)
    Null -> no-use

fun owned-a(env: env, g: gamma, v: aval): lin usage
  match v
    Fun ->
      owned-params(infer-a(env, g, v))
      no-use
    Lam(ps, _, e) ->
      if !ps.all(fn((_, m, _)) m == Owned) then q-fail("closure with parameters that are not owned: " ++ v.ppr)
      val caps = fv-a(v).list
      closed(caps.filter(fn(x) !trivial-var(env, g, x)).map(fn(x) (x, Owned)) ++ params(env, ps),
             { check-e(env, bind-all(ps.map(fn((x, _, t)) (x, V(t))), g), map/empty(), Owned, e) })
      uses(caps.map(fn(x) fn() consume(env, g, x)))
    UnitA -> no-use
    InjA(_, _, w) -> owned-a(env, g, w)
    Roll(_, w) -> owned-a(env, g, w)
    InjLazy(_, _, w) -> owned-a(env, g, w)
    Box(w) -> owned-v(env, g, w)
    Constant -> no-use
    Scalar(w) -> owned-v(env, g, w)
    OpenCon(_, _, vs) -> uses(vs.map(fn(w) fn() owned-v(env, g, w)))
    // the value is evaluated before the block is written
    BoxAt(r, w) -> uses([fn() owned-v(env, g, w), fn() consume(env, g, r)])

// a unique value is a unique variable, a fresh context, or a structural value of unique values
fun unique-v(env: env, g: gamma, v: vval): lin usage
  match v
    Var(x) -> unique-name(env, g, x)
    UnitV -> no-use
    Lit -> no-use
    Inj(_, _, w) -> unique-v(env, g, w)
    Tuple(vs) -> uses(vs.map(fn(w) fn() unique-v(env, g, w)))
    Pack(_, _, w) -> unique-v(env, g, w)
    Context(_, k) -> owned-v(env, g, k)
    Some(w) -> unique-v(env, g, w)
    Null -> no-use
    Up(w) -> unique-v(env, g, w)
    _ -> q-fail("unique use of a value that is not unique: " ++ v.ppr)

fun borrowed-v(env: env, g: gamma, v: vval): lin usage
  match v
    Var(x) -> inspect(env, g, x)
    Lit -> no-use
    UnitV -> no-use
    TyApp(w) -> borrowed-v(env, g, w)
    Inj(_, _, w) -> borrowed-v(env, g, w)
    Tuple(vs) -> uses(vs.map(fn(w) fn() borrowed-v(env, g, w)))
    Pack(_, _, w) -> borrowed-v(env, g, w)
    Some(w) -> borrowed-v(env, g, w)
    Null -> no-use
    Up(w) -> borrowed-v(env, g, w)
    _ -> q-fail("borrowed use of a value that is not structural: " ++ v.ppr)

// closures only have owned parameters
fun owned-params(a: atype): lin ()
  fun modes(t: atype): list<mode>
    match t
      AFun(ps) -> ps.map(fst)
      AForall(_, u) -> modes(u)
      _ -> []
  if !modes(a).all(fn(m) m == Owned) then q-fail("closure with parameters that are not owned: " ++ a.ppr)

// expressions

fun check-e(env: env, g: gamma, js: joins, q: mode, expr: vexpr): lin usage
  fun destruct-e(t: ty, v: vval, alts: list<(list<path>, vexpr)>): lin usage
    val tss = alt-types(env, t, expr)
    val nulls = match expr { IsNull -> True; _ -> False }
    destruct(env, g, js, q, nulls, v, zip(alts, tss).map(fn(((xs, e), ts)) (zip(xs, ts), e)))
  match expr
    // the binder is a copy of trivial contents, which reads the scalar
    Unscalar(z, x, e) ->
      val t = infer-var(g, z)
      match alt-types(env, t, expr)
        [[tx]] -> before({ read-var(env, g, z) }, { check-e(env, bind-all([(x, tx)], g), js, q, e) })
        _ -> q-fail("unscalar without one alternative of one binder")
    _ -> match destruct-a-of(expr)
      Just(ds) -> destruct-e(infer-var(g, ds.scrut), Var(ds.scrut), ds.alts)
      Nothing -> match destruct-v-of(expr)
        Just(ds) -> destruct-e(V(infer-v(env, g, ds.scrut)), ds.scrut, ds.alts)
        Nothing -> check-plain(env, g, js, q, expr)

fun check-plain(env: env, g: gamma, js: joins, q: mode, expr: vexpr): lin usage
  fun owned-result(): lin ()
    if q == Unique then q-fail("unique result of an expression without one: " ++ expr.ppr)
  // owned and unique arguments (and captured variables) first: a borrowed argument must not
  // be derived from one of them
  fun args(caps: list<(path,mode)>, ms: list<mode>, vs: list<vval>): lin usage
    val mvs = zip(ms, vs)
    uses(mvs.flatmap(fn((m, v)) if m == Owned then [fn() owned-v(env, g, v)] else []) ++
         caps.flatmap(fn((x, m)) if m == Owned then [fn() consume(env, g, x)] else []) ++
         mvs.flatmap(fn((m, v)) if m == Unique then [fn() unique-v(env, g, v)] else []) ++
         caps.flatmap(fn((x, m)) if m == Unique then [fn() unique-name(env, g, x)] else []) ++
         mvs.flatmap(fn((m, v)) if m == Borrowed then [fn() borrowed-v(env, g, v)] else []) ++
         caps.flatmap(fn((x, m)) if m == Borrowed then [fn() inspect(env, g, x)] else []))
  match expr
    Ret(v) -> if q == Unique then unique-v(env, g, v) else owned-v(env, g, v)
    // the binder is unique if it is used as unique (and the expression's result is unique)
    Let(x, t, e1, e2) ->
      val u2 = with-owners([(x, Owned)], { check-e(env, g.set(x, V(t)), js, q, e2) })
      val m = if u2.unique.member(x) then Unique else Owned
      val u1 = check-e(env, g, map/empty(), m, e1)
      and-then(u1, leave(if trivial-ty(env, V(t)) then [] else [(x, m)], u2))
    // a persistent root, which holds no reference
    LetGlob(x as Path(r, _), y, ts, e) ->
      val t = glob-type(env, y, ts)
      modify(fn(tr: children) tr(ch-persistent = tr.ch-persistent.add(r)))
      roots(env, Borrowed, [(x, V(t))], { check-e(env, g.set(x, V(t)), js, q, e) })
    // the test consumes the token, and each branch has a new one
    IfYielding(v, (k3, e3), (k2, e2)) ->
      not-live-across-yield(g, [e2, e3])
      fun branch-e(k: path, e: vexpr): lin usage
        leave([(k, Owned)], with-owners([(k, Owned)], { check-e(env, g.set(k, V(VToken)), js, q, e) }))
      val u3 = branch-e(k3, e3)
      val u2 = branch-e(k2, e2)
      val u = owned-v(env, g, v)
      and-then(u, branches([u3, u2]))
    // control never gets here, so every reference counts as consumed
    Unreachable -> no-use(diverges = True)
    Call(f, _, vs) ->
      if q == Unique && result-mode(env, f) != Unique then
        q-fail("unique result of a call to a function without one: " ++ f.show)
      args([], param-modes(env, f, vs.length), vs)
    Jump(j, _, vs) -> match js.lookup(j)
      Just((ms, caps, d)) ->
        val u = args(caps, ms, vs)
        u(diverges = d)
      Nothing -> q-fail("jump to unknown join point " ++ j.show)
    // the captured variables that are not descendants of other captured variables, including those
    // of the join points that the body jumps to
    Join(j, _, ps, e1, e2) ->
      val targets = jump-targets(e1)
      val jcaps = js.list.filter(fn((k, _)) targets.member(k)).flatmap(fn((_, (_, cs, _))) cs.map(fst))
      val fvs = fv-e(e1).difference(set/from-list(ps.map(fn((x, _, _)) x))).union(set/from-list(jcaps)).list
      val tr = get()
      val xs = fvs.filter(fn(x) !trivial-var(env, g, x) && !fvs.any(fn(y) y != x && x.within(y)))
      // the captures by their keys: one for each key (a cast `z.cast` is all
      // of `z`, for example), and none below another
      fun covers(y: path, x: path): div bool
        key(tr, x).within(key(tr, y)) && (key(tr, x) != key(tr, y) || cmp(y, x) == Lt)
      val reps = xs.filter(fn(x) !xs.any(fn(y) y != x && covers(y, x)))
      val jowners = map/from-list(params(env, ps) ++ xs.map(fn(x) (x, Unique)))
      val u = local(fn(le: linear-env) le(owners = jowners),
                    { check-e(env, bind-all(ps.map(fn((x, _, t)) (x, V(t))), g), js, q, e1) })
      val caps = reps.flatmap(fn(x) captured(u, x))
      leave(params(env, ps) ++ caps, u)
      check-e(env, g, js.set(j, (ps.map(fn((_, m, _)) m), caps, u.diverges)), q, e2)
    // bodies, like those of functions, in which only the group is in scope, and whose
    // captures (those of all bodies) are borrowed: every jump lends them
    JoinRec(_, ds, e) ->
      val fvs = unions(ds.map(fn(JoinDef(_, _, ps, e1)) fv-e(e1).filter(fn(y) !ps.any(fn((x, _, _)) y.within(x))))).list
      val caps = fvs.filter(fn(x) !trivial-var(env, g, x) && !fvs.any(fn(y) y != x && x.within(y))).map(fn(x) (x, Borrowed))
      val group : joins = map/from-list(ds.map(fn(JoinDef(j, _, ps, _)) (j, (ps.map(fn((_, m, _)) m), caps, False))))
      ds.foreach fn(JoinDef(_, _, ps, e1))
        closed(params(env, ps) ++ caps, { check-e(env, bind-all(ps.map(fn((x, _, t)) (x, V(t))), g), group, q, e1) })
      check-e(env, g, group.union(js), q, e)
    App(f, vs) ->
      match infer-var(g, f)
        A(a) -> owned-params(a)
        _ -> q-fail("unboxed function operand")
      uses(Cons(fn() consume(env, g, f), vs.map(fn(v) fn() owned-v(env, g, v))))
    Gen(_, e) -> check-e(env, g, map/empty(), Owned, e)
    Drop(x, e) ->
      if persistent(get(), x) then q-fail("drop of a persistent variable: " ++ x.show)
      before({ consume(env, g, x) }, { check-e(env, g, js, q, e) })
    Free(r, e) -> before({ consume(env, g, r) }, { check-e(env, g, js, q, e) })
    Dup(n, x, e) ->
      match check-dup-type(infer-var(g, x))
        Left(msg) -> q-fail(msg)
        Right -> ()
      before({ use-var(env, g, Borrowed, 0 - n, True, x) }, { check-e(env, g, js, q, e) })
    // the test reads the variable without borrowing it, which is unique in the first branch
    IsUnique(x, e1, e2) ->
      val m = owner-mode(x)
      if m == Borrowed then q-fail("uniqueness test of a variable that is not owned: " ++ x.show)
      val z = key-of(x)
      val u1 = check-e(env, unique-gamma(g, x), js, q, e1)
      val u2 = check-e(env, g, js, q, e2)
      before({ read-var(env, g, x) }, { branches([u1(unique = u1.unique.remove(z)), u2]) })
    // the test reads the credit, which is empty in the second branch: the test consumes it there
    IfFull(r, e1, e2) ->
      val u1 = check-e(env, g, js, q, e1)
      val u2 = before({ consume(env, g, r) }, { check-e(env, g, js, q, e2) })
      before({ read-var(env, g, r) }, { branches([u1, u2]) })
    // a unique use of `z` that splits it into its contents and its block `z.credit`, which
    // the body consumes as children of `z`
    UnboxRu(z, e) ->
      val g' = unbox-ru-gamma(g, z)
      val u = unique-name(env, g, z)
      before({ u(net = map/empty()) }, { check-e(env, g', js, q, e) })
    // a copy of the block of `z`, which only reads the block `z.credit`, as a new root
    CopyRu(z, r, e) ->
      val g' = copy-ru-gamma(g, z, r)
      val c = key-of(child(z, SCredit))
      val tr' = bound-type(g', r)
      before({ no-use(peak = map/empty().set(c, 1)) }, { roots(env, Owned, [(r, tr')], { check-e(env, g', js, q, e) }) })
    // a fresh block with the header of `z`, which does not read the block of `z`, as a new root
    AllocRu(z, r, e) ->
      val g' = alloc-ru-gamma(g, z, r)
      val tr' = bound-type(g', r)
      roots(env, Owned, [(r, tr')], { check-e(env, g', js, q, e) })
    // the same for an owned box, whose block becomes a cell
    Lock(z, e) ->
      val g' = lock-gamma(g, z)
      val u = consume(env, g, z)
      before({ u(net = map/empty()) }, { check-e(env, g', js, q, e) })
    // appending and copying give a unique context, plugging and memoizing an owned value
    Append(c, d) -> uses([fn() unique-v(env, g, c), fn() unique-v(env, g, d)])
    CtxCopy(c) -> owned-v(env, g, c)
    CastEv(_, _, e) ->
      owned-result()
      check-e(env, g, map/empty(), Owned, e)
    // the region makes its token, which its body consumes
    Total(k, e) ->
      owned-result()
      leave([(k, Owned)], with-owners([(k, Owned)], { check-e(env, g.set(k, V(VToken)), map/empty(), Owned, e) }))
    Plug(c, v) ->
      owned-result()
      uses([fn() unique-v(env, g, c), fn() owned-v(env, g, v)])
    // after `lazy`, only a cell is memoized (not `[memoize-ptr]`)
    Memoize(c, _, _, v) -> match infer-v(env, g, c)
      VCell ->
        owned-result()
        uses([fn() owned-v(env, g, v), fn() owned-v(env, g, c)])
      _ -> q-fail("memoizing into a non-cell: " ++ c.ppr)
    CaseLit(v, alts, dflt) ->
      before({ borrowed-v(env, g, v) }, { branches(Cons(dflt, alts.map(snd)).map(fn(e) check-e(env, g, js, q, e))) })
    _ -> q-fail("unexpected destructuring form")

// the type that a reuse rule gave its new root
fun bound-type(g: gamma, r: path): lin ty
  match g.lookup(r)
    Just(t) -> t
    Nothing -> q-fail("the reuse binder is not bound: " ++ r.show)

// A variable is captured unique if the body uses it as unique (the jump then uses it as
// unique), borrowed if the body does not consume it, and owned otherwise, once for each
// reference that the body consumes, at the children it consumes them (the body may consume
// one child more often than another). (An owned variable that is captured borrowed is not
// consumed by the jump, which its scope then rejects.)
fun captured(u: usage, x: path): lin list<(path,mode)>
  val k = key-of(x)
  val tr = get()
  val consumed = refine(tr, [k], u.net).list.flatmap fn((p, n))
    if n > 0 && (p.within(k) || k.within(p)) then [(if k.within(p) then x else p, n)] else []
  if u.unique.member(k) then [(x, Unique)]
  elif consumed.is-nil then [(x, Borrowed)]
  else consumed.flatmap(fn((p, n)) replicate((p, Owned), n))

// No cell is live after a test of the yield flag in any of the expressions `es`.
fun not-live-across-yield(g: gamma, es: list<vexpr>): lin ()
  val live = unions(es.map(fv-e)).list.filter fn(y)
    match g.lookup(y)
      Just(V(VCell)) -> True
      _ -> False
  match live
    Cons(y, _) -> q-fail("cell live across a yield: " ++ y.show)
    Nil -> ()

// The binders of a destructuring of a variable are its children, which the scrutinee only reads.
// The binders of a destructuring of another value are new borrowed roots. In the null branch
// of `[is-null]` (`nulls`, the alternative without binders), the variable is the null, which
// holds no references, so it is trivial there.
fun destruct(env: env, g: gamma, js: joins, q: mode, nulls: bool, v: vval, alts: list<(list<(path,ty)>, vexpr)>): lin usage
  match v
    Var(z) ->
      val zc = key-of(z)
      // The children of a trivial type need no references. A binder of a trivial type
      // that is all of `z` (see `key`) makes `z` trivial in its alternative.
      fun alt(bs: list<(path,ty)>, e: vexpr): lin (bool, usage)
        val ts = bs.filter(fn((_, t)) trivial-ty(env, t)).map(fst)
        val fields = destructed(g, z, bs).list.map(fn((p, t)) (p, fields-at(p, t)))
        val trivial = bs.map(fn((x, t)) (x, trivial-ty(env, t))) ++ fields.flatmap(fn((_, fs)) fs.map(fn((y, _, u)) (y, trivial-ty(env, V(u)))))
        val prods = fields.filter(fn((_, fs)) !fs.is-nil).map(fn((p, fs)) (p, fs.map(fn((y, _, _)) y)))
        val tr0 = get()
        put(record(trivial, prods, tr0))
        val tr = get()
        val whole = !trivial-var(env, g, z) && (ts.any(fn(x) key(tr, x) == zc) || (nulls && bs.is-nil))
        fun check(): lin usage
          check-e(env, bind-all(bs, g), js, q, e)
        val u = if whole then local(fn(le: linear-env) le(trivial-scruts = Cons(zc, le.trivial-scruts)), check) else check()
        val tr' = get()
        fun view(b: path): list<path>
          match steps-from(z, b)
            Cons(s, _) | alternative(s) -> [child(z, s)]
            _ -> []
        val views = set/from-list(bs.flatmap(fn((b, _)) view(b)))
        (whole, u(net = roll-up(tr', u.net), peak = views.list.foldr(u.peak, fn(a, m) lift-peak(tr', a, m))))
      val rs = alts.map(fn((bs, e)) alt(bs, e))
      val tr = get()
      // where `z` is trivial, it has as many references as in the other alternatives,
      // or, if those all diverge, as many as it holds (one if it is owned)
      fun inside(c: counts): div counts
        refine(tr, [zc], c).filter(fn(p, _) p.within(zc))
      fun outside(c: counts): div counts
        refine(tr, [zc], c).filter(fn(p, _) !p.within(zc))
      fun adopt(c: counts, u: usage): div usage
        u(net = plus(tr, outside(u.net), c), peak = outside(u.peak))
      fun held(m: mode): counts
        if owning(m) then map/empty().set(zc, 1) else map/empty()
      val returning = rs.filter(fn((whole, u)) !whole && !u.diverges).map(snd)
      val u = match returning
        Cons(u0, _) -> branches(rs.map(fn((whole, u)) if whole then adopt(inside(u0.net), u) else u))
        Nil ->
          if rs.any(fst) && rs.any(fn((_, u)) u.diverges) then
            val m = owner-mode(z)
            branches(rs.map(fn((whole, u)) if whole then adopt(held(m), u) else u))
          else branches(rs.map(snd))
      before({ if trivial-var(env, g, z) then no-use else read-var(env, g, z) }, { u })
    // the binders borrow the variables of the scrutinee for the whole alternative
    _ -> uses([fn() borrowed-v(env, g, v),
               fn() branches(alts.map(fn((bs, e)) roots(env, Borrowed, bs, { check-e(env, bind-all(bs, g), js, q, e) }))),
               fn() borrowed-v(env, g, v)])

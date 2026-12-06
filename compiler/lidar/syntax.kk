//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// The typed intermediate language.
//
// Each form below carries its typing rule. The rules follow the unboxing and linearity calculus
// of the fiplazy paper, with the changes recorded in FINDINGS.md. `CheckTypes` checks the types
// and `CheckLinear` the modes (after Perceus). Keep the rules and the checkers in sync.
//
// Contexts and judgements
//
// Γ ::= ∅ | Γ, x :q V | Γ, x :q A             variables
// J ::= ∅ | J, j : Γ_c; ∀ā. (q̄ V̄) -> W       join points in scope, with their captures
// Σ                                          signatures (`Sigs`) and datatypes (`TypeDefs`)
//
// Γ ⊢ a :q A       the boxed value a has type A
// Γ ⊢ v :q V       the unboxed value v has type V
// Γ | J ⊢ e : W    the expression e has type W and consumes every owned variable of Γ
// Γ | J ⊢ e :! W   the same, with a unique result
// ⊢ def            the top-level definition is well-typed
//
// `^Γ` marks every variable of Γ as borrowed. Rules omit J where they only pass it on to
// subexpressions in tail position; outside tail position J is ∅. The result mode works the
// same way: an expression in tail position has the mode of the expression around it (written
// `: W` for both), and one outside tail position is owned (except in `[let-unique]`). Only
// `[ret]`, `[call]` and the operations on contexts and cells have their own mode,
// and a jump has the mode of the body of its join point. A unique result can be used as an
// owned one.
//
// The tag of a box z, tag(z), is i if z is the binder of alternative i of a `[case-a]`, and 0
// otherwise (`Traversal.boxTag`).
//
// Structural rules
//
// Γ | J ⊢ e : W                       Γ, x :^ t, x :^ t | J ⊢ e : W
// ─────────────────────── [weaken]       ─────────────────────────────── [contract]
// Γ, x :^ t | J ⊢ e : W                   Γ, x :^ t | J ⊢ e : W
//
// - Variables of a trivial type are unrestricted and need no `dup` or `drop`. This includes
// the trivial contents of a box after the box is consumed, as `[bunbox]` copied them out.
// - A unique variable `x :! t` is owned and holds the only reference to its block. A borrowed
// use of x, or of a variable on its path, demotes it to `x : t`; branches agree on the
// weaker mode.
// - A persistent variable `x :* t` (bound by `[let-glob]`) refines a borrowed one: its block
// is never counted or freed, so it needs no `drop`, and an owned use needs no `dup`. It is
// never dropped, duplicated or tested for uniqueness, and a unique position rejects it.
// Persistence is shallow: the variables below x with the same blocks (at every step but
// `contents`, `credit` and the fields of `[case-open]`, `Traversal.sameBlock`) are
// persistent, but the contents of its boxes are borrowed children, whose owned uses need a
// `dup`.
// - Borrowing is non-lexical, as in the paper, but the context is not ordered: the IR may
// borrow an owned variable z anywhere before z is consumed. The binders of a destructuring
// of z are its *children*, named by their paths (`z.left`, see `Path`). Borrowed uses of a
// child become invalid once z is consumed, so a call cannot borrow an argument that it also
// takes owned.
// - The children of an owned variable are owned. Consuming a child takes it out of its
// parent, and the parent is consumed once all of its children are: all fields of a product,
// the contents `z.contents` and the block `z.credit` of a box (which are not binders, see
// `[unbox-ru]`), or the single binder of any other destructuring. The binders of `[case-a]`, `[split-a]`, `[if-whnf]`, `[deref]`,
// `[let-cast]`, `[unroll]` and `[unpack]` stand for the parent itself (or its pointer): consuming or
// testing them consumes or tests the parent.
// - Γ is a multiset: `[dup]` adds another owned reference under the same name. A reference
// held by a child outlives its parent, as consuming the parent consumes one reference of
// each child: after `dup z.left; drop z`, the context still holds `z.left : V`.
// - Code generation reads a block only at `[bunbox]`, where it copies the contents out.
//
// Constructor contexts
//
// A context `c : ctx⟨A,B⟩` is an `A` with one hole of type `B*` (Koka's `cctx<a,b>`). It is
// either empty (`ctx □`, with A = B), or a pointer `res` to a block together with the address
// of the hole. The hole is a field of the last block on the *context path* from `res`:
// - the blocks on the path were allocated by `[ctx]` (or copied by the runtime), and each
// header records which field leads to the next block (or is the hole);
// - every block on the path except `res` is referenced only by the block before it;
// - the hole holds a placeholder that is not a pointer, so dropping `res` skips it.
// A unique context also holds the only reference to `res`, so `[plug]` can write the hole in
// place. Duplicating a context demotes it to owned; `[ctx-copy]` makes it unique again by
// copying the path. Nothing else can reach into the path. A fresh context `ctx K` is a value,
// but `[ctx-append]`, `[plug]` and `[ctx-copy]` write to existing blocks, so they are
// expressions.
//
// Effect yields
//
// Koka compiles effects to a monadic form: while an effect yields, a call returns a dummy
// value and sets a global flag. The dummy is the *null* of its type (see `V?` below): every
// pointer is Koka's shared `box-any`, the tags of sums and enums are all ones, and raw
// values are garbage. A function that may yield returns `W? ⊗ KCtx`, and the dummy is
// `ret (null, k)`. `[if-yielding]` tests the flag on the token (see "The effect token"
// below), and `[is-null]` extracts a W from a `W?`, so a missing or misplaced flag test is a
// semantic error, never a memory-safety one (apart from the unchecked `[cast-ev]` that
// removes a `?`). There is no subtyping: elaboration converts between W and `W?` with
// `[some]`, `[cast-ev]` or by eta-expansion. A result that may be the dummy has a `?` at the
// top of its type (beside the token, `Types.yields`); such a result is tested, or cast, where
// elaboration binds it.
//
// Nullable values
//
// `V?` has the layout of V, and its null is the dummy of a yield. If V has a *niche* (a
// pointer, or the tag of a sum or an enum, also as a leaf of a product: `Layout.niche`),
// the null has a pattern that no valid V has, and `[is-null]` tests it. Otherwise V is
// *full*: every bit pattern is a valid V, and `[is-null]` takes the value branch. `?` is an
// unboxed type former only: a type variable never stands for a `V?`, a heap block never
// contains one (`Types.wellNull`), and `V??` is `V?`. V contains no credits, cells or tokens.
//
// The effect token
//
// A function whose effect is more than `div` takes the token `KCtx` as its last parameter
// and returns it as the last field of its result: `(V̄, KCtx) -> W? ⊗ KCtx` if it may yield,
// and `(V̄, KCtx) -> W ⊗ KCtx` otherwise. The token stands for the state of the world,
// including the yield flag. It is linear (never duplicated or dropped, never in a heap block,
// under `?` or in a closure capture), so passes can neither drop nor reorder effectful calls
// or the tests of the flag (`[if-yielding]` consumes the token and gives a new one in both
// branches). It has no runtime representation: its layout is that of 𝟙, and code
// generation leaves out token parameters and arguments. Total and `div` code has no token;
// where it calls a function that needs one (an effect-polymorphic function at a total
// instance, a handler, a local variable), the code is a `[total]` region, which makes a
// token and drops the token of its result.
//
module compiler/lidar/syntax

import std/num/float64
import compiler/common/name
import compiler/common/name-collections
import std/data/map


// Types. Type variables range over boxed types: a value at type `a` has the unboxed type `a*`.
// Elaboration instantiates a Koka type argument V with `rep(V)`: `A` if `V = A*`, and otherwise
// Koka's `box` of V (`boxA(V)`), which also boxes the parameters and results of functions in V.
pub alias tvar = int

// modes q ::= · | ! | ^  (owned, unique, borrowed)
pub type mode
  Owned
  Unique
  Borrowed

// a unique value is also owned
pub fun mode/(==)(m1: mode, m2: mode): bool
  match (m1, m2)
    (Owned, Owned) -> True
    (Unique, Unique) -> True
    (Borrowed, Borrowed) -> True
    _ -> False

pub fun owning(m: mode): bool
  match m
    Owned -> True
    Unique -> True
    Borrowed -> False

// Boxed types A, B: what a pointer points to.
//
// - `Box V`, `1` and `⊕ᵢ Aᵢ` are *shapes*: their tags are known, so they can be destructured.
//   A `Box V` is always a heap block with a header, even for `𝟙`. Sums are flat: their
//   alternatives are `Box V` or `1` (so `a + 1` or `T⟨B̄⟩ + 1` is not a shape), indexed by their
//   positions among the constructors of their datatype, from 0. A sub-sum keeps the indices of
//   its alternatives. The IR knows no runtime's tags: a C generator maps the indices to them.
// - `Scalar raw` is Koka's `box` of a raw value: an immediate value, or a block allocated by
//   the runtime (such as a large `float64`). It has no tag, and it is never reused or tested
//   for uniqueness. `boxA` uses it for raw values and for products of one raw field
//   (`Types.scalarField`).
// - `a`, `a⟨B̄⟩` and `T⟨B̄⟩` without a definition are opaque: their values are only passed around.
// - `λā.A` only occurs as the argument of a higher-kinded variable, and applying it is
//   β-reduction. A partial application `T⟨B̄⟩` may occur there as well.
// - `T⟨B̄⟩` with a declaration `data T⟨ā⟩ := A` is a datatype, which may be recursive (also
//   mutually) and nested. Named types are compared by name: only `[roll]`, `[unroll]` and
//   `[memoize]` relate `T⟨B̄⟩` to `A[B̄/ā]` (iso-recursive types). Queries on layout and
//   triviality may look at the definition (`Env.dataBody`).
// - A lazy sum `L ~> S` is one flat sum at run time, split into the thunks L and the strict
//   alternatives S. Both are nonempty sums, with the indices of the datatype's constructors. A
//   lazy datatype has the indirection `Box(τ*)` among its thunks. Elaboration pads every thunk
//   to at least the size of the indirection (`Elab.TypeInfo.conFieldTypes`), so that any
//   thunk can be overwritten by one; `[memoize]` checks the size.
pub type atype
  ABox(contents: vtype)                       // Box V
  AScalar(rtype: raw-type)                         // Scalar raw
  AUnit                                       // 1
  ASum(alts: list<(int,atype)>)               // ⊕ᵢ Aᵢ, indexed by constructor positions
  ALazy(thunks: atype, strict: atype)         // L ~> S, a lazy sum of the thunks L and the strict alternatives S
  AFun(params: list<(mode,vtype)>, res: vtype) // (q̄ V̄) -> W, for top-level functions and closures alike
  AForall(tvars: list<tvar>, body: atype)     // ∀ā. A
  AVar(tv: tvar)                              // a
  AApp(tv: tvar, args: list<atype>)           // a⟨B̄⟩, an applied higher-kinded variable
  ACon(con-name: name, args: list<atype>)          // T⟨B̄⟩, a named type
  AAny                                        // any, the top type of `[up]`
  APrim(prim: prim)                           // int, string: the builtin abstract reference types
  ALam(tvars: list<tvar>, body: atype)        // λā. A, a partially applied type

// the builtin abstract reference types, the types of literals (`Lit`)
pub type prim
  PInt
  PString

// the sides of a lazy sum `L ~> S`: its strict alternatives S (`whnf`) and its thunks L (`delay`)
pub type side
  Whnf
  Delay

// Unboxed types V, W: values of a fixed size, without a header.
//
// - `A*` is the only pointer-sized type (`Types.isPtr`): a pointer to an `A`, or for a shape,
//   possibly an immediate value with its tag.
// - Types are equal up to renaming of bound variables and β-reduction.
// - A type is *trivial* if it contains no pointers (`Passes.Common.trivialTy`): `𝟙`, raw
//   types, and sums, products, existentials and named types of trivial types.
// - Any `⊕ᵢ Vᵢ` has a valid layout (`layout/sum-pads`): a tag, then each alternative after
//   padding boxes that keep its raw fields behind the scanned words of every alternative. A sum
//   that Koka accepts as a value type needs no padding and has Koka's layout.
// - `|V|` is the size of the heap block of a `Box V` (`Layout.blockSize`); unit has a block
//   with just a header. Fields are laid out in memory order, whatever the order of a product.
//   Heap blocks never contain credits or cells.
// - `ctx⟨A,B⟩` is a constructor context (see "Constructor contexts" above), with the layout of
//   `A* ⊗ B*`. It is not trivial.
// - A credit `◇n[k; p : V]` is the paper's space credit: an n-byte block, or nothing. A full
//   credit `◆n` always holds a block, and so does a nonempty context `ctx⁺`. A full one can be
//   used where one that may be empty is expected (`Query.expectV`), and branches that disagree
//   agree on the latter.
// - A cell `cell_n⟨τ⟩` is the n-byte block of a lazy value under evaluation (the paper's
//   locked location), represented by the block pointer. Its contents were taken out by
//   `[lock]`, and other references must see a τ once `[memoize]` fills it. Cells are linear:
//   never duplicated or dropped, but consumed by `[memoize]`, `[if-unique-cell]`, or a call or
//   jump with a cell parameter. They never occur inside another type or a closure, and are
//   never live across `[if-yielding]`. A `cell_n` can be used where `cell_m` is expected if m ≤ n.
// - `V?` is a `V` or its null, the dummy value of an effect yield (see "Nullable values"
//   above), with the layout of `V`.
// - `KCtx` is the effect token (see "The effect token" above), with the layout of `𝟙`. Like a
//   cell, it is linear, but it may be a field of a product.
pub type vtype
  VPtr(pointee: atype)                                     // A*
  VUnit                                                    // 𝟙
  VSum(alts: list<(sum-con,vtype)>)                            // ⊕ᵢ Vᵢ, n-ary (a Koka value type with several constructors)
  VProd(fields: list<(field,vtype)>)                       // ⊗ᵢ fᵢ: Vᵢ, n-ary with n ≥ 1 (the fields of a Koka constructor)
  VRaw(rtype: raw-type)                                         // raw: unboxed primitives (`int32`, `float64`, `char`, ...)
  VExists(tvars: list<tvar>, body: vtype)                  // ∃ā. V
  VReuse(fill: fill, size: int, desc: maybe<contents>)     // ◇n[k; p : V] or ◆n[k; p : V]: if nonempty, an n-byte block with tag k containing p
  VCtx(fill: fill, whole: atype, hole-type: atype)              // ctx⟨A,B⟩ or ctx⁺⟨A,B⟩: an A with a hole of type B*, nonempty if full
  VCell(size: int, lazy: atype)                            // cell_n⟨τ⟩: the n-byte block of a lazy value under evaluation
  VOrNull(body: vtype)                                     // V?: a V, or the dummy value of an effect yield (`Types.orNull`)
  VToken                                                   // KCtx: the effect token

// raw types: unboxed primitive values, named by their C type (Koka's `TypeInfo.rawType`; the
// unsigned integer types wider than `uint8` are only Lean's)
pub type raw-type
  RInt(itype: int-type)
  RChar
  RFloat64
  RFloat32

// a raw integer type: `int8` .. `int64`, `uint8` .. `uint64`, `ssize_t`, `size_t`, `intptr_t`
pub value struct int-type(sign: sign, width: width)

pub type sign
  Signed
  Unsigned

// the width of a raw integer type: WSize is that of `size_t`, WPtr that of `intptr_t`
pub type width
  W8
  W16
  W32
  W64
  WSize
  WPtr

// the literals of a raw integer type (those of a width that depends on the platform fit in
// 32 bits)
pub fun int-range(IntType(sign, w): int-type): (int, int)
  val b = match w
            W8 -> 8
            W16 -> 16
            W32 -> 32
            W64 -> 64
            WSize -> 32
            WPtr -> 32
  match sign
    Signed -> (0 - 2.pow(b - 1), 2.pow(b - 1) - 1)
    Unsigned -> (0, 2.pow(b) - 1)

// the name of a raw type in the IR (that of its C type, as in `int32_t`, without `_t`, except
// for the types of a width that depends on the platform)
pub fun raw-name(r: raw-type): string
  match r
    RChar -> "char"
    RFloat64 -> "float64"
    RFloat32 -> "float32"
    RInt(IntType(Signed, WSize)) -> "ssize_t"
    RInt(IntType(Unsigned, WSize)) -> "size_t"
    RInt(IntType(Signed, WPtr)) -> "intptr_t"
    RInt(IntType(Unsigned, WPtr)) -> "uintptr_t"
    RInt(IntType(Signed, w)) -> "int" ++ w.width-bits.show
    RInt(IntType(Unsigned, w)) -> "uint" ++ w.width-bits.show

// the raw types
pub val all-raws: list<raw-type>
  = [RChar, RFloat64, RFloat32] ++
    [Signed, Unsigned].flatmap fn(s) [W8, W16, W32, W64, WSize, WPtr].map fn(w) RInt(IntType(s, w))

// the bits of a width on a 64-bit platform
pub fun width-bits(w: width): int
  match w
    W8 -> 8
    W16 -> 16
    W32 -> 32
    W64 -> 64
    WSize -> 64
    WPtr -> 64

// The description `k; p : V` of a credit's block: the tag k in its header and its contents p,
// an unevaluated value of type V with |V| = n. A description carries no ownership: its names
// denote the values they were bound to, and need not be in scope. Descriptions are local to a
// definition, so the parameters and results of functions carry none (`Query.signature`), and
// those of join points do not mention the parameters (`[join]`). A pass may forget a
// description, just its tag (`_; p : V`, so that code generation writes it), or just its
// contents (`k; _ : V`, so that code generation writes all fields), but never invent one.
pub struct contents(tag: maybe<int>, value: maybe<vval>, vtype: vtype)

// A full credit `◆n` holds a block, while a credit `◇n` may be empty (`no-reuse`). Likewise, a
// full context `ctx⁺` has a `res` block, while a context `ctx` may be empty.
pub type fill
  Full
  MaybeEmpty

// t ::= A | V
pub type ty
  A(atype: atype)
  V(vtype: vtype)

// a datatype declaration `data T⟨ā⟩ := A` (see `AType`). A lazy datatype has a lazy sum as its
// body. Without a body (`int`, `string`, open types, ...) the named type is abstract. The labels
// of its constructors name the paths into its values (see `Path`); an abstract type has none.
//
// Only the body of a reference datatype is part of the typing rules. The other kinds of
// bodies, and the declared types of fields (`lblDecls`), are metadata for C generation, which
// names Koka's types as Koka's C backend does. They are not part of any type, and type
// equivalence ignores them: a value datatype is inlined at its uses (`V`), and an open or
// abstract one is never unrolled.
pub struct type-def(name: name, params: list<tvar>, body: type-body, labels: list<con-label>)

pub type type-body
  BodyRef(atype: atype)    // a reference datatype, `T⟨ā⟩ := A`
  BodyValue(vtype: vtype)  // a value datatype: the type its uses inline (`VRaw` for `int32`, `marker`, ...)
  BodyOpen                 // an extensible datatype, whose constructors are `SigCon`s
  BodyAbstract             // a reference datatype without constructors (`evv`, `ref`, ...)

// The label of a constructor: its name and the names of its fields (as in `conFieldNames`). A
// datatype has the labels of its constructors in the order of their indices, which start at 0.
// Printed paths name an alternative of a value of the datatype by its constructor, and a field
// of the alternative by the name of the field. The declared type of each field is the value
// datatype that the source names for it, if any (metadata, see `TypeDef`).
pub struct con-label(con-name: name, fields: list<field>, decls: list<maybe<name>>)

pub alias type-defs = name-map<type-def>

// Immediates: the literals of raw types, and the small integers of `int*` (`isSmallInt`). The
// type of a literal, `type(l)` (`Query.litType`), is `int*` (a builtin abstract type, `APrim`)
// or a raw type. A raw integer literal is in the range of its type (`intRange`).
pub type lit
  LitSmallInt(i: int)
  LitInt(itype: int-type, i: int)
  LitChar(c: char)
  LitFloat(f: float64)

// Constants: the literals that allocate, a big integer (not `isSmallInt`) or a string. A
// constant is a fresh block of a builtin abstract type, `type(c)` (`Query.constType`).
pub type constant
  ConstInt(i: int)
  ConstString(s: string)

// Integers that every runtime holds in an `int*` without an allocation (on 32-bit platforms
// too).
pub fun is-small-int(n: int): bool
  0 - 2.pow(29) <= n && n < 2.pow(29)

// an `int*` literal: an immediate if it is small, otherwise a constant
pub fun int-lit(n: int): vval
  if n.is-small-int then Lit(LitSmallInt(n)) else const-val(ConstInt(n))

// a `string*` literal
pub fun string-lit(s: string): vval
  const-val(ConstString(s))

// a pointer to a constant
pub fun const-val(c: constant): vval
  Ptr(APrim(c.const-prim), Constant(c))

pub fun const-prim(c: constant): prim
  match c
    ConstInt -> PInt
    ConstString -> PString

// the integer of an integer literal value: an immediate, or a pointer to a constant
pub fun int-value(v: vval): maybe<int>
  match v
    Lit(LitSmallInt(n)) -> Just(n)
    Lit(LitInt(_, n)) -> Just(n)
    Ptr(_, Constant(ConstInt(n))) -> Just(n)
    _ -> Nothing

// Variables are paths, as in the paper: a root followed by the steps of the destructurings
// that lead to the variable, outermost first. For example, `let ptr x = z.left` binds
// `z.left.deref`. A field of `[case-open]` adds two steps, its constructor and its field.
// The binders of other forms are roots, and each root is bound only once in a definition.
// `Paths` establishes these invariants after elaboration, and the other passes keep them.
pub struct path(root: name, steps: list<step>)

// the steps from the scrutinee of a destructuring form to its binders
pub type step
  SField(index: int, field: field)  // [proj]
  SInjV(index: int, alt: sum-con)       // [case]
  SPack                             // [unpack]
  SDeref                            // [deref]
  SCast                             // [let-cast]
  SRoll                             // [unroll]
  SInjA(index: int, alt: sum-con)       // [case-a]: an alternative
  SRest                             // or the default
  SLo                               // [split-a]
  SHi
  SWhnf                             // [if-whnf]
  SDelay
  SContents                         // [bunbox]: the contents
  SCredit                           // [unbox-ru], [lock]: the rest of the block
  SOpen(con-name: name)             // [case-open]
  SSome                             // [is-null]

// A step compares by its kind and index only: `con` and `field` name an alternative or a field for reading the IR.
fun step/ordinal(s: step): (int, int)
  match s
    SField(i) -> (0, i)
    SInjV(i) -> (1, i)
    SPack -> (2, 0)
    SDeref -> (3, 0)
    SCast -> (4, 0)
    SRoll -> (5, 0)
    SInjA(i) -> (6, i)
    SRest -> (7, 0)
    SLo -> (8, 0)
    SHi -> (9, 0)
    SWhnf -> (10, 0)
    SDelay -> (11, 0)
    SContents -> (12, 0)
    SCredit -> (13, 0)
    SOpen -> (14, 0)
    SSome -> (15, 0)

pub fun step/cmp(s1: step, s2: step): order
  match (s1, s2)
    (SOpen(c1), SOpen(c2)) -> cmp(c1, c2)
    _ -> match (s1.ordinal, s2.ordinal)
           ((k1, i1), (k2, i2)) -> match cmp(k1, k2)
                                     Eq -> cmp(i1, i2)
                                     o -> o

pub fun step/(==)(s1: step, s2: step): bool
  cmp(s1, s2) == Eq

pub fun path/cmp(Path(x1, ss1): path, Path(x2, ss2): path): order
  match cmp(x1, x2)
    Eq -> cmp(ss1, ss2, step/cmp)
    o -> o

pub fun path/(==)(p1: path, p2: path): bool
  cmp(p1, p2) == Eq

pub fun path/(!=)(p1: path, p2: path): bool
  !(p1 == p2)

pub fun path/show(Path(x, ss): path): string
  x.show ++ ss.map(fn(s) "." ++ s.show).join

pub fun step/show(s: step): string
  match s
    SField(_, f) -> f.show
    SInjV(_, c) -> c.show
    SPack -> "pack"
    SDeref -> "deref"
    SCast -> "cast"
    SRoll -> "roll"
    SInjA(_, c) -> c.show
    SRest -> "rest"
    SLo -> "lo"
    SHi -> "hi"
    SWhnf -> "whnf"
    SDelay -> "delay"
    SContents -> "contents"
    SCredit -> "credit"
    SOpen(c) -> c.show
    SSome -> "some"

// the constructor of an alternative of a sum, for reading the IR: steps and types compare by tag
pub value struct sum-con(con-name: name)

pub fun sum-con/(==)(_c1: sum-con, _c2: sum-con): bool
  True

pub fun sum-con/cmp(_c1: sum-con, _c2: sum-con): order
  Eq



// shown by its stem, which is unique within its datatype
pub fun sum-con/show(SumCon(c): sum-con): string
  c.unqualify-full.show

// an alternative without a constructor of its own, named by its tag
pub fun tag-con(i: int): sum-con
  SumCon(new-name("inj" ++ i.show))

// the name of a field of a product, for reading the IR: steps and types compare by position
pub value struct field(field-name: name)

pub fun field/(==)(_f1: field, _f2: field): bool
  True

pub fun field/cmp(_f1: field, _f2: field): order
  Eq



pub fun field/show(Field(f): field): string
  f.unqualify.show

// a field without a name of its own, named by its position (the fields of a constructor are
// named as in the source, `TypeInfo.conFieldNames`)
pub fun pos-field(i: int): field
  Field(new-name("field" ++ i.show))

pub fun root(x: name): path
  Path(x, [])

// the name under which the type of the hole is bound in the one-hole value of a context
pub val name-hole: path = root(new-hidden-name("hole"))

// Values `Γ ⊢ v :q t`. As in the paper, a borrowed value is structural: a variable,
// literal, `()`, `null` or function, or a type application, tuple, injection, pack, `some` or
// cast of borrowed values. A unique value is a variable, a context `ctx K`, `()`, `null`, a
// literal, or a tuple, injection, pack, `some` or cast of unique values. All other values are
// owned.
//
// Boxed values `Γ ⊢ a :q A`. Boxed variables are only operands (see `[var]`).
pub type aval
  //   f : ∀ā. (q̄ V̄) -> W ∈ Σ    q̄ = ·
  //  ──────────────────────────────── [fun]
  //   ∅ ⊢ f :q ∀ā. (q̄ V̄) -> W
  //
  // A top-level function used as a value is a static closure, at any mode. Only functions with
  // owned parameters can be closures.
  Fun(fun-name: name)

  //  ────────────── [unit]
  //   ∅ ⊢ () : 1
  UnitA

  //   Γ ⊢ v : Aᵢ
  //  ──────────────────────── [inj-a]
  //   Γ ⊢ injᵢ v : ⊕ⱼ Aⱼ
  InjA(index: int, sum: atype, value: aval)

  //   data T⟨ā⟩ := A ∈ Σ    Γ ⊢ v : A[B̄/ā]
  //  ─────────────────────────────────────── [roll]
  //   Γ ⊢ roll v : T⟨B̄⟩
  //
  // A no-op at run time.
  Roll(rolled: atype, value: aval)

  //       Γ ⊢ v : S                          Γ ⊢ v : L
  //  ─────────────────── [whnf]          ─────────────────── [delay]
  //   Γ ⊢ whnf v : L ~> S                 Γ ⊢ delay v : L ~> S
  //
  // No-ops at run time, as the lazy sum keeps the tags of L and S.
  InjLazy(side: side, lazy: atype, value: aval)

  //   Γ ⊢ v : V
  //  ──────────────────── [box]
  //   Γ ⊢ box v : Box V
  //
  // A fresh allocation (the paper's `alloc_n; box v`).
  Box(contents: vval)

  //  ─────────────────────── [const]
  //   ∅ ⊢ const c : type(c)
  //
  // A fresh allocation of a constant, as `[box]` (an owned pointer to it is printed as the
  // bare literal, `"abc"`). A code generator may share one static block among all uses.
  Constant(constant: constant)

  //   Γ ⊢ v : raw
  //  ────────────────────────────── [scalar]
  //   Γ ⊢ scalar v : Scalar raw
  //
  // Allocates only if the value is not immediate.
  Scalar(raw-value: vval)

  //   C : ∀ā. V̄ -> T⟨ā⟩ ∈ Σ    Γᵢ ⊢ vᵢ : Vᵢ[B̄/ā]
  //  ───────────────────────────────────────────── [open-con]
  //   Γ̄ ⊢ C[B̄](v̄) : T⟨B̄⟩
  //
  // A constructor of an open datatype, whose constructors are spread over modules. It takes
  // one value for each source field, each with its own layout.
  OpenCon(con-name: name, targs: list<atype>, args: list<vval>)

  //   ⌊Γ⌋, x̄ : V̄ | ∅ ⊢ e : W    q̄ = ·
  //  ───────────────────────────────────────── [lam]
  //   Γ ⊢ fn(x̄ :q̄ V̄) : W -> e : (q̄ V̄) -> W
  //
  // A closure consumes its captures Γ, which are owned in its body (`⌊Γ⌋`). Its parameters
  // are owned.
  Lam(params: list<(path,mode,vtype)>, res: vtype, body: vexpr)

  //   Γ ⊢ v : V    |V| = n
  //  ────────────────────────────── [box-at]
  //   Γ, r : ◇n ⊢ box@r v : Box V
  //
  // Allocates the box in the block of a credit, or freshly if the credit is empty (the paper's
  // `[box]`). A full credit needs no test.
  BoxAt(credit: path, contents: vval)


// Unboxed values `Γ ⊢ v :q V`.
pub type vval
  //  ───────────────── [var]
  //   x :q V ⊢ x :q V
  //
  // As in the paper, a variable is a value only at an unboxed type. A boxed variable (bound by
  // `[case-a]`, `[deref]` or `[unroll]`) is only an operand: of a destructuring, `[unscalar]`,
  // `[drop]`, `[dup]`, `[if-unique]` or `[app]`. It cannot be stored again as a boxed value.
  Var(path: path)

  //  ─────────────── [unit]
  //   ∅ ⊢ () :q 𝟙
  UnitV

  //  ───────────────────── [lit]
  //   ∅ ⊢ l :q type(l)
  //
  // An immediate, at any mode.
  Lit(lit: lit)

  //   Γ ⊢ v :q Vᵢ
  //  ──────────────────────── [inj]
  //   Γ ⊢ injᵢ v :q ⊕ⱼ Vⱼ
  Inj(index: int, sum: vtype, value: vval)

  //   Γᵢ ⊢ vᵢ :q Vᵢ   (for each i)
  //  ──────────────────────────────────────────────── [tuple]
  //   Γ₁, ..., Γₙ ⊢ (v₁, ..., vₙ) :q ⊗ᵢ fᵢ: Vᵢ
  //
  // The fields are named by their position (`posField`).
  Tuple(values: list<vval>)

  //   Γ ⊢ v : A
  //  ───────────────── [ptr]
  //   Γ ⊢ ptr v : A*
  //
  // A no-op at run time.
  Ptr(pointee: atype, value: aval)

  //   Γ ⊢ v :q V[B̄/ā]
  //  ──────────────────────────── [pack]
  //   Γ ⊢ pack[B̄] v :q ∃ā. V
  Pack(packed: vtype, targs: list<atype>, value: vval)

  //   Γ ⊢ v :q (∀ā. A)*
  //  ──────────────────────────── [tyapp]
  //   Γ ⊢ v[B̄] :q (A[B̄/ā])*
  //
  // The paper's `[inst]`, on pointers so that it keeps the memory layout.
  TyApp(value: vval, targs: list<atype>)

  //   Γ ⊢ v :q A*
  //  ──────────────────── [up]
  //   Γ ⊢ up v :q any*
  //
  // A cast to Koka's top type `any`, for front ends whose typing the IR cannot express (such
  // as erased dependent types). A no-op at run time that keeps the mode. The cast back is
  // `[let-cast]`.
  Up(value: vval)

  //  ────────────────────── [no-reuse]
  //   ∅ ⊢ no-reuse n : ◇n
  //
  //   |V| = n
  //  ─────────────────────────────────────────────── [no-reuse-desc]
  //   ∅ ⊢ no-reuse n [k; p : V] : ◇n[k; p : V]
  //
  // An empty credit. It satisfies every description, so it can take the description of the
  // credit in the other branches.
  NoReuse(size: int, desc: maybe<contents>)

  // Constructor contexts (see "Constructor contexts" at the top) are built from a one-hole
  // value K, whose hole lies in a field of a block that K allocates:
  //
  //   K ::= □ | ptr C          C ::= roll C | injᵢ C | whnf C | delay C | box F | box@r F
  //   F ::= K | (F, v) | (v, F)
  //
  // The hole occurs exactly once, in K (not in the values v beside the path, nor in a closure).
  //
  //  ───────────────── [hole]
  //   □ : B* ⊢ □ : B*
  Hole

  //   Γ, □ : B* ⊢ K : A*    K ≠ □
  //  ────────────────────────────── [ctx]
  //   Γ ⊢ ctx K :! ctx⁺⟨A,B⟩
  //
  //  ────────────────────────── [ctx-empty]
  //   ∅ ⊢ ctx □ :! ctx⟨A,A⟩
  //
  // A fresh context is unique. The annotation is B. Code generation records the context path
  // in the headers of the blocks on the way to `□`.
  Context(hole-type: atype, value: vval)

  //   Γ ⊢ v :q V
  //  ──────────────────── [some]
  //   Γ ⊢ some v :q V?
  //
  // A value that is not null. A no-op at run time.
  Some(value: vval)

  //   V contains no credits or cells
  //  ─────────────────────────── [null]
  //   ∅ ⊢ null[V] :q V?
  //
  // The dummy value of a yield. It has every mode, as `:! V?` promises nothing about the null.
  // Code generation fills its niche (`CGen.yieldedValue`).
  Null(vtype: vtype)

// A recursive join point `j⟨ā⟩(x̄ :q̄ V̄) = e` of a group (`[join-rec]`).
pub struct join-def(name: name, tvars: list<tvar>, params: list<(path,mode,vtype)>, body: vexpr)

// Expressions `Γ | J ⊢ e : W`. As in the paper, expressions always have an unboxed type.
pub type vexpr
  //   Γ ⊢ v :q V
  //  ────────────────── [ret]
  //   Γ ⊢ ret v :q V
  Ret(value: vval)

  //   Γ₁, ^Γ₂ | ∅ ⊢ e₁ : V    Γ₂, x : V | J ⊢ e₂ : W
  //  ─────────────────────────────────────────────────── [let]
  //   Γ₁, Γ₂ | J ⊢ let x : V = e₁ in e₂ : W
  //
  //   Γ₁, ^Γ₂ | ∅ ⊢ e₁ :! V    Γ₂, x :! V | J ⊢ e₂ : W
  //  ─────────────────────────────────────────────────── [let-unique]
  //   Γ₁, Γ₂ | J ⊢ let x : V = e₁ in e₂ : W
  //
  // The binder is unique if every tail position of e₁ has a unique result: a unique value, a
  // call of a function with a unique result, `[ctx-append]` or `[ctx-copy]`.
  Let(x: path, vtype: vtype, bound: vexpr, body: vexpr)

  //   x : ∀ā. V ∈ Σ    Γ, y :* V[B̄/ā] | J ⊢ e : W
  //  ──────────────────────────────────────────────── [let-glob]
  //   Γ | J ⊢ let glob y = x[B̄] in e : W
  //
  // Reads a top-level value into a persistent variable (see "Structural rules"): the top
  // blocks of every top-level value are never counted (C generation makes them static or
  // persistent), so a use of y needs no reference counting. The binder is a root.
  LetGlob(x: path, glob: name, targs: list<atype>, body: vexpr)

  //  ───────────────────────────── [unreachable]
  //   Γ | J ⊢ unreachable s? : W
  //
  // An impossible alternative, such as the thunks of a forced value. Γ may hold anything,
  // including credits and cells. Code generation aborts, with the message s if there is one.
  Unreachable(message: maybe<string>, vtype: vtype)

  //   Γ | ∅ ⊢ e : U    |U| = |V|
  //  ────────────────────────────────── [cast-ev]
  //   Γ | J ⊢ cast-ev[U, V] e : V
  //
  // Adds or removes `?`s and tokens in the type of e (`|·|` erases them, `Types.eraseEv`),
  // but no token at the top of it (`[total]` makes and drops tokens). A no-op at run time, and
  // unchecked, as the IR has no effects: elaboration emits it where Koka knows that the result
  // is not a dummy. Only removing a `?` is trusted with memory safety (and skips a flag test
  // where it removes the `?` of a result); removing a token under a function arrow (a
  // token-threaded function used at a total instance) only forgets the order of effects. It
  // is an expression, like `[gen]`, so that a
  // result is cast where it is returned; a value is cast as `cast-ev[U, V] ret v`. The
  // annotation U is the type of e, which does not follow from e (as the type of a `let`
  // binder). The result is owned. Examples are an effect variable instantiated at a total
  // effect, and the result of a call that Koka does not test (a total call, a call in
  // `std/core/hnd`, which tests the flag itself, or a call under `unsafe-total`). It also lets a
  // function that never yields be used as one that may. In `std/core/hnd`, a dummy may pass at
  // a type variable, where it is only passed on, duplicated or dropped. `[some]`, not
  // `cast-ev`, injects a value into `?` at the top of a type.
  CastEv(from: vtype, to: vtype, body: vexpr)

  //   Γ contains no KCtx    Γ, k : KCtx | ∅ ⊢ e : W ⊗ KCtx
  //  ───────────────────────────────────────────────────── [total]
  //   Γ | J ⊢ total k. e : W
  //
  // A region of code without a token whose body needs one: it makes the token k, and drops
  // the token of the result of e. Koka's typing contains the effects inside the region (a
  // handled effect, a local variable, a total instance of an effect-polymorphic function, or
  // `unsafe-total`), which are ordered by k, but the region is not ordered against the code
  // around it. As no token is in scope, a region cannot occur in token-threaded code, where
  // it would forget the order of effects. The binder k is a root. Code generation emits e.
  Total(token: path, body: vexpr)

  //   f : ∀ā. (q̄ V̄) -> q W ∈ Σ    Γᵢ ⊢ vᵢ :qᵢ Vᵢ[B̄/ā]
  //  ───────────────────────────────────────────────── [call]
  //   Γ₁, ..., Γₙ ⊢ f[B̄](v₁, ..., vₙ) :q W[B̄/ā]
  //
  // The modes come from the signature of f.
  Call(fun-name: name, targs: list<atype>, args: list<vval>)

  //   Γ₀ ⊢ v : (V̄) -> W    Γᵢ ⊢ vᵢ : Vᵢ
  //  ──────────────────────────────────────── [app]
  //   Γ₀, Γ₁, ..., Γₙ ⊢ v(v₁, ..., vₙ) : W
  //
  // Applying a closure consumes it. The parameters of closures are always owned.
  App(closure: path, args: list<vval>)

  // Destructuring. As in the paper, destructuring borrows its scrutinee and has no mode; only
  // `[unbox-ru]` and `[lock]` take ownership. For a variable scrutinee z, the
  // binders are children of z (see "Structural rules"): they are owned where z is owned, and
  // those that stand for z itself are unique where z is unique. For any other scrutinee, the
  // binders are roots that borrow the variables of the scrutinee in the whole alternative.
  //
  //   Γ₁ ⊢ v :^ ⊗ⱼ fⱼ: Vⱼ    Γ₂, x :^ Vᵢ ⊢ e : W
  //  ──────────────────────────────────────────── [proj]
  //   Γ₁, Γ₂ ⊢ let x = v.fᵢ in e : W
  //
  // Binds field i of a product; the other fields stay available. Products are logical: their
  // fields are in source order and may be products themselves, and code generation lays out
  // their leaves in memory order (`Layout.layout`).
  Proj(scrut: vval, index: int, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ ⊕ᵢ Vᵢ    Γ₂, xᵢ :^ Vᵢ ⊢ eᵢ : W   (for each i)
  //  ────────────────────────────────────────────────────────── [case]
  //   Γ₁, Γ₂ ⊢ case v of { injᵢ xᵢ -> eᵢ } : W
  //
  // Every alternative occurs once; code generation tests them in the given order. For a
  // variable scrutinee z, branch i substitutes injᵢ xᵢ for z in credit descriptions.
  CaseV(scrut: vval, alts: list<(int,path,vexpr)>)

  //   Γ₁ ⊢ v :^ ⊕ⱼ∈J Aⱼ    Γ₂, xᵢ :^ Aᵢ ⊢ eᵢ : W (i ∈ I)    Γ₂, d :^ ⊕ⱼ∈J\I Aⱼ ⊢ e : W
  //  ──────────────────────────────────────────────────────────────────────────── [case-a]
  //   Γ₁, Γ₂ ⊢ case v of { injᵢ xᵢ -> eᵢ; _ d -> e } : W
  //
  // The indices are distinct and belong to the sum. The default is nonempty and keeps the tags
  // of the remaining alternatives; without one, every alternative occurs. The binders are the
  // block of v, with the tags of their alternatives (tag(xᵢ) = i).
  CaseA(z: path, alts: list<(int,path,vexpr)>, default: maybe<(path,vexpr)>)

  //   Γ₁ ⊢ v :^ ⊕ᵢ∈J Aᵢ    Γ₂, x :^ ⊕ᵢ∈J,i<k Aᵢ ⊢ e₁ : W    Γ₂, y :^ ⊕ᵢ∈J,i≥k Aᵢ ⊢ e₂ : W
  //  ─────────────────────────────────────────────────────────────────────────── [split-a]
  //   Γ₁, Γ₂ ⊢ split v at k of { x -> e₁; y -> e₂ } : W
  //
  // Both sides are nonempty sums and keep their tags.
  SplitA(z: path, at: int, lo: (path,vexpr), hi: (path,vexpr))

  //   Γ₁ ⊢ v :^ L ~> S    Γ₂, s :^ S ⊢ e₁ : W    Γ₂, l :^ L ⊢ e₂ : W
  //  ──────────────────────────────────────────────────────────────── [if-whnf]
  //   Γ₁, Γ₂ ⊢ if-whnf v of { whnf s -> e₁; delay l -> e₂ } : W
  //
  // Tests whether a lazy value is evaluated, by its tag. As for `[split-a]`, both sides keep
  // their tags.
  IfWhnf(z: path, whnf: (path,vexpr), delay: (path,vexpr))

  //   Γ₁ ⊢ v :^ A*    Γ₂, x :^ A ⊢ e : W
  //  ───────────────────────────────────── [deref]
  //   Γ₁, Γ₂ ⊢ let ptr x = v in e : W
  Deref(scrut: vval, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ A*    Γ₂, x :^ B* ⊢ e : W
  //  ───────────────────────────────────── [let-cast]
  //   Γ₁, Γ₂ ⊢ let cast[B] x = v in e : W
  //
  // A pointer cast, for front ends whose typing the IR cannot express (such as Lean's two types
  // of an object with computed fields). It is unchecked: nothing relates A to B, so a
  // destructuring of x must not move above the test that justifies the cast. For a variable
  // scrutinee z, the binder is z.cast, an alias of z (its pointer at another type), which is
  // owned and unique where z is. Unlike the binders of other destructurings, it has a pointer
  // type, so it is a value. A cast of z while z.cast is in scope casts z.cast (`Paths`).
  LetCast(scrut: vval, atype: atype, x: path, body: vexpr)

  //   data T⟨ā⟩ := A ∈ Σ    Γ₁ ⊢ v :^ T⟨B̄⟩    Γ₂, x :^ A[B̄/ā] ⊢ e : W
  //  ──────────────────────────────────────────────────────────────── [unroll]
  //   Γ₁, Γ₂ ⊢ let roll x = v in e : W
  Unroll(z: path, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ Box V    Γ₂, x :^ V ⊢ e : W
  //  ──────────────────────────────────────── [bunbox]
  //   Γ₁, Γ₂ ⊢ let box x = v in e : W
  //
  // Reads the contents of a box; code generation copies them out of the block. The paper's
  // owned `[unbox]` is `[unbox-ru]`.
  Unbox(z: path, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ Scalar raw    Γ₂, x : raw ⊢ e : W
  //  ───────────────────────────────────────────── [unscalar]
  //   Γ₁, Γ₂ ⊢ let scalar x = v in e : W
  //
  // Copies the contents, which are trivial, so x is a root. Like `[bunbox]`, it only reads the
  // scalar, which is dropped separately (a scalar is never reused, so an owned read would only
  // combine the read with the drop).
  Unscalar(z: path, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ ∃ā. V    Γ₂, x :^ V[b̄/ā] ⊢ e : W    b̄ ∉ ftv(Γ₂, W)
  //  ────────────────────────────────────────────────────────────────── [unpack]
  //   Γ₁, Γ₂ ⊢ let pack[b̄] x = v in e : W
  //
  // For a variable scrutinee z, credit descriptions substitute pack[b̄] x for z.
  Unpack(scrut: vval, tvars: list<tvar>, x: path, body: vexpr)

  //   Γ₁ ⊢ v :^ V?    Γ₂, x :^ V ⊢ e₂ : W    Γ₂ ⊢ e₃ : W
  //  ───────────────────────────────────────────────── [is-null]
  //   Γ₁, Γ₂ ⊢ is-null v of { null -> e₃; x -> e₂ } : W
  //
  // The value branch runs only with a valid V: if v is not null, it runs; if v is null and V
  // is full, either branch may run (code generation takes the value branch without a test).
  // For a variable scrutinee z, the binder is z.some, which stands for z itself, and z is
  // trivial in the null branch: the null holds no references (its `box-any` pointers are
  // never dropped).
  IsNull(scrut: vval, null-branch: vexpr, some-branch: (path,vexpr))

  //   Γ₁ ⊢ k : KCtx    Γ₂, k₃ : KCtx | J ⊢ e₃ : W    Γ₂, k₂ : KCtx | J ⊢ e₂ : W
  //  ────────────────────────────────────────────────────────────────────────── [if-yielding]
  //   Γ₁, Γ₂ | J ⊢ if-yielding k of { yield k₃ -> e₃; k₂ -> e₂ } : W
  //
  // Koka's monadic bind (`if yielding() then e₃ else e₂`): tests the yield flag, which is part
  // of the state that the token stands for, so the test consumes the token and gives a new
  // one in each branch. A pass can neither drop the test nor move it past an effectful call.
  // The binders are roots, and no cell is live in e₂ or e₃. Elaboration tests the result
  // `r : W? ⊗ KCtx` of a call as
  //
  //   let r = e₁ in let r₀ = r.0 in let k = r.1 in
  //   if-yielding k of { yield k₃ -> e₃; k₂ -> is-null r₀ of { null -> unreachable; y -> e₂ } }
  //
  // The flag is clear in e₂, so r₀ is not null unless Koka's invariant "the flag is set iff
  // the result is null" is broken. The yielding branch passes on the dummy as `ret (null, k₃)`.
  IfYielding(token: vval, yield-branch: (path,vexpr), cont-branch: (path,vexpr))

  //   Γ₁ ⊢ v :^ raw    type(lᵢ) = raw    Γ₂ ⊢ eᵢ : W    Γ₂ ⊢ e : W
  //  ──────────────────────────────────────────────────────────────── [case-lit]
  //   Γ₁, Γ₂ ⊢ case v of { lᵢ -> eᵢ; _ -> e } : W
  //
  // Only on raw types: a front end compares `int*` and `string*` values by calls.
  CaseLit(scrut: vval, alts: list<(lit,vexpr)>, default: vexpr)

  //   Γ₁ ⊢ v :^ T⟨B̄⟩    Cᵢ : ∀ā. V̄ᵢ -> T⟨ā⟩ ∈ Σ    Γ₂, x̄ᵢ :^ V̄ᵢ[B̄/ā] ⊢ eᵢ : W    Γ₂ ⊢ e : W
  //  ──────────────────────────────────────────────────────────────────────────────── [case-open]
  //   Γ₁, Γ₂ ⊢ case v of { Cᵢ(x̄ᵢ) -> eᵢ; _ -> e } : W
  //
  // Matches on the tag of an open datatype; the default is required. For a variable v, the
  // binders are the fields of the product `v.C` (just `v.C` if there is one field).
  CaseOpen(z: path, alts: list<(name,list<path>,vexpr)>, default: vexpr)

  //   Γ | ∅ ⊢ e : A*    ā ∉ ftv(Γ)
  //  ──────────────────────────────── [gen]
  //   Γ | J ⊢ gen ā. e : (∀ā. A)*
  //
  // The introduction form of `[tyapp]`. It is an expression, as Koka has no value restriction;
  // this is sound because the result is a pointer. Its body sees no token of Γ: it may be a
  // `[total]` region, which elaboration trusts as it trusts the cast of its result (a
  // computation that may yield under a type abstraction, `Elab.FromCore.elabGen`). The paper's `[gen]` on a value `v : A` is
  // `gen ā. ret (ptr v)`.
  Gen(tvars: list<tvar>, body: vexpr)

  //       Γ ⊢ e : W                             Γ ⊢ e : W
  //  ─────────────────────────── [drop]   ───────────────────────────────── [drop-ctx]
  //   Γ, x : A ⊢ drop x; e : W            Γ, x : ctx⟨A,B⟩ ⊢ drop x; e : W
  //
  // Other unboxed values are dropped by destructuring them (`Passes.Common.dropValue`).
  // Dropping a context drops its `res`. The paper's `[dropru]` is derived (`Reuse.dropReuse`):
  //
  //   let r = drop-reuse x in e  ≜  let box x.contents = x in
  //                                 let r = (if-unique x then (let @ r' = x in discard x.contents; ret r')
  //                                          else (drop x; ret no-reuse n)) in e
  Drop(x: path, body: vexpr)

  //       Γ ⊢ e : W
  //  ─────────────────────────── [free]
  //   Γ, r : ◇n ⊢ free r; e : W
  //
  // Frees the block of a credit, if it has one. A full credit needs no test.
  Free(x: path, body: vexpr)

  //   Γ, xⁿ : t ⊢ e : W    n ≥ 1    t is not a credit or a cell
  //  ──────────────────────────────── [dup]
  //   Γ, x :^ t ⊢ dup[n] x; e : W
  //
  // x gains n owned references under the same name, so it is still a child of its parent.
  // With `[contract]`, x also stays available borrowed. A boxed operand is duplicated through
  // its pointer.
  Dup(count: int, x: path, body: vexpr)

  //   Γ, x :! Box V ⊢ e₁ : W    Γ, x : Box V ⊢ e₂ : W    |V| defined
  //  ────────────────────────────────────────────────────────────────── [if-unique]
  //   Γ, x : Box V ⊢ if-unique x then e₁ else e₂ : W
  //
  //   Γ, c : ◆n | J ⊢ e₁ : W    Γ, c : cell_n⟨τ⟩ | J ⊢ e₂ : W
  //  ───────────────────────────────────────────────────────────── [if-unique-cell]
  //   Γ, c : cell_n⟨τ⟩ | J ⊢ if-unique c then e₁ else e₂ : W
  //
  // Tests whether a box or a cell is unique (`DropSpec`). Nobody else sees a unique cell, so
  // it is just an empty block: a full credit.
  IsUnique(x: path, unique: vexpr, shared: vexpr)

  //   Γ, r : ◆n[k; p : V] ⊢ e₁ : W    Γ ⊢ e₂ : W
  //  ─────────────────────────────────────────────── [if-full]
  //   Γ, r : ◇n[k; p : V] ⊢ if-full r then e₁ else e₂ : W
  //
  // Tests whether a credit holds a block (`ExpandReuse`).
  IfFull(x: path, full: vexpr, empty: vexpr)

  //   Γ, z.contents :^ V, z.credit : ◆n[tag(z); z.contents : V] ⊢ e : W    |V| = n
  //  ──────────────────────────────────────────────────────────────── [unbox-ru]
  //   Γ, z :! Box V, z.contents :^ V ⊢ let @ z.credit = z in e : W
  //
  // The paper's `[destruct]`, and the inverse of `[box-at]`: a unique box whose contents were
  // read splits into its contents and its block, which becomes the credit `z.credit`. No
  // reference counts change. The body consumes both children instead of z. The description of
  // the credit names the contents, which the block still holds until it is written.
  UnboxRu(x: path, body: vexpr)

  //   Γ, z :^ Box V, r : ◆n[tag(z); z.contents : V] ⊢ e : W    |V| = n
  //  ─────────────────────────────────────────────────────────────────── [copy-ru]
  //   Γ, z :^ Box V ⊢ let @copy r = z in e : W
  //
  // Like `[unbox-ru]`, but for a box that may be shared: the credit r is a fresh block that
  // holds a bitwise copy of z, with the same tag. No reference counts change, as the block of z
  // still holds the copied fields. As the credit has the same description as in `[unbox-ru]`,
  // the branches of an `[if-unique]` can agree on it (`FillCredits`).
  CopyRu(x: path, r: path, body: vexpr)

  //   Γ, z :^ Box V, r : ◆n[tag(z); _ : V] ⊢ e : W    |V| = n
  //  ─────────────────────────────────────────────────────── [alloc-ru]
  //   Γ, z :^ Box V ⊢ let @alloc r = z in e : W
  //
  // Like `[copy-ru]`, but the fresh block only has the header of z: its contents are unknown,
  // so a box written into it writes all fields. A credit can forget its contents, so this one
  // can stand for a described credit of the other branch of an `[if-unique]` (`FillCredits`).
  // The block of z is not read.
  AllocRu(x: path, r: path, body: vexpr)

  //   Γ, z.contents :^ V, z.credit : cell_|V|⟨τ⟩ | J ⊢ e : W
  //  ──────────────────────────────────────────────────────── [lock]
  //   Γ, z : Box V, z.contents :^ V | J ⊢ let lock z.credit = z in e : W
  //                 (z = y.roll.delay.p.injⱼ with y : τ, p ∈ {lo,hi}*)
  //
  // Like `[unbox-ru]`, but for an owned thunk that may be shared (the `delay` step shows that
  // z is a thunk). Its contents are taken out, and its block becomes the cell `z.credit`,
  // which `[memoize]` must fill (or `[if-unique-cell]` frees). Consuming both children
  // consumes z, and so the pointer it was matched from.
  Lock(x: path, body: vexpr)

  //   Γ_c, x̄ :q̄ V̄ | J ⊢ e₁ : W    Γ, Γ_c | J, j : Γ_c; ∀ā. (q̄ V̄) -> W ⊢ e₂ : W    ā ∉ ftv(Γ_c, W)
  //  ────────────────────────────────────────────────────────────────────────────────── [join]
  //   Γ, Γ_c | J ⊢ join j⟨ā⟩(x̄ :q̄ V̄) = e₁ in e₂ : W
  //
  // A join point captures the variables Γ_c that are free in its body (but not the children
  // of other free variables), with their modes: as it runs at most once, in the scope of its
  // definition, it may also capture unique and borrowed variables. It is not recursive, but
  // its body may jump to outer joins.
  // As J is ∅ outside tail positions, every jump is a tail call. The parameters are owned,
  // except for contexts that are plugged in place (unique). Captures come from
  // elaboration, `Anf`, `DropSpec`, `JoinArgs` and `ExpandReuse`; Perceus passes them owned
  // at the jumps (or borrowed, where they hold no references). A captured variable is not
  // bound again in e₂. The descriptions in V̄ do not mention x̄. The type parameters ā
  // abstract over existentials that are unpacked before the jumps (`Elab.Match`).
  //
  Join(name: name, tvars: list<tvar>, params: list<(path,mode,vtype)>, jbody: vexpr, body: vexpr)

  //   ^Γ_c, x̄ᵢ :q̄ᵢ V̄ᵢ | J_rec ⊢ eᵢ : W   (for each i)
  //   Γ, Γ_c | J, J_rec ⊢ e : W    āᵢ ∉ ftv(Γ_c, W)
  //  ────────────────────────────────────────────────────────────────────────────────── [join-rec]
  //   Γ, Γ_c | J ⊢ join rec : W { j₁⟨ā₁⟩(x̄₁ :q̄₁ V̄₁) = e₁; ...; jₙ⟨āₙ⟩(x̄ₙ :q̄ₙ V̄ₙ) = eₙ } in e : W
  //                 (J_rec = j₁ : ^Γ_c; ∀ā₁. (q̄₁ V̄₁) -> W, ..., jₙ : ^Γ_c; ∀āₙ. (q̄ₙ V̄ₙ) -> W)
  //
  // A loop of mutually recursive join points: the group is in scope in its bodies, which may
  // run many times. They therefore only borrow their captures Γ_c (those of all bodies), which
  // are consumed after the loop if they are owned, and a captured variable is not bound again
  // in e. The bodies cannot jump to outer joins, and have the result mode of the context. The
  // parameters may have any mode: a borrowed one is lent anew by every jump. W is annotated for
  // the jumps in the bodies. Recursive joins come from tail calls within a group of functions
  // (`TailRec`, after Perceus), and are closed until `JoinArgs` turns invariant borrowed
  // parameters into captures. (Not in the paper.)
  JoinRec(vtype: vtype, defs: list<join-def>, body: vexpr)

  // Operations on contexts and cells. They write to memory that they did not allocate, or
  // change reference counts, so they are expressions and cannot be duplicated or reordered
  // like values. Their operands are values.
  //
  //   Γ₁ ⊢ c₁ :! ctx^f₁⟨A,B⟩    Γ₂ ⊢ c₂ :! ctx^f₂⟨B,C⟩
  //  ──────────────────────────────────────────────────── [ctx-append]
  //   Γ₁, Γ₂ | J ⊢ c₁ ++ c₂ :! ctx^(f₁ ∨ f₂)⟨A,C⟩
  //
  // Plugs the `res` of c₂ into the hole of c₁ in place, and keeps the hole of c₂. An empty c₂
  // gives c₁. If c₂ is nonempty, this is TRMC's step and needs no test.
  Append(cctx: vval, other: vval)

  //   Γ₁ ⊢ c :! ctx⟨A,B⟩    Γ₂ ⊢ v : B*
  //  ─────────────────────────────────── [plug]
  //   Γ₁, Γ₂ | J ⊢ c[v] : A*
  //
  // Fills the hole in place, without a test. The empty context gives v itself, which may be
  // shared, so the result is owned.
  Plug(cctx: vval, value: vval)

  //   Γ ⊢ c : ctx^f⟨A,B⟩
  //  ───────────────────────────────── [ctx-copy]
  //   Γ | J ⊢ ctx-copy c :! ctx^f⟨A,B⟩
  //
  // Copies the path if `res` is shared. Elaboration uses it before plugging or appending a
  // context that may be shared, and where a closure passes a captured context to a unique
  // parameter.
  CtxCopy(cctx: vval)

  //   data T⟨ā⟩ := L ~> S ∈ Σ    Sₖ[B̄/ā] = Box V    Γ ⊢ v : V    |V| ≤ n
  //  ──────────────────────────────────────────────────────────────────── [memoize]
  //   Γ, c : cell_n⟨T⟨B̄⟩⟩ | J ⊢ memoize c (whnf (injₖ v)) : T⟨B̄⟩*
  //
  //   data T⟨ā⟩ := L ~> S ∈ Σ    Lₖ[B̄/ā] = Box V    Γ ⊢ v : V    |V| ≤ n
  //  ──────────────────────────────────────────────────────────────────── [memoize-delay]
  //   Γ, c : cell_n⟨T⟨B̄⟩⟩ | J ⊢ memoize c (delay (injₖ v)) : T⟨B̄⟩*
  //
  // Writes alternative k into the block of the cell, keeping its reference count, and returns
  // the block. A strict k is the paper's `memoize`; a thunk k replaces the thunk by another
  // (Koka's step mode), and the indirection is the paper's `indirect`.
  //
  //   data T⟨ā⟩ := L ~> S ∈ Σ    (L ~> S)ₖ[B̄/ā] = Box V    Γ ⊢ v : V
  //  ──────────────────────────────────────────────────────────── [memoize-ptr]
  //   Γ, x : T⟨B̄⟩* | J ⊢ memoize x (d (injₖ v)) : T⟨B̄⟩*
  //
  // Only in input programs, before `Passes.Lazy`: Koka's `memoize(x, v)` is the indirection
  // to v written over the lazy value x under evaluation. `Passes.Lazy` makes x a cell, and
  // `CheckLinear` (after it) rejects this rule.
  Memoize(cell: vval, side: side, tag: int, value: vval)

  //   j : Γ_c; ∀ā. (q̄ V̄) -> W ∈ J    Γᵢ ⊢ vᵢ :qᵢ Vᵢ[B̄/ā]
  //  ──────────────────────────────────────────────────────── [jump]
  //   Γ_c, Γ₁, ..., Γₙ | J ⊢ jump j[B̄](v₁, ..., vₙ) : W
  //
  // A jump passes the captures of the join point as well as its arguments.
  Jump(name: name, targs: list<atype>, args: list<vval>)

// Definitions `⊢ def`, with `f : ∀ā. (q̄ V̄) -> q W ∈ Σ` and `x : ∀ā. V ∈ Σ`
pub type def
  //   x̄ :q̄ V̄ | ∅ ⊢ e :q W
  //  ──────────────────────────────── [deffun]
  //   ⊢ fun f⟨ā⟩(x̄ :q̄ V̄) :q W = e
  //
  // The result is owned or unique. Elaboration, imported functions and closures only have
  // owned results. Whether a function is inlined (`defInline`) does not change its typing:
  // C generation defines an `inline` function (`InlineAlways`) in the header, where other
  // modules can inline it, and no other (`noinline` or unannotated `InlineAuto`). Nor do the
  // passes that a definition opts out of (`passes`).
  DefFun(name: name, params: list<tvar>, args: list<(path,mode,vtype)>, res-mode: mode, res: vtype, body: vexpr, inl: def-inline, passes: def-passes)

  //   ∅ | ∅ ⊢ e : V
  //  ───────────────────────── [defval]
  //   ⊢ val x⟨ā⟩ : V = e
  //
  // A top-level value. It may be polymorphic. It is initialised when the module is loaded, or
  // on demand (`defInit`): at its first use, once, if its body is pure (`Passes.Closed`).
  DefVal(name: name, params: list<tvar>, init: val-init, vtype: vtype, body: vexpr)

// when a top-level value is initialised
pub type val-init
  AtLoad
  OnDemand

// Koka's inlining annotation of a definition (as `Common.Syntax.DefInline`)
pub type def-inline
  InlineNever
  InlineAlways
  InlineAuto

pub fun def-inline/show(di: def-inline): string
  match di
    InlineNever -> "noinline"
    InlineAlways -> "inline"
    InlineAuto -> "autoinline"

// The optional passes that run on a function, which a client can turn off for some of its
// functions (Lean's options `compiler.reuse` and `compiler.extract_closed`, set per declaration):
// constructor reuse (`Passes.Reuse`), and the extraction of closed values (`Passes.Closed`).
// `Passes.LiftLams` gives the functions it lifts those of their parent.
pub value struct def-passes
  pass-reuse: bool
  pass-extract: bool

pub val all-passes = DefPasses(True, True)

pub fun def-passes/(==)(a: def-passes, b: def-passes): bool
  a.pass-reuse == b.pass-reuse && a.pass-extract == b.pass-extract

// the optional passes that run on a definition: all of them on a value
pub fun passes-of(d: def): def-passes
  match d
    DefFun(passes = pa) -> pa
    DefVal -> all-passes

// Koka's `fip` annotation of a function (as `Common.Syntax.Fip`), which `Passes.CheckFip` checks
pub type fip
  Fip(alloc: fip-alloc)
  Fbip(alloc: fip-alloc, is-tail: bool)
  NoFip(is-tail: bool)

// how much a `fip` function may allocate
pub type fip-alloc
  AllocAtMost(n: int)
  AllocFinitely
  AllocUnlimited

pub fun fip-alloc/cmp(a1: fip-alloc, a2: fip-alloc): order
  match (a1, a2)
    (AllocAtMost(n), AllocAtMost(m)) -> cmp(n, m)
    _ -> cmp(a1.rank, a2.rank)

// `AllocAtMost` < `AllocFinitely` < `AllocUnlimited`
fun fip-alloc/rank(a: fip-alloc): int
  match a
    AllocAtMost -> 0
    AllocFinitely -> 1
    AllocUnlimited -> 2

pub fun fip-alloc/(>=)(a1: fip-alloc, a2: fip-alloc): bool
  cmp(a1, a2) != Lt

pub fun fip-alloc/(+)(a1: fip-alloc, a2: fip-alloc): fip-alloc
  match (a1, a2)
    (AllocAtMost(n), AllocAtMost(m)) -> AllocAtMost(n + m)
    _ -> AllocFinitely

pub val fip-alloc/zero: fip-alloc = AllocAtMost(0)

pub fun fip/show(fip: fip): string
  fun show-n(a: fip-alloc)
    match a
      AllocAtMost(0) -> ""
      AllocAtMost(n) -> "(" ++ n.show ++ ")"
      AllocFinitely -> "(n)"
      AllocUnlimited -> "(inf)"   // which Koka never gives
  fun show-tail(t: bool) if t then "tail" else ""
  match fip
    Fip(n) -> "fip" ++ show-n(n)
    Fbip(n, t) -> [show-tail(t), "fbip" ++ show-n(n)].filter(fn(s) !s.is-empty).join(" ")
    NoFip(t) -> show-tail(t)

pub fun fip/(==)(f1: fip, f2: fip): bool
  match (f1, f2)
    (Fip(a1), Fip(a2)) -> cmp(a1, a2) == Eq
    (Fbip(a1, t1), Fbip(a2, t2)) -> cmp(a1, a2) == Eq && t1 == t2
    (NoFip(t1), NoFip(t2)) -> t1 == t2
    _ -> False

pub fun fip/alloc(fip: fip): fip-alloc
  match fip
    Fip(n) -> n
    Fbip(n) -> n
    NoFip -> AllocUnlimited

// no annotation
pub fun is-fip-top(fip: fip): bool
  match fip
    NoFip(False) -> True
    _ -> False

// `fipSubsumes f1 f2`: a function annotated with f2 may stand for one annotated with f1
// (as `Common.Syntax.fipSubsumes`)
pub fun fip-subsumes(f1: fip, f2: fip): bool
  match (f1, f2)
    (NoFip, Fip) -> True
    (NoFip(t1), _) -> !t1 || f2.fip-tail
    (Fbip(a1, t1), Fbip(a2, t2)) -> a1 >= a2 && (!t1 || t2)
    (Fbip(a1), Fip(a2)) -> a1 >= a2
    (Fip(a1), Fip(a2)) -> a1 >= a2
    _ -> False

// `fipTail` is partial in upstream; `Fip` is never tail.
pub fun fip-tail(f: fip): bool
  match f
    Fbip(_, t) -> t
    NoFip(t) -> t
    Fip -> False

// signatures Σ
pub type sig
  SigFun(tvars: list<tvar>, params: list<(mode,vtype)>, res-mode: mode, res: vtype, fip: fip)  // f : ∀ā. (q̄ V̄) -> q W, with its annotation
  SigVal(tvars: list<tvar>, vtype: vtype)                                                      // x : ∀ā. V
  SigCon(tvars: list<tvar>, fields: list<vtype>, type-name: name)                              // C : ∀ā. V̄ -> T⟨ā⟩, a constructor of an open type T

// the annotation of the global `f` (none if it is no function)
pub fun fip-of(sigs: sigs, f: name): fip
  match sigs.lookup(f)
    Just(SigFun(fip=fip)) -> fip
    _ -> NoFip(False)

pub alias sigs = name-map<sig>

// An external function or value, called through its C format. Its typed signature is in
// `progSigs`; this is metadata for C generation, as the bodies of `TypeDef`s: Koka's C types of
// its parameters (with their names, which a format may use) and of its result.
pub struct extern-def(format: string, params: list<(name,ktype)>, result: ktype)

// Koka's C type of an external's parameter or result
pub type ktype
  KCon(name: name)  // the datatype or primitive type of that name
  KBox              // a type variable: boxed
  KFun              // a function

pub alias externs = name-map<extern-def>

// The C code of a module's `extern include` and `extern import` declarations: before and at the
// end of its header, and before its source.
pub struct foreign(header: list<string>, header-end: list<string>, source: list<string>)

pub struct program(name: name, types: type-defs, sigs: sigs, externs: externs, foreign: foreign, defs: list<def>)

// Structural equality, as derived for the IR: `sum-con` and `field` are equal whatever their names, so
// types and steps compare by tag and position.
fun list-eq(xs: list<a>, ys: list<a>, eq: (a, a) -> e bool): e bool
  match xs
    Cons(x, xx) -> match ys
      Cons(y, yy) -> eq(x, y) && list-eq(xx, yy, eq)
      Nil -> False
    Nil -> ys.is-nil

fun maybe-eq(x: maybe<a>, y: maybe<a>, eq: (a, a) -> e bool): e bool
  match (x, y)
    (Just(a), Just(b)) -> eq(a, b)
    (Nothing, Nothing) -> True
    _ -> False

pub fun prim/(==)(p1: prim, p2: prim): bool
  match (p1, p2)
    (PInt, PInt) -> True
    (PString, PString) -> True
    _ -> False

pub fun side/(==)(s1: side, s2: side): bool
  match (s1, s2)
    (Whnf, Whnf) -> True
    (Delay, Delay) -> True
    _ -> False

pub fun fill/(==)(f1: fill, f2: fill): bool
  match (f1, f2)
    (Full, Full) -> True
    (MaybeEmpty, MaybeEmpty) -> True
    _ -> False

pub fun raw-type/(==)(r1: raw-type, r2: raw-type): bool
  r1.raw-name == r2.raw-name

pub fun int-type/(==)(t1: int-type, t2: int-type): bool
  RInt(t1).raw-name == RInt(t2).raw-name

pub fun lit/(==)(l1: lit, l2: lit): bool
  match (l1, l2)
    (LitSmallInt(n), LitSmallInt(m)) -> n == m
    (LitInt(t1, n), LitInt(t2, m)) -> t1 == t2 && n == m
    (LitChar(c), LitChar(d)) -> c == d
    (LitFloat(f), LitFloat(g)) -> f == g
    _ -> False

pub fun constant/(==)(c1: constant, c2: constant): bool
  match (c1, c2)
    (ConstInt(n), ConstInt(m)) -> n == m
    (ConstString(s), ConstString(t)) -> s == t
    _ -> False

fun mvt-eq((m1, t1): (mode, vtype), (m2, t2): (mode, vtype)): div bool
  m1 == m2 && t1 == t2

fun pmv-eq((x1, m1, t1): (path, mode, vtype), (x2, m2, t2): (path, mode, vtype)): div bool
  x1 == x2 && m1 == m2 && t1 == t2

fun bind-eq((x1, e1): (path, vexpr), (x2, e2): (path, vexpr)): div bool
  x1 == x2 && e1 == e2

pub fun atype/(==)(a1: atype, a2: atype): div bool
  match (a1, a2)
    (ABox(v1), ABox(v2)) -> v1 == v2
    (AScalar(r1), AScalar(r2)) -> r1 == r2
    (AUnit, AUnit) -> True
    (ASum(xs), ASum(ys)) -> list-eq(xs, ys, fn((i, a), (j, b)) i == j && a == b)
    (ALazy(l1, s1), ALazy(l2, s2)) -> l1 == l2 && s1 == s2
    (AFun(ps1, r1), AFun(ps2, r2)) -> list-eq(ps1, ps2, mvt-eq) && r1 == r2
    (AForall(as1, b1), AForall(as2, b2)) -> as1 == as2 && b1 == b2
    (AVar(x), AVar(y)) -> x == y
    (AApp(x, xs), AApp(y, ys)) -> x == y && list-eq(xs, ys, atype/(==))
    (ACon(c1, xs), ACon(c2, ys)) -> c1 == c2 && list-eq(xs, ys, atype/(==))
    (AAny, AAny) -> True
    (APrim(p1), APrim(p2)) -> p1 == p2
    (ALam(as1, b1), ALam(as2, b2)) -> as1 == as2 && b1 == b2
    _ -> False

pub fun vtype/(==)(t1: vtype, t2: vtype): div bool
  match (t1, t2)
    (VPtr(a), VPtr(b)) -> a == b
    (VUnit, VUnit) -> True
    (VSum(xs), VSum(ys)) -> list-eq(xs, ys, fn((_, a), (_, b)) a == b)
    (VProd(xs), VProd(ys)) -> list-eq(xs, ys, fn((_, a), (_, b)) a == b)
    (VRaw(r1), VRaw(r2)) -> r1 == r2
    (VExists(as1, b1), VExists(as2, b2)) -> as1 == as2 && b1 == b2
    (VReuse(f1, n1, d1), VReuse(f2, n2, d2)) -> f1 == f2 && n1 == n2 && maybe-eq(d1, d2, contents/(==))
    (VCtx(f1, a1, b1), VCtx(f2, a2, b2)) -> f1 == f2 && a1 == a2 && b1 == b2
    (VCell(n1, a1), VCell(n2, a2)) -> n1 == n2 && a1 == a2
    (VOrNull(a), VOrNull(b)) -> a == b
    (VToken, VToken) -> True
    _ -> False

pub fun contents/(==)(Contents(k1, v1, t1): contents, Contents(k2, v2, t2): contents): div bool
  k1 == k2 && maybe-eq(v1, v2, vval/(==)) && t1 == t2

pub fun ty/(==)(t1: ty, t2: ty): div bool
  match (t1, t2)
    (A(a), A(b)) -> a == b
    (V(a), V(b)) -> a == b
    _ -> False

pub fun aval/(==)(a1: aval, a2: aval): div bool
  match (a1, a2)
    (Fun(f), Fun(g)) -> f == g
    (UnitA, UnitA) -> True
    (InjA(i, t1, v1), InjA(j, t2, v2)) -> i == j && t1 == t2 && v1 == v2
    (Roll(t1, v1), Roll(t2, v2)) -> t1 == t2 && v1 == v2
    (InjLazy(s1, t1, v1), InjLazy(s2, t2, v2)) -> s1 == s2 && t1 == t2 && v1 == v2
    (Box(v1), Box(v2)) -> v1 == v2
    (Constant(c1), Constant(c2)) -> c1 == c2
    (Scalar(v1), Scalar(v2)) -> v1 == v2
    (OpenCon(c1, ts1, vs1), OpenCon(c2, ts2, vs2)) -> c1 == c2 && list-eq(ts1, ts2, atype/(==)) && list-eq(vs1, vs2, vval/(==))
    (Lam(ps1, r1, e1), Lam(ps2, r2, e2)) -> list-eq(ps1, ps2, pmv-eq) && r1 == r2 && e1 == e2
    (BoxAt(r1, v1), BoxAt(r2, v2)) -> r1 == r2 && v1 == v2
    _ -> False

pub fun vval/(==)(v1: vval, v2: vval): div bool
  match (v1, v2)
    (Var(x), Var(y)) -> x == y
    (UnitV, UnitV) -> True
    (Lit(l1), Lit(l2)) -> l1 == l2
    (Inj(i, t1, x1), Inj(j, t2, x2)) -> i == j && t1 == t2 && x1 == x2
    (Tuple(xs), Tuple(ys)) -> list-eq(xs, ys, vval/(==))
    (Ptr(t1, a1), Ptr(t2, a2)) -> t1 == t2 && a1 == a2
    (Pack(t1, ts1, x1), Pack(t2, ts2, x2)) -> t1 == t2 && list-eq(ts1, ts2, atype/(==)) && x1 == x2
    (TyApp(x1, ts1), TyApp(x2, ts2)) -> x1 == x2 && list-eq(ts1, ts2, atype/(==))
    (Up(x1), Up(x2)) -> x1 == x2
    (NoReuse(n1, d1), NoReuse(n2, d2)) -> n1 == n2 && maybe-eq(d1, d2, contents/(==))
    (Hole, Hole) -> True
    (Context(b1, x1), Context(b2, x2)) -> b1 == b2 && x1 == x2
    (Some(x1), Some(x2)) -> x1 == x2
    (Null(t1), Null(t2)) -> t1 == t2
    _ -> False

pub fun join-def/(==)(JoinDef(j1, tvs1, ps1, e1): join-def, JoinDef(j2, tvs2, ps2, e2): join-def): div bool
  j1 == j2 && tvs1 == tvs2 && list-eq(ps1, ps2, pmv-eq) && e1 == e2

pub fun vexpr/(==)(x1: vexpr, x2: vexpr): div bool
  match (x1, x2)
    (Ret(v1), Ret(v2)) -> v1 == v2
    (Let(x, t, a, b), Let(y, s, c, d)) -> x == y && t == s && a == c && b == d
    (LetGlob(x, g, ts, e), LetGlob(y, h, ss, f)) -> x == y && g == h && list-eq(ts, ss, atype/(==)) && e == f
    (Unreachable(m1, t), Unreachable(m2, s)) -> m1 == m2 && t == s
    (CastEv(u, t, e), CastEv(u2, t2, f)) -> u == u2 && t == t2 && e == f
    (Total(k, e), Total(k2, f)) -> k == k2 && e == f
    (Call(f, ts, vs), Call(g, ss, ws)) -> f == g && list-eq(ts, ss, atype/(==)) && list-eq(vs, ws, vval/(==))
    (App(f, vs), App(g, ws)) -> f == g && list-eq(vs, ws, vval/(==))
    (Proj(v, i, x, e), Proj(w, j, y, f)) -> v == w && i == j && x == y && e == f
    (CaseV(v, as1), CaseV(w, as2)) -> v == w && list-eq(as1, as2, fn((i, x, e), (j, y, f)) i == j && x == y && e == f)
    (CaseA(v, as1, d1), CaseA(w, as2, d2)) -> v == w && list-eq(as1, as2, fn((i, x, e), (j, y, f)) i == j && x == y && e == f) && maybe-eq(d1, d2, bind-eq)
    (SplitA(v, k, l1, h1), SplitA(w, k2, l2, h2)) -> v == w && k == k2 && bind-eq(l1, l2) && bind-eq(h1, h2)
    (IfWhnf(v, a, b), IfWhnf(w, c, d)) -> v == w && bind-eq(a, c) && bind-eq(b, d)
    (Deref(v, x, e), Deref(w, y, f)) -> v == w && x == y && e == f
    (LetCast(v, b, x, e), LetCast(w, c, y, f)) -> v == w && b == c && x == y && e == f
    (Unroll(v, x, e), Unroll(w, y, f)) -> v == w && x == y && e == f
    (Unbox(v, x, e), Unbox(w, y, f)) -> v == w && x == y && e == f
    (Unscalar(v, x, e), Unscalar(w, y, f)) -> v == w && x == y && e == f
    (Unpack(v, as1, x, e), Unpack(w, as2, y, f)) -> v == w && as1 == as2 && x == y && e == f
    (IsNull(v, n, b), IsNull(w, m, c)) -> v == w && n == m && bind-eq(b, c)
    (IfYielding(v, a, b), IfYielding(w, c, d)) -> v == w && bind-eq(a, c) && bind-eq(b, d)
    (CaseLit(v, as1, d), CaseLit(w, as2, e)) -> v == w && list-eq(as1, as2, fn((l, a), (m, b)) l == m && a == b) && d == e
    (CaseOpen(v, as1, d), CaseOpen(w, as2, e)) -> v == w && list-eq(as1, as2, fn((c, xs, a), (c2, ys, b)) c == c2 && list-eq(xs, ys, path/(==)) && a == b) && d == e
    (Gen(as1, e), Gen(as2, f)) -> as1 == as2 && e == f
    (Drop(x, e), Drop(y, f)) -> x == y && e == f
    (Free(x, e), Free(y, f)) -> x == y && e == f
    (Dup(n, x, e), Dup(m, y, f)) -> n == m && x == y && e == f
    (IsUnique(x, a, b), IsUnique(y, c, d)) -> x == y && a == c && b == d
    (IfFull(x, a, b), IfFull(y, c, d)) -> x == y && a == c && b == d
    (UnboxRu(x, e), UnboxRu(y, f)) -> x == y && e == f
    (CopyRu(x, r, e), CopyRu(y, s, f)) -> x == y && r == s && e == f
    (AllocRu(x, r, e), AllocRu(y, s, f)) -> x == y && r == s && e == f
    (Lock(x, e), Lock(y, f)) -> x == y && e == f
    (Join(j, tvs, ps, a, b), Join(k, tvs2, ps2, c, d)) -> j == k && tvs == tvs2 && list-eq(ps, ps2, pmv-eq) && a == c && b == d
    (JoinRec(t, ds, e), JoinRec(s, ds2, f)) -> t == s && list-eq(ds, ds2, join-def/(==)) && e == f
    (Append(a, b), Append(c, d)) -> a == c && b == d
    (Plug(a, b), Plug(c, d)) -> a == c && b == d
    (CtxCopy(a), CtxCopy(b)) -> a == b
    (Memoize(c, s, k, v), Memoize(c2, s2, k2, v2)) -> c == c2 && s == s2 && k == k2 && v == v2
    (Jump(j, ts, vs), Jump(k, ss, ws)) -> j == k && list-eq(ts, ss, atype/(==)) && list-eq(vs, ws, vval/(==))
    _ -> False

pub fun vexpr/(!=)(x1: vexpr, x2: vexpr): div bool
  !(x1 == x2)

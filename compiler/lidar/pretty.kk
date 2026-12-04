//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Printing.
//
// A program prints with everything but the type annotations of values, which follow from where
// the values occur: the module name, the datatypes of the module with the labels of their
// constructors in their bodies, the signatures of the module without a definition (externals and constructors
// of open types), and the definitions. Imported datatypes and signatures are not printed.
//
// In a definition, paths are shortened by the labels of datatypes (`shortSteps`): `t.Node.left`
// for `t.deref.roll.Node.contents.left`. The binder of a destructuring prints the information
// that its path omits (the tag of an alternative, the index of a field), and every path prints
// differently from the other binders of the definition, so that a printed path names its binder.
// Where two binders would print the same, they print with all their steps. Names that could be
// read as keywords or other tokens are in backquotes.
//
// Messages print values, types and expressions without a program, with all their steps.
//
// The output is the reference compiler's byte for byte, so that the IR of the two can be compared:
// documents render without a width limit (upstream's `LayoutOptions Unbounded`; nothing here groups),
// `vsep` keeps empty documents as empty lines (unlike `pretty/pprint`'s), and literals print with
// Haskell's `show` (`hs-show-*`).
module compiler/lidar/pretty

import std/num/float64
import std/data/map
import std/data/set
import pretty/pprint
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/traversal

// how a definition prints its paths
//
// The printers that take a `pp` are `noinline`: they call each other through lambdas that capture
// it, and multi-step specialization then inlines a fresh copy of the group for every chain of
// calls through it. Measured on `aval/ppr` and its siblings at -O1: 45MB of C (15159 lifted
// functions for `aval/ppr` alone) and over 15GB in both compilers; the same shape in 30 lines is
// typed-port-repros/work/specblow.kk (2583 functions, 43 with `noinline`).
pub alias pp = (path) -> div doc

// renders a document; the printer chooses no layouts, so the width does not matter
pub fun render(d: doc): div string
  display-string(render-pretty(1.0, 1000000000, d))

pub fun atype/ppr(a: atype): div string
  pretty-a(full-path, a).render

pub fun vtype/ppr(t: vtype): div string
  pretty-v(full-path, t).render

pub fun ty/ppr(t: ty): div string
  pretty-t(full-path, t).render

pub fun aval/ppr(v: aval): div string
  pretty-aval(full-path, v).render

pub fun vval/ppr(v: vval): div string
  pretty-val(full-path, v).render

pub fun vexpr/ppr(e: vexpr): div string
  pretty-expr(full-path, e).render

pub fun def/ppr(d: def): div string
  pretty-def(full-path, NoFip(False), d).render

pub fun program/ppr(p: program): div string
  pretty-program(p).render

// `vsep` that keeps empty documents, as empty lines
fun vsepx(ds: list<doc>): doc
  match ds
    Nil -> empty
    Cons(d, rest) -> rest.foldl(d, fn(x, y) x |.| line |.| y)

//--------------------------------------------------------------------------
// Haskell's `show` of literals
//--------------------------------------------------------------------------

// the ASCII control characters by name (`\SOH`), as Haskell's `showLitChar` prints them
val ascii-names = ["NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "a", "b", "t", "n", "v", "f", "r", "SO", "SI",
                   "DLE", "DC1", "DC2", "DC3", "DC4", "NAK", "SYN", "ETB", "CAN", "EM", "SUB", "ESC", "FS", "GS", "RS", "US"]

// one character of a string or character literal; `next` is the following character of a string,
// which decides whether a numeric escape needs the empty escape `\&`
fun hs-escape(c: char, next: maybe<char>): string
  val code = c.int
  fun is-digit-next() match next { Just(d) -> d >= '0' && d <= '9'; Nothing -> False }
  if c == '\\' then "\\\\"
  elif code >= 127 then
    val s = if code == 127 then "\\DEL" else "\\" ++ code.show
    if code != 127 && is-digit-next() then s ++ "\\&" else s
  elif code < 32 then
    val s = "\\" ++ ascii-names[code].default("")
    if code == 14 && next == Just('H') then s ++ "\\&" else s
  else c.string

pub fun hs-show-string(s: string): string
  val cs = s.list
  val body = cs.map-indexed fn(i, c)
    if c == '"' then "\\\"" else hs-escape(c, cs[i + 1])
  "\"" ++ body.join ++ "\""

pub fun hs-show-char(c: char): string
  if c == '\'' then "'\\''"
  elif c == '"' then "'\"'"
  else "'" ++ hs-escape(c, Nothing) ++ "'"

// Haskell's `show` of a `Double`: the shortest digits that read back as the same number, in
// positional notation for 0.1 <= |d| < 10^7 and in scientific notation otherwise.
pub fun hs-show-double(d: float64): div string
  if d.is-nan then "NaN"
  elif d.is-posinf then "Infinity"
  elif d.is-neginf then "-Infinity"
  elif d < 0.0 || (d == 0.0 && (1.0 / d) < 0.0) then "-" ++ hs-show-double(0.0 - d)
  elif d == 0.0 then "0.0"
  else
    val (digits, e) = shortest-digits(d)   // d = 0.digits * 10^e
    if d >= 0.1 && d < 10000000.0 then
      if e <= 0 then "0." ++ "0".repeat(0 - e) ++ digits
      else
        val ds = digits ++ "0".repeat(max(0, e - digits.count))
        val int-part = ds.first(e).string
        val frac = ds.slice.drop(e).string
        int-part ++ "." ++ (if frac.is-empty then "0" else frac)
    else
      val first = digits.first.string
      val rest = digits.slice.drop(1).string
      first ++ "." ++ (if rest.is-empty then "0" else rest) ++ "e" ++ (e - 1).show

// the shortest decimal digits of a positive double that read back as it, with its exponent:
// d = 0.digits * 10^exp
fun shortest-digits(d: float64): div (string, int)
  fun try(prec: int): (string, int)
    // `show-exp` prints `m.mmmmmme+x` with `prec` digits after the point
    val s = d.show-exp(prec)
    val (mant, ex) = match s.split("e") { [m, x] -> (m, x); _ -> (s, "0") }
    val digits = mant.replace-all(".", "")
    val ex' = ex.replace-all("+", "").parse-int.default(0)
    (digits, ex' + 1)
  fun search(prec: int): div (string, int)
    val (digits, e) = try(prec)
    if prec >= 16 || parse-float64(d.show-exp(prec)) == Just(d) then (digits.strip-trailing-zeros, e)
    else search(prec + 1)
  search(0)

fun strip-trailing-zeros(s: string): string
  val cs = s.list.reverse.drop-while(fn(c) c == '0').reverse
  if cs.is-nil then "0" else cs.string

//--------------------------------------------------------------------------
// Names and paths
//--------------------------------------------------------------------------

fun nm(n: name): doc
  n.show.escape.text

// a name in backquotes if it could be read as a keyword or another token (an operator in
// parentheses could be read as that of a sum or product)
fun escape(s: string): string
  if s.reserved then "`" ++ s ++ "`" else s

val keywords: list<string>
  = ("ret let glob in of case split at if-whnf whnf delay ptr roll box const scalar pack dup drop free" ++
     " if-unique if-full then else join rec and jump fn gen forall exists unreachable" ++
     " cast cast-ev total memoize ctx ctx-copy hole some null is-null if-yielding yield up down lock @ @copy _" ++
     " module data con inline noinline noreuse noextract fun val ondemand extern foreign Box Scalar I KCtx NaN Infinity" ++
     " char ssize_t intptr_t float64 float32 int64 int32 int16 int8 uint8").split(" ")

pub fun reserved(s: string): bool
  fun numbered(p: string): bool
    match s.starts-with(p)
      Just(rest) -> { val r = rest.string; !r.is-empty && r.string/list.all(is-digit) }
      Nothing -> False
  s.is-empty || s.starts-with("(").is-just || keywords.any(fn(k) k == s) || s.starts-with("box@").is-just
    || ["v", "inj", "inj-a", "reuse", "no-reuse", "cell"].any(numbered)

// a path with all its steps
pub fun full-path(x: path): div doc
  x.show-path.text

fun show-path(Path(x, ss): path): string
  Cons(x.show.escape, ss.map(show)).join(".")

// the fields of each constructor of a reference datatype (paths into values name no
// constructors of value datatypes, whose names may clash with those of reference datatypes)
alias fields = map<name, list<field>>

fun fields-of(tdefs: type-defs): fields
  val entries = tdefs.values.flatmap fn(d)
    match d.body
      BodyRef -> d.labels.map(fn(l) (l.con-name, l.fields))
      _ -> []
  map/from-list(entries)

// The steps of a path, shortened by labels: a constructor stands for the steps to its
// alternative (`deref`, `roll`, and the tests of the tag on the way: `whnf`, `delay`, `lo`, `hi`
// and `rest`), and a field for the steps into the contents of its box (from the pointer, if it
// has no constructor). The contents of a constructor with one field are that field.
fun short-steps(fs: fields, ss0: list<step>): div list<string>
  fun to-alt(s: step): bool
    match s
      SDeref -> True
      SRoll -> True
      SWhnf -> True
      SDelay -> True
      SLo -> True
      SHi -> True
      SRest -> True
      _ -> False
  fun to-box(s: step): bool
    match s
      SDeref -> True
      SRoll -> True
      _ -> False
  // cfs: the fields of the constructor of the box at which the steps start
  fun go(cfs: list<field>, ss: list<step>): div list<string>
    match ss
      Nil -> Nil
      Cons(SContents, rest) | cfs.length == 1 -> Cons(cfs.head.default(pos-field(0)).show, go([], rest))
      Cons(SContents, Cons(SField(_, f), rest)) -> Cons(f.show, go([], rest))
      _ ->
        val (alts, after-alts) = ss.span(to-alt)
        val (boxes, after-boxes) = ss.span(to-box)
        match (alts, after-alts)
          (Cons, Cons(SInjA, _)) -> go([], after-alts)
          _ -> match (boxes, after-boxes)
            (Cons, Cons(SContents, Cons(SField, _))) -> go([], after-boxes)
            _ -> match ss
              Cons(SInjA(_, c), rest) -> Cons(c.show, go(fs.lookup(c.con-name).default([]), rest))
              Cons(s, rest) -> Cons(s.show, go([], rest))
              Nil -> Nil
  go([], ss0)

// The paths of a definition: shortened, unless another binder of the definition would print the
// same, shortened or with all its steps. Steps compare by tag and index, so a path prints with
// the constructors and fields of its binder.
fun def-paths(fs: fields, d: def): div pp
  val params = match d
                 DefFun(args = ps) -> ps.map(fn((x, _, _)) x)
                 DefVal -> []
  val xs = params ++ d.body.binders-e
  val bound: map<path, path> = map/from-list(xs.map(fn(y) (y, y)))
  fun short(Path(r, ss): path): div string
    Cons(r.show.escape, short-steps(fs, ss)).join(".")
  val binders: map<string, list<path>> =
    (xs.map(fn(x) (short(x), [x])) ++ xs.map(fn(x) (show-path(x), [x])))
      .foldl(map/empty(), fn(m, (k, v)) m.update(k, v, fn(old, new) new ++ old))
  fn(x0)
    val x = bound.lookup(x0).default(x0)
    val s = short(x)
    if binders.lookup(s).default([]).all(fn(y) y == x) then s.text else full-path(x)

//--------------------------------------------------------------------------
// Types
//--------------------------------------------------------------------------

fun tv(v: tvar): doc
  ("v" ++ v.show).text

pub noinline fun pretty-a(pp: pp, a: atype): div doc
  match a
    ABox(t) -> "Box".text |.| parens(pretty-v(pp, t))
    AScalar(r) -> "Scalar".text |.| parens(pretty-raw(r))
    AUnit -> "1".text
    ASum(ts) -> parens(hsep(punctuate(ts.map(fn((i, t)) i.show.text |.| ":".text |.| atom-a(pp, t)), " +".text)))
    AFun(ps, r) -> parens(comma-sep(ps.map(fn((m, p)) mode-doc(m) |.| pretty-v(pp, p)))) |+| "->".text |+| pretty-v(pp, r)
    AForall(vs, b) -> "forall".text |+| hsep(vs.map(tv)) |.| ".".text |+| pretty-a(pp, b)
    AVar(v) -> tv(v)
    AApp(v, ts) -> tv(v) |.| angles(comma-sep(ts.map(fn(t) pretty-a(pp, t))))
    ACon(n, Nil) -> nm(n)
    ACon(n, ts) -> nm(n) |.| angles(comma-sep(ts.map(fn(t) pretty-a(pp, t))))
    AAny -> "any".text
    APrim(PInt) -> "int".text
    APrim(PString) -> "string".text
    ALam(vs, b) -> parens("\\".text |.| hsep(vs.map(tv)) |.| ".".text |+| pretty-a(pp, b))
    ALazy(l, b) -> parens(atom-a(pp, l) |+| "~>".text |+| atom-a(pp, b))

// a type that extends to the right in parentheses
noinline fun atom-a(pp: pp, a: atype): div doc
  match a
    AFun -> parens(pretty-a(pp, a))
    AForall -> parens(pretty-a(pp, a))
    _ -> pretty-a(pp, a)

fun mode-doc(m: mode): doc
  match m
    Owned -> empty
    Unique -> "!".text
    Borrowed -> "^".text

pub noinline fun pretty-v(pp: pp, t: vtype): div doc
  match t
    VPtr(a as AVar) -> pretty-a(pp, a) |.| "*".text
    VPtr(a as ACon) -> pretty-a(pp, a) |.| "*".text
    VPtr(AAny) -> "any*".text
    VPtr(a as APrim) -> pretty-a(pp, a) |.| "*".text
    VPtr(a) -> parens(pretty-a(pp, a)) |.| "*".text
    VReuse(f, n, c) -> ("reuse" ++ (if f == Full then "!" else "") ++ n.show).text |.| pretty-contents(pp, c)
    VUnit -> "I".text
    VSum(ts) -> infixes("(+)", ts.map-indexed(fn(i, (c, s)) labelled(c.show, "inj" ++ i.show, pretty-v(pp, s))))
    VProd(fs) -> infixes("(x)", fs.map-indexed(fn(i, (f, s)) labelled(f.show, "field" ++ i.show, pretty-v(pp, s))))
    VRaw(r) -> pretty-raw(r)
    VExists(vs, b) -> parens("exists".text |+| hsep(vs.map(tv)) |.| ".".text |+| pretty-v(pp, b))
    VCtx(f, a, b) -> ("ctx" ++ (if f == Full then "+" else "")).text |.| angles(comma-sep([pretty-a(pp, a), pretty-a(pp, b)]))
    VCell(n, a) -> ("cell" ++ n.show).text |.| angles(pretty-a(pp, a))
    VOrNull(b) -> pretty-v(pp, b) |.| "?".text
    VToken -> "KCtx".text

// a component of a sum or product with its label, unless that is the default one for its
// position (`tagCon`, `posField`)
fun labelled(l: string, def: string, d: doc): doc
  if l == def then d else l.escape.text |.| ":".text |+| d

// an n-ary sum or product; one with a single component ends with the operator
fun infixes(op: string, ds: list<doc>): doc
  match ds
    [d] -> parens(d |+| op.text)
    _ -> parens(hsep(punctuate(ds, (" " ++ op).text)))

fun pretty-raw(r: raw-type): doc
  r.raw-name.text

pub noinline fun pretty-t(pp: pp, t: ty): div doc
  match t
    A(a) -> pretty-a(pp, a)
    V(v) -> pretty-v(pp, v)

noinline fun pretty-contents(pp: pp, c: maybe<contents>): div doc
  match c
    Nothing -> empty
    Just(Contents(k, p, t)) ->
      brackets((match k { Just(i) -> i.show; Nothing -> "_" }).text |.| ";".text
               |+| (match p { Just(v) -> pretty-val(pp, v); Nothing -> "_".text })
               |+| ":".text |+| pretty-v(pp, t))

fun comma-sep(ds: list<doc>): doc
  hcat(punctuate(ds, ", ".text))

noinline fun ty-args(pp: pp, ts: list<atype>): div doc
  brackets(comma-sep(ts.map(fn(t) pretty-a(pp, t))))

fun ty-params(vs: list<tvar>): doc
  match vs
    Nil -> empty
    _ -> angles(comma-sep(vs.map(tv)))

noinline fun params-doc(pp: pp, ps: list<(path,mode,vtype)>): div doc
  parens(comma-sep(ps.map(fn((x, m, t)) mode-doc(m) |.| pp(x) |+| ":".text |+| pretty-v(pp, t))))

fun side-doc(s: side): doc
  match s
    Whnf -> "whnf".text
    Delay -> "delay".text

//--------------------------------------------------------------------------
// Values
//--------------------------------------------------------------------------

pub noinline fun pretty-aval(pp: pp, v: aval): div doc
  match v
    Fun(f) -> nm(f)
    UnitA -> "()".text
    InjA(i, _, x) -> ("inj-a" ++ i.show).text |+| atom-aval(pp, x)
    Roll(_, x) -> "roll".text |+| atom-aval(pp, x)
    InjLazy(d, _, x) -> side-doc(d) |+| atom-aval(pp, x)
    Box(x) -> "box".text |+| atom-val(pp, x)
    Constant(c) -> "const".text |+| pretty-constant(c)
    Scalar(x) -> "scalar".text |+| atom-val(pp, x)
    OpenCon(c, ts, vs) -> nm(c) |.| ty-args(pp, ts) |.| args-doc(pp, vs)
    Lam(ps, r, e) -> "fn".text |.| params-doc(pp, ps) |+| ":".text |+| pretty-v(pp, r) |+| "->".text |.| line |.| indent(pretty-expr(pp, e), 2)
    BoxAt(r, x) -> "box@".text |.| pp(r) |+| atom-val(pp, x)

pub noinline fun pretty-val(pp: pp, v: vval): div doc
  match v
    Var(x) -> pp(x)
    UnitV -> "()".text
    Lit(l) -> pretty-lit(l)
    Inj(i, _, x) -> ("inj" ++ i.show).text |+| atom-val(pp, x)
    Tuple([x]) -> parens(pretty-val(pp, x) |.| ",".text)   // not a value in parentheses
    Tuple(xs) -> parens(comma-sep(xs.map(fn(x) pretty-val(pp, x))))
    Ptr(_, Constant(c)) -> pretty-constant(c)   // the bare literal (`Parse.litValP`)
    Ptr(_, x) -> "ptr".text |+| atom-aval(pp, x)
    Pack(_, ts, x) -> "pack".text |.| ty-args(pp, ts) |+| atom-val(pp, x)
    TyApp(x, ts) -> atom-val(pp, x) |.| ty-args(pp, ts)
    Up(x) -> "up".text |+| atom-val(pp, x)
    NoReuse(n, p) -> ("no-reuse" ++ n.show).text |.| pretty-contents(pp, p)
    Hole -> "hole".text
    Context(_, x) -> "ctx".text |+| atom-val(pp, x)
    Some(x) -> "some".text |+| atom-val(pp, x)
    Null -> "null".text

noinline fun args-doc(pp: pp, vs: list<vval>): div doc
  parens(comma-sep(vs.map(fn(v) pretty-val(pp, v))))

noinline fun atom-aval(pp: pp, v: aval): div doc
  match v
    Fun -> pretty-aval(pp, v)
    UnitA -> pretty-aval(pp, v)
    _ -> parens(pretty-aval(pp, v))

noinline fun atom-val(pp: pp, v: vval): div doc
  match v
    Inj -> parens(pretty-val(pp, v))
    Ptr(_, Constant) -> pretty-val(pp, v)
    Ptr -> parens(pretty-val(pp, v))
    Pack -> parens(pretty-val(pp, v))
    Context -> parens(pretty-val(pp, v))
    Some -> parens(pretty-val(pp, v))
    Up -> parens(pretty-val(pp, v))
    _ -> pretty-val(pp, v)

fun pretty-lit(l: lit): div doc
  match l
    LitSmallInt(i) -> i.show.text
    LitInt(t, i) -> i.show.text |.| "_".text |.| pretty-raw(RInt(t))
    LitFloat(d) -> d.hs-show-double.text
    LitChar(c) -> c.hs-show-char.text

fun pretty-constant(c: constant): doc
  match c
    ConstInt(i) -> i.show.text
    ConstString(s) -> s.hs-show-string.text

//--------------------------------------------------------------------------
// Expressions
//--------------------------------------------------------------------------

pub noinline fun pretty-expr(pp: pp, expr: vexpr): div doc
  // `let` with a mode, followed by the body on the next line
  fun let-in(lhs: doc, rhs: doc, body: vexpr): div doc
    vsepx(["let".text |+| lhs |+| "=".text |+| rhs |+| "in".text, pretty-expr(pp, body)])
  // a statement followed by the rest on the next line
  fun stmt(s: doc, body: vexpr): div doc
    vsepx([s |.| ";".text, pretty-expr(pp, body)])
  // a case-like expression with one alternative per line
  fun case-of(kw: string, scrut: doc, alts: list<(doc, vexpr)>): div doc
    vsepx([kw.text |+| scrut |+| "of".text, indent(vsepx(alts.map(fn((pat, e)) pat |+| "->".text |+| align(pretty-expr(pp, e)))), 2)])
  fun if-then(test: doc, e1: vexpr, e2: vexpr): div doc
    vsepx([test, indent(vsepx(["then".text |+| align(pretty-expr(pp, e1)), "else".text |+| align(pretty-expr(pp, e2))]), 2)])
  match expr
    Ret(v) -> "ret".text |+| atom-val(pp, v)
    Let(x, t, e1, e2) -> let-in(pp(x) |+| ":".text |+| pretty-v(pp, t), align(pretty-expr(pp, e1)), e2)
    LetGlob(x, g, ts, e) -> let-in("glob".text |+| pp(x), if ts.is-nil then nm(g) else nm(g) |.| ty-args(pp, ts), e)
    Unreachable(msg) -> match msg { Nothing -> "unreachable".text; Just(m) -> "unreachable".text |+| m.hs-show-string.text }
    Call(f, Nil, vs) -> nm(f) |.| args-doc(pp, vs)
    Call(f, ts, vs) -> nm(f) |.| ty-args(pp, ts) |.| args-doc(pp, vs)
    App(f, vs) -> pp(f) |.| args-doc(pp, vs)
    Proj(v, i, x, e) -> let-in(pp(x), atom-val(pp, v) |.| ".".text |.| i.show.text, e)
    CaseV(v, alts) -> case-of("case", pretty-val(pp, v), alts.map(fn((i, x, e)) (("inj" ++ i.show).text |+| pp(x), e)))
    SplitA(v, k, (x, e1), (y, e2)) -> case-of("split", pp(v) |+| "at".text |+| k.show.text, [(pp(x), e1), (pp(y), e2)])
    IfWhnf(v, (x, e1), (y, e2)) -> case-of("if-whnf", pp(v), [(side-doc(Whnf) |+| pp(x), e1), (side-doc(Delay) |+| pp(y), e2)])
    CaseA(v, alts, def) ->
      case-of("case", pp(v), alts.map(fn((i, x, e)) (("inj-a" ++ i.show).text |+| pp(x), e))
                             ++ (match def { Just((x, e)) -> [("_".text |+| pp(x), e)]; Nothing -> [] }))
    Deref(v, x, e) -> let-in("ptr".text |+| pp(x), pretty-val(pp, v), e)
    LetCast(v, b, x, e) -> let-in("cast".text |.| ty-args(pp, [b]) |+| pp(x), pretty-val(pp, v), e)
    Unroll(v, x, e) -> let-in("roll".text |+| pp(x), pp(v), e)
    Unbox(v, x, e) -> let-in("box".text |+| pp(x), pp(v), e)
    Unscalar(v, x, e) -> let-in("scalar".text |+| pp(x), pp(v), e)
    IsNull(v, n, (x, e)) -> case-of("is-null", pretty-val(pp, v), [("null".text, n), (pp(x), e)])
    IfYielding(v, (k3, e3), (k2, e2)) -> case-of("if-yielding", pretty-val(pp, v), [("yield".text |+| pp(k3), e3), (pp(k2), e2)])
    Unpack(v, vs, x, e) -> let-in("pack".text |.| brackets(comma-sep(vs.map(tv))) |+| pp(x), pretty-val(pp, v), e)
    CaseLit(v, alts, def) -> case-of("case", pretty-val(pp, v), alts.map(fn((l, e)) (pretty-lit(l), e)) ++ [("_".text, def)])
    Dup(n, x, e) -> stmt(("dup".text |.| (if n == 1 then empty else brackets(n.show.text))) |+| pp(x), e)
    Drop(x, e) -> stmt("drop".text |+| pp(x), e)
    Free(r, e) -> stmt("free".text |+| pp(r), e)
    IsUnique(x, e1, e2) -> if-then("if-unique".text |+| pp(x), e1, e2)
    IfFull(r, e1, e2) -> if-then("if-full".text |+| pp(r), e1, e2)
    UnboxRu(z, e) -> let-in("@".text |+| pp(child(z, SCredit)), pp(z), e)
    CopyRu(z, r, e) -> let-in("@copy".text |+| pp(r), pp(z), e)
    AllocRu(z, r, e) -> let-in("@alloc".text |+| pp(r), pp(z), e)
    Lock(z, e) -> let-in("lock".text |+| pp(child(z, SCredit)), pp(z), e)
    Join(j, tvs, ps, e1, e2) ->
      vsepx(["join".text |+| nm(j) |.| ty-params(tvs) |.| params-doc(pp, ps) |+| "=".text,
             indent(pretty-expr(pp, e1), 2),
             "in".text |+| align(pretty-expr(pp, e2))])
    JoinRec(t, ds, e) ->
      val heads = ds.map-indexed fn(i, JoinDef(j, tvs, ps, e1))
        val kw = if i == 0 then "join rec" else "and"
        val res = if i == 0 then ":".text |+| pretty-v(pp, t) |+| "=".text else "=".text
        vsepx([kw.text |+| nm(j) |.| ty-params(tvs) |.| params-doc(pp, ps) |+| res, indent(pretty-expr(pp, e1), 2)])
      vsepx(heads ++ ["in".text |+| align(pretty-expr(pp, e))])
    Jump(j, Nil, vs) -> "jump".text |+| nm(j) |.| args-doc(pp, vs)
    Jump(j, ts, vs) -> "jump".text |+| nm(j) |.| ty-args(pp, ts) |.| args-doc(pp, vs)
    Plug(c, v) -> atom-val(pp, c) |.| brackets(pretty-val(pp, v))
    Append(c, d) -> atom-val(pp, c) |+| "++".text |+| atom-val(pp, d)
    CtxCopy(c) -> "ctx-copy".text |+| atom-val(pp, c)
    CastEv(u, t, e) -> "cast-ev".text |.| brackets(pretty-v(pp, u) |.| ",".text |+| pretty-v(pp, t)) |+| align(pretty-expr(pp, e))
    Memoize(c, d, k, v) -> "memoize".text |+| atom-val(pp, c) |+| parens(side-doc(d) |+| parens(("inj" ++ k.show).text |+| atom-val(pp, v)))
    Gen(vs, e) -> "gen".text |+| hsep(vs.map(tv)) |.| ".".text |+| align(pretty-expr(pp, e))
    Total(k, e) -> "total".text |+| pp(k) |.| ".".text |+| align(pretty-expr(pp, e))
    CaseOpen(v, alts, def) -> case-of("case", pp(v), alts.map(fn((c, xs, e)) (nm(c) |.| parens(comma-sep(xs.map(pp))), e)) ++ [("_".text, def)])

//--------------------------------------------------------------------------
// Programs
//--------------------------------------------------------------------------

fun inline-doc(inl: def-inline): doc
  match inl
    InlineAuto -> empty
    _ -> inl.show.text |.| " ".text   // `inline` or `noinline`

// the passes that a function opts out of
fun passes-doc(pa: def-passes): doc
  hcat((if pa.pass-reuse then [] else ["noreuse ".text]) ++ (if pa.pass-extract then [] else ["noextract ".text]))

// an annotation, before `fun` as in Koka
fun fip-doc(fip: fip): doc
  if fip.is-fip-top then empty else fip.show.text |.| " ".text

// a definition, with the annotation of a function
pub noinline fun pretty-def(pp: pp, fip: fip, d: def): div doc
  fun body(hd: doc, e: vexpr): div doc
    vsepx([hd, indent(pretty-expr(pp, e), 2)])
  match d
    DefFun(f, vs, ps, q, r, e, inl, pa) ->
      body(inline-doc(inl) |.| passes-doc(pa) |.| fip-doc(fip) |.| "fun".text |+| nm(f) |.| ty-params(vs) |.| params-doc(pp, ps) |+| ":".text |+| mode-doc(q) |.| pretty-v(pp, r) |+| "=".text, e)
    DefVal(x, vs, ini, t, e) ->
      val kw = match ini { OnDemand -> "ondemand val"; AtLoad -> "val" }
      body(kw.text |+| nm(x) |.| ty-params(vs) |+| ":".text |+| pretty-v(pp, t) |+| "=".text, e)

// The declaration of a datatype, whose alternatives are labelled by their constructors instead
// of their tags: the tags are those of the labels, in order (and in a lazy sum `L ~> S`, those of
// S come first), with their local qualifiers. The only field of a constructor is labelled in its
// box, as it is no product. The body of a value datatype (`value :=`) labels the fields of each
// constructor as a product, even a single one. The declared types of the fields of a constructor
// follow (`decl C(T, _)`), if any.
fun pretty-type-def(TypeDef(n, vs, body, labels): type-def): div doc
  fun shape(fs: list<field>, t: atype): div doc
    match (fs, t)
      ([f], ABox(v)) -> "Box".text |.| parens(f.show.escape.text |.| ":".text |+| pretty-v(full-path, v))
      _ -> atom-a(full-path, t)
  fun alt(i: int, t: atype): div doc
    match labels.drop(i)
      Cons(ConLabel(c, fs, _), _) -> nm(c.unqualify) |.| ":".text |+| shape(fs, t)
      Nil -> i.show.text |.| ":".text |+| atom-a(full-path, t)
  fun labelled-body(b: atype): div doc
    match b
      ASum(ts) -> parens(hsep(punctuate(ts.map(fn((i, t)) alt(i, t)), " +".text)))
      ALazy(l, s) -> parens(labelled-body(l) |+| "~>".text |+| labelled-body(s))
      _ -> alt(0, b)
  fun as-fields(fs: list<field>, t: vtype): div vtype
    match (fs, t)
      ([f], VExists(ws, s)) -> VExists(ws, as-fields([f], s))
      ([f], _) -> VProd([(f, t)])
      _ -> t
  fun valt(l: con-label, t: vtype): div doc
    nm(l.con-name.unqualify) |.| ":".text |+| pretty-v(full-path, as-fields(l.fields, t))
  fun labelled-value(v: vtype): div doc
    match (labels, v)
      (Nil, _) -> pretty-v(full-path, v)
      ([l], _) -> valt(l, v)
      (_, VSum(ts)) -> parens(hsep(punctuate(zip(labels, ts).map(fn((l, (_, t))) valt(l, t)), " +".text)))
      _ -> pretty-v(full-path, v)
  val body-doc = match body
                   BodyRef(b) -> " :=".text |+| labelled-body(b)
                   BodyValue(v) -> " value :=".text |+| labelled-value(v)
                   BodyOpen -> " open".text
                   BodyAbstract -> empty
  val decls = labels.filter(fn(l) l.decls.any(is-just)).map fn(ConLabel(c, _, ds))
                " decl".text |+| nm(c.unqualify) |.| parens(comma-sep(ds.map(fn(m) match m { Just(x) -> nm(x); Nothing -> "_".text })))
  "data".text |+| nm(n) |.| ty-params(vs) |.| body-doc |.| hcat(decls)

// a signature without a definition: an external function or value, or a constructor of an open
// datatype
fun pretty-sig(n: name, s: sig): div doc
  match s
    SigFun(vs, ps, q, r, fip) ->
      fip-doc(fip) |.| "fun".text |+| nm(n) |.| ty-params(vs) |.| parens(comma-sep(ps.map(fn((m, t)) mode-doc(m) |.| pretty-v(full-path, t))))
        |+| ":".text |+| mode-doc(q) |.| pretty-v(full-path, r)
    SigVal(vs, t) -> "val".text |+| nm(n) |.| ty-params(vs) |+| ":".text |+| pretty-v(full-path, t)
    SigCon(vs, ts, t) -> "con".text |+| nm(n) |.| ty-params(vs) |.| parens(comma-sep(ts.map(fn(x) pretty-v(full-path, x))))
                         |+| ":".text |+| nm(t) |.| ty-params(vs)

// Koka's C types of an external, and its format
fun pretty-extern(n: name, ExternDef(fmt, ps, r): extern-def): doc
  fun ktype-doc(t: ktype): doc
    match t
      KCon(c) -> nm(c)
      KBox -> "box".text
      KFun -> "fun".text
  "extern".text |+| nm(n) |.| parens(comma-sep(ps.map(fn((x, t)) nm(x) |.| ":".text |+| ktype-doc(t)))) |+| ":".text |+| ktype-doc(r)
    |+| "=".text |+| fmt.hs-show-string.text

fun pretty-foreign(Foreign(hs, es, ss): foreign): list<doc>
  [("header", hs), ("end", es), ("source", ss)].flatmap fn((k, cs))
    cs.map(fn(c) "foreign".text |+| k.text |+| c.hs-show-string.text)

pub fun pretty-program(prog: program): div doc
  fun local(n: name): bool
    n.qualifier == prog.name
  val defined: set<name> = set/from-list(prog.defs.map(fn(d) d.name))
  val fs = fields-of(prog.types)
  val sections = [ ["module".text |+| nm(prog.name)],
                   pretty-foreign(prog.foreign),
                   prog.types.values.filter(fn(d) local(d.name)).map(pretty-type-def),
                   prog.sigs.list.filter(fn((n, _)) local(n) && !defined.member(n)).map(fn((n, s)) pretty-sig(n, s)),
                   prog.externs.list.filter(fn((n, _)) local(n)).map(fn((n, x)) pretty-extern(n, x)),
                   prog.defs.map(fn(d) pretty-def(def-paths(fs, d), fip-of(prog.sigs, d.name), d)) ]
  vsepx(sections.filter(fn(s) !s.is-nil).map(vsepx).intersperse(empty))

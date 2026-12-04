//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* Parsing the printed IR (`compiler/lidar/pretty`) back.

  The parser reads a program as `pretty-program` prints it. The type annotations of values and
  expressions that the printer omits are left unknown (`unknown-a`, `unknown-v`) for `annotate`.
  Imported datatypes and signatures are not printed, so the caller passes them.

  The printer only breaks lines between the alternatives of case-like forms and before nested
  expressions. The alternatives of a form start lines at the same column, which ends the
  alternatives of a form nested in the last one.

  A definition is read in the order it is printed, and its binders are collected by how they
  print. The binder of a destructuring of a variable z is z with the step of the form: the form
  prints the tag or index of the step, and the last part of the binder the constructor or field
  that the step names. The other binders are roots. Every other path is the binder that prints
  the same (`pretty` prints the binders of a definition differently), and a name that no binder
  prints is a global.

  Upstream uses Parsec over the tokens. Here the parser is the `ir-parse` effect, whose handler
  holds the position and the user state, and `ir-fail`. Choice is Parsec's: an alternative that
  fails after consuming tokens fails the choice, unless it is wrapped in `ptry`. Error messages
  are not Parsec's.
*/
module compiler/lidar/parse

import std/core/undiv
import std/core/unsafe
import std/core/vector
import std/num/float64
import std/data/map
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/pretty
import compiler/lidar/traversal
import compiler/lidar/types

// the annotations that the printer omits, until `annotate` fills them in
pub val unknown-a: atype = ACon(new-hidden-name("unknown"), [])

pub val unknown-v: vtype = VPtr(unknown-a)

//--------------------------------------------------------------------------
// Tokens
//--------------------------------------------------------------------------

// a name (whether it is in backquotes) with the parts of a path after it, or another token
type tok
  TName(escaped: bool, name: string, parts: list<string>)
  TInt(i: int)
  TRawInt(i: int, rp: string)   // an integer with a raw type suffix, `12_int32`
  TFloat(f: float64)
  TChar(c: char)
  TString(s: string)
  TSym(s: string)

fun tok/show(t: tok): string
  match t
    TName(_, n, ps) -> Cons(n, ps).join(".")
    TInt(i) -> i.show
    TRawInt(i, r) -> i.show ++ "_" ++ r
    TFloat(d) -> unsafe-total { d.hs-show-double }
    TChar(c) -> c.hs-show-char
    TString(s) -> s.hs-show-string
    TSym(s) -> s

fun is-sym(t: tok, s: string): bool
  match t
    TSym(s') -> s == s'
    _ -> False

// a token, its position, and whether it starts its line
struct token
  line: int
  col: int
  first: bool
  tok: tok

fun is-name-start(c: char): bool
  c.is-alpha || c == '_' || c == '@'

fun is-name-char(c: char): bool
  c.is-alpha-num || c == '_' || c == '@' || c == '\'' || c == '/' || c == '#' || c == '-'

fun lex-tokens(src: string): div either<string, vector<token>>
  fun go(line: int, col: int, first: bool, s: list<char>, acc: list<token>): div either<string, list<token>>
    match s
      Nil -> Right(acc.reverse)
      Cons('\n', rest) -> go(line + 1, 1, True, rest, acc)
      Cons(c, rest) | c.is-white -> go(line, col + 1, first, rest, acc)
      _ -> match lex-token(s)
        Just((t, n, rest)) -> go(line, col + n, False, rest, Cons(Token(line, col, first, t), acc))
        Nothing -> Left("line " ++ line.show ++ ", column " ++ col.show ++ ": unexpected " ++ s.take(10).string.hs-show-string)
  match go(1, 1, True, src.list, [])
    Left(msg) -> Left(msg)
    Right(ts) -> Right(ts.vector)

fun starts(s: list<char>, p: string): maybe<list<char>>
  fun go(xs: list<char>, ps: list<char>): maybe<list<char>>
    match ps
      Nil -> Just(xs)
      Cons(p', pr) -> match xs
        Cons(x, xr) | x == p' -> go(xr, pr)
        _ -> Nothing
  go(s, p.list)

// a token, its length and the rest of the input
fun lex-token(s: list<char>): div maybe<(tok, int, list<char>)>
  match s
    Cons('`', rest) ->
      val (n, after) = rest.span(fn(c) c != '`')
      match after
        Cons('`', rest') -> Just(with-parts(fn(ps) TName(True, n.string, ps), n.length + 2, rest'))
        _ -> Nothing
    Cons('-', Cons('>', rest)) -> Just((TSym("->"), 2, rest))
    Cons('~', Cons('>', rest)) -> Just((TSym("~>"), 2, rest))
    Cons('+', Cons('+', rest)) -> Just((TSym("++"), 2, rest))
    _ | starts(s, "box@").is-just -> Just((TSym("box@"), 4, s.drop(4)))   // names that start so are escaped
    Cons('-', rest) | starts(rest, "Infinity").is-just -> Just((TFloat(neginf), 9, rest.drop(8)))
    Cons('-', Cons(c, _)) | c.is-digit -> Just(lex-number(s))
    Cons(c, _) | c.is-digit -> Just(lex-number(s))
    Cons('\'', rest) -> match read-hs-char(rest, True)
      Just((ch, n, Cons('\'', rest'))) -> Just((TChar(ch), n + 2, rest'))
      _ -> Nothing
    Cons('"', rest) -> match read-hs-string(rest, [], 1)
      Just((str, n, rest')) -> Just((TString(str), n, rest'))
      Nothing -> Nothing
    Cons(c, _) | c.is-name-start ->
      val (n, rest) = lex-name(s)
      Just(with-parts(fn(ps) TName(False, n, ps), n.count, rest))
    Cons(c, rest) | "()[]<>,;:=*+!^\\.?".list.any(fn(d) d == c) -> Just((TSym(c.string), 1, rest))
    _ -> Nothing

// the ASCII control characters by name, longest first, as Haskell's `reads` matches them
val ascii-escapes: list<(string, int)>
  = [("NUL",0),("SOH",1),("STX",2),("ETX",3),("EOT",4),("ENQ",5),("ACK",6),("BEL",7),("DLE",16),("DC1",17),
     ("DC2",18),("DC3",19),("DC4",20),("NAK",21),("SYN",22),("ETB",23),("CAN",24),("SUB",26),("ESC",27),("DEL",127),
     ("BS",8),("HT",9),("LF",10),("VT",11),("FF",12),("CR",13),("SO",14),("SI",15),("EM",25),("FS",28),("GS",29),
     ("RS",30),("US",31),("SP",32)]

// One character of a Haskell character or string literal, as `show` prints it: the character
// (`Nothing` for the empty escape `\&`, which only strings have), the characters read, and the rest.
fun read-hs-escape(s: list<char>, in-char: bool): div maybe<(maybe<char>, int, list<char>)>
  match s
    Cons('\\', rest) -> match rest
      Cons('&', r) | !in-char -> Just((Nothing, 2, r))
      Cons('^', Cons(c, r)) -> Just((Just((c.int - 64).char), 3, r))
      Cons(c, _) | c.is-digit ->
        val (ds, r) = rest.span(is-digit)
        Just((Just(ds.string.parse-int.default(0).char), 1 + ds.length, r))
      Cons(c, r) | "abfnrtv\\\"'".list.any(fn(d) d == c) ->
        val ch = match c
                   'a' -> 7.char
                   'b' -> 8.char
                   'f' -> 12.char
                   'n' -> '\n'
                   'r' -> '\r'
                   't' -> '\t'
                   'v' -> 11.char
                   _ -> c
        Just((Just(ch), 2, r))
      _ -> match ascii-escapes.find-maybe(fn((nm, code)) starts(rest, nm).map(fn(r) (nm, code, r)))
        Just((nm, code, r)) -> Just((Just(code.char), 1 + nm.count, r))
        Nothing -> Nothing
    Cons(c, r) -> Just((Just(c), 1, r))
    Nil -> Nothing

fun read-hs-char(s: list<char>, in-char: bool): div maybe<(char, int, list<char>)>
  match read-hs-escape(s, in-char)
    Just((Just(c), n, r)) -> Just((c, n, r))
    _ -> Nothing

// the rest of a string literal after its opening quote: the string, the characters read (with
// both quotes) and the rest
fun read-hs-string(s: list<char>, acc: list<char>, n: int): div maybe<(string, int, list<char>)>
  match s
    Cons('"', r) -> Just((acc.reverse.string, n + 1, r))
    _ -> match read-hs-escape(s, False)
      Just((mc, k, r)) -> read-hs-string(r, match mc { Just(c) -> Cons(c, acc); Nothing -> acc }, n + k)
      Nothing -> Nothing

// the parts of a path after a name
fun with-parts(mk: (list<string>) -> tok, n: int, s: list<char>): div (tok, int, list<char>)
  fun lex-part(r: list<char>): div (string, list<char>)
    match r
      Cons('(', r1) ->
        val (op, r2) = r1.span(fn(c) c != ')')
        match r2
          Cons(')', r3) -> ("(" ++ op.string ++ ")", r3)
          _ -> lex-name(r)
      _ -> lex-name(r)
  fun parts(r: list<char>): div (list<string>, int, list<char>)
    match r
      Cons('.', Cons(c, _)) | c.is-name-start || c.is-digit || c == '(' ->
        val (p, r') = lex-part(r.drop(1))
        val (ps, m, r'') = parts(r')
        (Cons(p, ps), 1 + p.count + m, r'')
      _ -> ([], 0, r)
  val (ps, m, rest) = parts(s)
  (mk(ps), n + m, rest)

fun lex-number(s: list<char>): (tok, int, list<char>)
  val (sign, s1) = match s
                     Cons('-', r) -> ("-", r)
                     _ -> ("", s)
  val (ds, s2) = s1.span(is-digit)
  val (frac, s3) = match s2
                     Cons('.', Cons(c, r)) | c.is-digit -> { val (f, r') = Cons(c, r).span(is-digit); ("." ++ f.string, r') }
                     _ -> ("", s2)
  val (ex, rest) = match s3
                     Cons('e', r) ->
                       val (sg, r1) = match r { Cons('-', r') -> ("-", r'); _ -> ("", r) }
                       val (es, r2) = r1.span(is-digit)
                       if es.is-nil then ("", s3) else ("e" ++ sg ++ es.string, r2)
                     _ -> ("", s3)
  val txt = sign ++ ds.string ++ frac ++ ex
  val suffix = match rest
                 Cons('_', r) | frac.is-empty && ex.is-empty -> r.span(fn(c) c.is-alpha-num || c == '_')
                 _ -> ([], rest)
  match suffix
    (rp as Cons, r') -> (TRawInt(txt.parse-int.default(0), rp.string), txt.count + 1 + rp.length, r')
    _ -> (if frac.is-empty && ex.is-empty then TInt(txt.parse-int.default(0)) else TFloat(txt.parse-float64.default(0.0)), txt.count, rest)

// a name, with an operator after its qualifier in parentheses (`std/core/types/(++)`)
fun lex-name(s: list<char>): (string, list<char>)
  fun go(cs: list<char>, acc: list<char>): (list<char>, list<char>)
    match cs
      Cons(c, rest) | c.is-name-char && !(c == '-' && rest.take(1) == ['>']) -> go(rest, Cons(c, acc))
      _ -> (acc.reverse, cs)
  val (n, r) = go(s, [])
  match r
    Cons('(', r1) | n.last == Just('/') ->
      val (op, r2) = r1.span(fn(c) c != ')')
      match r2
        Cons(')', r3) -> (n.string ++ "(" ++ op.string ++ ")", r3)
        _ -> (n.string, r)
    _ -> (n.string, r)

//--------------------------------------------------------------------------
// The parser
//--------------------------------------------------------------------------

// a path as it prints: its root and the other parts
alias raw-path = (string, list<string>)

fun raw-key((r, ps): raw-path): string
  Cons(r, ps).join("\u0001")

// a constructor, whether it is of a datatype of the module, and how its fields print
struct con-info
  con-name: name
  is-local: bool
  fields: list<string>

// the constructors by how they print, those of the module first, and the binders of the
// current definition by how they print (`Nothing` if several print the same)
struct pstate
  cons: map<string, list<con-info>>
  binders: map<string, maybe<path>>

// the tokens, the position in them and the user state
effect ir-parse
  fun peek-tok(): maybe<token>
  fun get-pos(): int
  fun set-pos(i: int): ()
  fun get-state(): pstate
  fun put-state(st: pstate): ()

effect ir-fail
  final ctl ir-fail(msg: string): a

alias pe = <ir-parse,ir-fail,div>

fun modify-state(f: (pstate) -> pstate): pe ()
  put-state(f(get-state()))

fun attempt(p: () -> pe a): <ir-parse,div> either<string, a>
  with final ctl ir-fail(msg) Left(msg)
  Right(p())

// Parsec's `<|>`: the second alternative only if the first failed without consuming tokens
fun alt(p1: () -> pe a, p2: () -> pe a): pe a
  val start = get-pos()
  val st = get-state()
  match attempt(p1)
    Right(x) -> x
    Left(msg) -> if get-pos() != start then ir-fail(msg) else { put-state(st); p2() }

fun choice(ps: list<() -> pe a>): pe a
  match ps
    Nil -> ir-fail("no alternative")
    [p] -> p()
    Cons(p, rest) -> alt(p, fn() choice(rest))

// a failure of `p` consumes no tokens
fun ptry(p: () -> pe a): pe a
  val start = get-pos()
  val st = get-state()
  match attempt(p)
    Right(x) -> x
    Left(msg) -> { set-pos(start); put-state(st); ir-fail(msg) }

fun look-ahead(p: () -> pe a): pe a
  val start = get-pos()
  val st = get-state()
  val x = p()
  set-pos(start)
  put-state(st)
  x

fun option(def: a, p: () -> pe a): pe a
  alt(p, fn() def)

fun option-maybe(p: () -> pe a): pe maybe<a>
  alt(fn() Just(p()), fn() Nothing)

fun many(p: () -> pe a): pe list<a>
  match option-maybe(p)
    Just(x) -> Cons(x, many(p))
    Nothing -> []

fun many1(p: () -> pe a): pe list<a>
  val x = p()
  Cons(x, many(p))

fun sep-by1(p: () -> pe a, sep: () -> pe ()): pe list<a>
  val x = p()
  Cons(x, many(fn() { sep(); p() }))

fun sep-by(p: () -> pe a, sep: () -> pe ()): pe list<a>
  option([], fn() sep-by1(p, sep))

fun parser-zero(): pe a
  ir-fail("")

fun eof(): pe ()
  match peek-tok()
    Nothing -> ()
    Just(t) -> ir-fail("unexpected " ++ t.tok.show ++ ", expecting end of input")

fun satisfy-tok(f: (token) -> pe maybe<a>, what: string): pe a
  match peek-tok()
    Just(t) -> match f(t)
      Just(x) -> { set-pos(get-pos() + 1); x }
      Nothing -> ir-fail("line " ++ t.line.show ++ ", column " ++ t.col.show ++ ": unexpected " ++ t.tok.show ++ ", expecting " ++ what)
    Nothing -> ir-fail("unexpected end of input, expecting " ++ what)

fun token-p(f: (tok) -> pe maybe<a>, what: string): pe a
  satisfy-tok(fn(t) f(t.tok), what)

fun sym(s: string): pe ()
  token-p(fn(t) if t.is-sym(s) then Just(()) else Nothing, s.hs-show-string)

fun kw(s: string): pe ()
  token-p(fn(t) match t { TName(False, n, Nil) | n == s -> Just(()); _ -> Nothing }, s)

fun parens-p(p: () -> pe a): pe a
  sym("(")
  val x = p()
  sym(")")
  x

fun brackets-p(p: () -> pe a): pe a
  sym("[")
  val x = p()
  sym("]")
  x

fun angles-p(p: () -> pe a): pe a
  sym("<")
  val x = p()
  sym(">")
  x

fun comma-sep(p: () -> pe a): pe list<a>
  sep-by(p, fn() sym(","))

// a name that is not a keyword
fun name-p(): pe string
  token-p(fn(t) match t { TName(True, n, Nil) -> Just(n); TName(False, n, Nil) | !n.reserved -> Just(n); _ -> Nothing }, "name")

fun path-p(): pe raw-path
  token-p(fn(t) match t { TName(e, n, ps) | e || !n.reserved -> Just((n, ps)); _ -> Nothing }, "path")

// the label of a component of a type, which is not escaped
fun label-p(): pe string
  token-p(fn(t) match t { TName(_, n, Nil) -> Just(n); _ -> Nothing }, "label")

// a keyword with a number (`inj1`, `reuse16`, `v3`)
fun numbered(p: string): pe int
  fun num(t: tok): maybe<int>
    match t
      TName(False, n, Nil) -> match n.starts-with(p)
        Just(rest) | !rest.is-empty && rest.string.list.all(is-digit) -> rest.string.parse-int
        _ -> Nothing
      _ -> Nothing
  token-p(num, p ++ "<n>")

fun int-p(): pe int
  token-p(fn(t) match t { TInt(i) -> Just(i); _ -> Nothing }, "number")

fun dup-count-p(): pe int
  token-p(fn(t) match t { TInt(i) | 0 < i -> Just(i); _ -> Nothing }, "positive dup count")

fun raw-names(): list<(string, raw-type)>
  all-raws.map(fn(r) (r.raw-name, r))

fun lookup-raw(n: string): maybe<raw-type>
  raw-names().find-maybe(fn((m, r)) if m == n then Just(r) else Nothing)

// an immediate
fun lit-p(): pe lit
  fun lit(t: tok): maybe<lit>
    match t
      TInt(i) | i.is-small-int -> Just(LitSmallInt(i))
      TRawInt(i, r) -> match lookup-raw(r) { Just(RInt(it)) -> Just(LitInt(it, i)); _ -> Nothing }
      TFloat(d) -> Just(LitFloat(d))
      TChar(c) -> Just(LitChar(c))
      TName(False, "NaN", Nil) -> Just(LitFloat(nan))
      TName(False, "Infinity", Nil) -> Just(LitFloat(posinf))
      _ -> Nothing
  token-p(lit, "literal")

fun constant-p(): pe constant
  token-p(fn(t) match t { TInt(i) -> Just(ConstInt(i)); TString(s) -> Just(ConstString(s)); _ -> Nothing }, "constant")

// a literal value: an immediate, or a pointer to a constant, printed as the bare constant
// (`pretty-val`)
fun lit-val-p(): pe vval
  alt(fn() ptry(fn() Lit(lit-p())), fn() const-val(constant-p()))

fun mode-p(): pe mode
  option(Owned, fn() alt(fn() { sym("!"); Unique }, fn() { sym("^"); Borrowed }))

// the alternatives of a case-like form, which start lines at the same column
fun alternatives(p: () -> pe a): pe list<a>
  val t = look-ahead(fn() satisfy-tok(fn(t) Just(t), "token"))
  val column = t.col
  fun at-column(): pe ()
    val t' = look-ahead(fn() satisfy-tok(fn(t1) Just(t1), "token"))
    if t'.first && t'.col == column then () else parser-zero()
  many1(fn() { at-column(); p() })

//--------------------------------------------------------------------------
// Names and paths
//--------------------------------------------------------------------------

// Global names are qualified by their module.
fun global-name(s: string): pe name
  read-name(s)

// `read-qualified-name` raises on a malformed name, which is a parse error here
fun read-name(s: string): pe name
  val r = try { s.read-qualified-name }
  match r
    Ok(n) -> n
    Error(e) -> ir-fail("name " ++ s ++ ": " ++ e.message)

// Local names have no module, but may have a local qualifier (`@implicit/(==)`), which prints
// like a module.
fun local-name(s: string): pe name
  val n = read-name(s)
  if n.nameLocalQual.is-empty then new-locally-qualified("", n.nameModule, n.nameStem) else n

// The constructor that prints so: one of a datatype of the module if there is one. Where
// several remain, any one will do if their fields print the same (as for the indirections of
// lazy datatypes), as constructors compare by tag.
fun con-name(cons: map<string, list<con-info>>, c: string): pe name
  val candidates = cons.lookup(c).default([])
  fun pick(ks: list<con-info>): pe name
    match ks
      Cons(k, rest) | rest.all(fn(r) r.fields == k.fields) -> k.con-name
      _ -> label-name(c)
  match candidates.filter(fn(k) k.is-local)
    Nil -> pick(candidates)
    locals -> pick(locals)

// the name of a constructor or field as it prints, which may be an operator in parentheses
fun label-name(s: string): pe name
  read-name(s)

fun show-raw((r, ps): raw-path): string
  Cons(r, ps).join(".")

fun bind(rp: raw-path, x: path): pe path
  modify-state fn(st)
    val k = rp.raw-key
    val v = match st.binders.lookup(k)
              Nothing -> Just(x)
              Just(old) -> if old == Just(x) then old else Nothing
    st(binders = st.binders.set(k, v))
  x

fun root-binder(rp: raw-path): pe path
  val (r, ps) = rp
  if ps.is-nil then bind(rp, root(local-name(r)))
  else ir-fail("a binder with steps where a root is expected: " ++ rp.show-raw)

// the binder of a destructuring of a value: a root, or a child of a variable with the step for
// the last part of the binder
fun child-binder(v: vval, step: (string) -> pe step, rp: raw-path): pe path
  val (_, ps) = rp
  match (v, ps.last)
    (_, Nothing) -> root-binder(rp)
    (Var(z), Just(p)) -> bind(rp, child(z, step(p)))
    _ -> ir-fail("a binder with steps of a value that is not a variable: " ++ rp.show-raw)

type path-use
  Local(path: path)
  Global(name: name)

fun use-p(rp: raw-path): pe path-use
  val (r, ps) = rp
  match get-state().binders.lookup(rp.raw-key)
    Just(Just(x)) -> Local(x)
    Just(Nothing) -> ir-fail("ambiguous path " ++ rp.show-raw)
    Nothing -> if ps.is-nil then Global(global-name(r)) else ir-fail("unknown path " ++ rp.show-raw)

fun local-p(): pe path
  val rp = path-p()
  match use-p(rp)
    Local(x) -> x
    Global -> ir-fail("unbound variable " ++ rp.show-raw)

fun value-of(rp: raw-path): pe vval
  match use-p(rp)
    Local(x) -> Var(x)
    Global(n) -> global-value(n)

// a global is read by `let glob`, not used as a value
fun global-value(n: name): pe a
  ir-fail("global " ++ n.show ++ " used as a value")

//--------------------------------------------------------------------------
// Types
//--------------------------------------------------------------------------

// a type variable, which may be negative (`drop-value` in `passes/common` binds fresh
// existentials below the others, and they print as `v-1`)
fun tvar-p(): pe tvar
  fun digits(ds: list<char>): maybe<int>
    if !ds.is-nil && ds.all(is-digit) then ds.string.parse-int else Nothing
  fun tv(t: tok): maybe<int>
    match t
      TName(False, n, Nil) -> match n.list
        Cons('v', Cons('-', ns)) -> digits(ns).map(fn(i) 0 - i)
        Cons('v', ds) -> digits(ds)
        _ -> Nothing
      _ -> Nothing
  token-p(tv, "type variable")

fun ty-params-p(): pe list<tvar>
  option([], fn() angles-p(fn() sep-by1(tvar-p, fn() sym(","))))

fun ty-args-p(): pe list<atype>
  brackets-p(fn() comma-sep(a-p))

fun a-p(): pe atype
  as-a(ty-p())

fun v-p(): pe vtype
  as-v(ty-p())

fun as-a(t: ty): pe atype
  match t
    A(a) -> a
    V(v) -> ir-fail("expecting a boxed type instead of " ++ v.ppr)

fun as-v(t: ty): pe vtype
  match t
    V(v) -> v
    A(a) -> ir-fail("expecting an unboxed type instead of " ++ a.ppr)

// Boxed and unboxed types share parts of their syntax, so they are parsed together.
fun ty-p(): pe ty
  fun nullable(t: ty): pe ty
    alt(fn() { sym("?"); nullable(V(or-null(as-v(t)))) }, fn() t)
  choice([
    fn() { kw("forall"); val vs = many1(tvar-p); sym("."); A(AForall(vs, a-p())) },
    fn()
      val t = base-ty-p()
      val t' = alt(fn() { sym("*"); V(VPtr(as-a(t))) }, fn() t)
      nullable(t')
  ])

fun base-ty-p(): pe ty
  choice([
    fn() { kw("Box"); A(ABox(parens-p(v-p))) },
    fn() { kw("Scalar"); A(AScalar(parens-p(raw-p))) },
    fn() { token-p(fn(t) match t { TInt(1) -> Just(()); _ -> Nothing }, "1"); A(AUnit) },
    fn() { kw("I"); V(VUnit) },
    fn() { kw("KCtx"); V(VToken) },
    fn() V(VRaw(raw-p())),
    fn() {
      val (f, n) = alt(fn() { kw("reuse"); sym("!"); val n = int-p(); (Full, n) }, fn() (MaybeEmpty, numbered("reuse")))
      V(VReuse(f, n, option-maybe(contents-p)))
    },
    fn() {
      kw("ctx")
      val f = option(MaybeEmpty, fn() { sym("+"); Full })
      sym("<")
      val a = a-p()
      sym(",")
      val b = a-p()
      sym(">")
      V(VCtx(f, a, b))
    },
    fn() { val n = numbered("cell"); V(VCell(n, angles-p(a-p))) },
    fn() {
      val v = tvar-p()
      match option-maybe(fn() angles-p(fn() comma-sep(a-p)))
        Just(ts) -> A(AApp(v, ts))
        Nothing -> A(AVar(v))
    },
    fn() { kw("any"); A(AAny) },
    fn() { kw("int"); A(APrim(PInt)) },
    fn() { kw("string"); A(APrim(PString)) },
    fn() {
      val n = name-p()
      val ts = option([], fn() angles-p(fn() comma-sep(a-p)))
      A(ACon(global-name(n), ts))
    },
    fn() { sym("("); paren-ty-p() }
  ])

fun raw-p(): pe raw-type
  token-p(fn(t) match t { TName(False, n, Nil) -> lookup-raw(n); _ -> Nothing }, "rp type")

fun contents-p(): pe contents
  brackets-p fn()
    val k = alt(fn() { kw("_"); Nothing }, fn() Just(int-p()))
    sym(";")
    val v = alt(fn() { kw("_"); Nothing }, fn() Just(val-p()))
    sym(":")
    Contents(k, v, v-p())

// after an opening parenthesis: an existential, a type function, a sum, a lazy sum, the
// parameters of a function, a sum or product of unboxed types, or a type in parentheses
fun paren-ty-p(): pe ty
  fun sum-alt(): pe (int, atype)
    val i = ptry(fn() { val i = int-p(); sym(":"); i })
    (i, a-p())
  fun opt-label(): pe maybe<string>
    option-maybe(fn() ptry(fn() { val l = label-p(); sym(":"); l }))
  fun component(): pe (maybe<string>, ty)
    val l = opt-label()
    (l, ty-p())
  fun op-p(): pe string
    ptry fn()
      sym("(")
      val op = alt(fn() { sym("+"); "+" }, fn() { kw("x"); "x" })
      sym(")")
      op
  fun fun-tail(ps: list<(mode, ty)>): pe ty
    sym("->")
    val r = v-p()
    val ps' = ps.map(fn((m, t)) (m, as-v(t)))
    A(AFun(ps', r))
  fun components(m: mode, l: maybe<string>, t: ty): pe ty
    choice([
      fn() {
        val op = op-p()
        val rest = alt(fn() { sym(")"); [] }, fn() { val c = component(); val cs = many(fn() { op-p(); component() }); sym(")"); Cons(c, cs) })
        val ts = Cons((l, t), rest).map(fn((l', s)) (l', as-v(s)))
        if op == "+" then V(VSum(ts.map-indexed(fn(i, (l', s)) (match l' { Just(x) -> SumCon(label-name(x)); Nothing -> tag-con(i) }, s))))
        else V(VProd(ts.map-indexed(fn(i, (l', s)) (match l' { Just(x) -> Field(label-name(x)); Nothing -> pos-field(i) }, s))))
      },
      fn() { sym("~>"); val s = a-p(); sym(")"); val a = as-a(t); A(ALazy(a, s)) },
      fn() {
        sym(",")
        val ps = sep-by1(fn() { val m' = mode-p(); (m', ty-p()) }, fn() sym(","))
        sym(")")
        fun-tail(Cons((m, t), ps))
      },
      fn() { sym(")"); alt(fn() fun-tail([(m, t)]), fn() A(as-a(t))) }
    ])
  choice([
    fn() { kw("exists"); val vs = many1(tvar-p); sym("."); val b = v-p(); sym(")"); V(VExists(vs, b)) },
    fn() { sym("\\"); val vs = many1(tvar-p); sym("."); val b = a-p(); sym(")"); A(ALam(vs, b)) },
    fn() { sym(")"); fun-tail([]) },
    fn() { val ts = sep-by1(sum-alt, fn() sym("+")); sym(")"); A(ASum(ts)) },
    fn() { val m = mode-p(); val l = opt-label(); val t = ty-p(); components(m, l, t) }
  ])

//--------------------------------------------------------------------------
// Values
//--------------------------------------------------------------------------

fun val-p(): pe vval
  choice([
    fn() { val i = numbered("inj"); Inj(i, unknown-v, atom-val-p()) },
    fn() { kw("ptr"); Ptr(unknown-a, atom-a-val-p()) },
    fn() { kw("pack"); val ts = ty-args-p(); Pack(unknown-v, ts, atom-val-p()) },
    fn() { kw("up"); Up(atom-val-p()) },
    fn() { kw("ctx"); Context(unknown-a, atom-val-p()) },
    fn() { kw("some"); Some(atom-val-p()) },
    atom-val-p
  ])

fun atom-val-p(): pe vval
  fun ty-apps(v: vval): pe vval
    alt(fn() { val ts = ptry(ty-args-p); ty-apps(TyApp(v, ts)) }, fn() v)
  ty-apps(base-val-p())

// a value without type applications after it
fun base-val-p(): pe vval
  choice([
    lit-val-p,
    fn() { kw("hole"); Hole },
    fn() { kw("null"); Null(unknown-v) },
    fn() { val n = numbered("no-reuse"); NoReuse(n, option-maybe(contents-p)) },
    fn() value-of(path-p()),
    fn()
      sym("(")
      alt(fn() { sym(")"); UnitV }, fn() {
        val v = val-p()
        alt(fn() { sym(")"); v }, fn() { sym(","); val vs = comma-sep(val-p); sym(")"); Tuple(Cons(v, vs)) })
      })
  ])

fun args-p(): pe list<vval>
  parens-p(fn() comma-sep(val-p))

fun atom-a-val-p(): pe aval
  alt(fn() Fun(global-name(name-p())),
      fn() { sym("("); alt(fn() { sym(")"); UnitA }, fn() { val a = a-val-p(); sym(")"); a }) })

fun a-val-p(): pe aval
  choice([
    fn() { val i = numbered("inj-a"); InjA(i, unknown-a, atom-a-val-p()) },
    fn() { kw("roll"); Roll(unknown-a, atom-a-val-p()) },
    fn() { kw("whnf"); InjLazy(Whnf, unknown-a, atom-a-val-p()) },
    fn() { kw("delay"); InjLazy(Delay, unknown-a, atom-a-val-p()) },
    fn() { kw("box"); Box(atom-val-p()) },
    fn() { kw("const"); Constant(constant-p()) },
    fn() { kw("scalar"); Scalar(atom-val-p()) },
    fn() { kw("fn"); val ps = params-p(); sym(":"); val r = v-p(); sym("->"); Lam(ps, r, expr-p()) },
    fn() { sym("box@"); val r = local-p(); BoxAt(r, atom-val-p()) },
    fn() {
      val c = global-name(name-p())
      alt(fn() { val ts = ty-args-p(); OpenCon(c, ts, args-p()) }, fn() Fun(c))
    },
    atom-a-val-p
  ])

// the parameters of a function, closure or join point, which are roots
fun params-p(): pe list<(path,mode,vtype)>
  parens-p fn()
    comma-sep fn()
      val m = mode-p()
      val rp = path-p()
      sym(":")
      val t = v-p()
      val x = root-binder(rp)
      (x, m, t)

//--------------------------------------------------------------------------
// Expressions
//--------------------------------------------------------------------------

fun expr-p(): pe vexpr
  choice([
    fn() { kw("ret"); Ret(atom-val-p()) },
    fn() { kw("let"); let-p() },
    fn() { kw("case"); case-p() },
    fn() { kw("split"); split-p() },
    fn() { kw("if-whnf"); if-whnf-p() },
    fn() { kw("is-null"); is-null-p() },
    fn() { kw("if-yielding"); if-yielding-p() },
    fn() {
      kw("dup")
      val n = option(1, fn() brackets-p(dup-count-p))
      val x = local-p()
      sym(";")
      Dup(n, x, expr-p())
    },
    fn() { kw("drop"); val x = local-p(); sym(";"); Drop(x, expr-p()) },
    fn() { kw("free"); val x = local-p(); sym(";"); Free(x, expr-p()) },
    fn() { kw("if-unique"); val x = local-p(); kw("then"); val e1 = expr-p(); kw("else"); IsUnique(x, e1, expr-p()) },
    fn() { kw("if-full"); val x = local-p(); kw("then"); val e1 = expr-p(); kw("else"); IfFull(x, e1, expr-p()) },
    fn() { kw("join"); join-p() },
    fn() {
      kw("jump")
      val j = local-name(name-p())
      val ts = option([], ty-args-p)
      Jump(j, ts, args-p())
    },
    fn() { kw("unreachable"); Unreachable(option-maybe(string-p), unknown-v) },
    fn() { kw("ctx-copy"); CtxCopy(atom-val-p()) },
    fn() {
      kw("cast-ev")
      val (u, t) = brackets-p(fn() { val u = v-p(); sym(","); (u, v-p()) })
      CastEv(u, t, expr-p())
    },
    fn() { kw("memoize"); memoize-p() },
    fn() { kw("gen"); val vs = many1(tvar-p); sym("."); Gen(vs, expr-p()) },
    fn() { kw("total"); val k = root-binder(path-p()); sym("."); Total(k, expr-p()) },
    head-p
  ])

// calls, applications, and plugging and appending contexts
fun head-p(): pe vexpr
  fun context-op(c: vval): pe vexpr
    alt(fn() Plug(c, brackets-p(val-p)), fn() { sym("++"); Append(c, atom-val-p()) })
  alt(fn() {
        val rp = path-p()
        choice([
          fn() {
            val vs = args-p()
            match use-p(rp)
              Local(f) -> App(f, vs)
              Global(f) -> Call(f, [], vs)
          },
          fn() {
            val ts = ptry(fn() { val ts = ty-args-p(); look-ahead(fn() sym("(")); ts })
            Call(global-name(rp.fst), ts, args-p())
          },
          fn() context-op(value-of(rp))
        ])
      },
      fn() context-op(base-val-p()))

fun let-p(): pe vexpr
  fun unscalar(): pe vexpr
    val rp = path-p()
    sym("=")
    val z = local-p()
    kw("in")
    val x = root-binder(rp)
    Unscalar(z, x, expr-p())
  fun destruct(form: (path, path, vexpr) -> vexpr, step: step): pe vexpr
    val rp = path-p()
    sym("=")
    val z = local-p()
    kw("in")
    val x = child-binder(Var(z), fn(_) step, rp)
    form(z, x, expr-p())
  fun take-block(): pe (raw-path, path)
    val rp = path-p()
    sym("=")
    val z = local-p()
    kw("in")
    (rp, z)
  fun typed(rp: raw-path): pe vexpr
    val t = v-p()
    sym("=")
    val x = root-binder(rp)
    val e1 = expr-p()
    kw("in")
    Let(x, t, e1, expr-p())
  // a path with the index of a field as its last part, or a value with an index after it
  fun indexed(): pe raw-path
    val rp = path-p()
    val (_, ps) = rp
    match ps.last
      Just(p) | p.list.all(is-digit) -> rp
      _ -> parser-zero()
  fun projected(): pe (vval, int)
    alt(fn() {
          val (r, ps) = ptry(indexed)
          val v = value-of((r, ps.init))
          (v, ps.last.default("0").parse-int.default(0))
        },
        fn() { val v = atom-val-p(); sym("."); (v, int-p()) })
  fun proj(rp: raw-path): pe vexpr
    val (v, i) = projected()
    kw("in")
    val x = child-binder(v, fn(f) SField(i, Field(label-name(f))), rp)
    Proj(v, i, x, expr-p())
  choice([
    fn() { kw("scalar"); unscalar() },
    fn() {
      kw("ptr")
      val rp = path-p()
      sym("=")
      val v = val-p()
      kw("in")
      val x = child-binder(v, fn(_) SDeref, rp)
      Deref(v, x, expr-p())
    },
    fn() {
      kw("cast")
      val b = brackets-p(a-p)
      val rp = path-p()
      sym("=")
      val v = val-p()
      kw("in")
      val x = child-binder(v, fn(_) SCast, rp)
      LetCast(v, b, x, expr-p())
    },
    fn() {
      kw("glob")
      val rp = path-p()
      sym("=")
      val g = global-name(name-p())
      val ts = option([], ty-args-p)
      kw("in")
      val x = root-binder(rp)
      LetGlob(x, g, ts, expr-p())
    },
    fn() { kw("roll"); destruct(Unroll, SRoll) },
    fn() { kw("box"); destruct(Unbox, SContents) },
    fn() {
      kw("pack")
      val vs = brackets-p(fn() comma-sep(tvar-p))
      val rp = path-p()
      sym("=")
      val v = val-p()
      kw("in")
      val x = child-binder(v, fn(_) SPack, rp)
      Unpack(v, vs, x, expr-p())
    },
    fn() { kw("@"); val (rp, z) = take-block(); bind(rp, child(z, SCredit)); UnboxRu(z, expr-p()) },
    fn() { kw("@copy"); val (rp, z) = take-block(); val r = root-binder(rp); CopyRu(z, r, expr-p()) },
    fn() { kw("@alloc"); val (rp, z) = take-block(); val r = root-binder(rp); AllocRu(z, r, expr-p()) },
    fn() { kw("lock"); val (rp, z) = take-block(); bind(rp, child(z, SCredit)); Lock(z, expr-p()) },
    fn()
      val rp = path-p()
      alt(fn() { sym(":"); typed(rp) }, fn() { sym("="); proj(rp) })
  ])

// the alternatives of the forms printed as `case`
type alt
  AltV(index: int, x: path, body: vexpr)
  AltA(index: int, x: path, body: vexpr)
  AltRest(x: maybe<path>, body: vexpr)
  AltLit(lit: lit, body: vexpr)
  AltOpen(cname: name, xs: list<path>, body: vexpr)

fun case-p(): pe vexpr
  val v = val-p()
  kw("of")
  val cons = get-state().cons
  val as1 = alternatives(fn() alt-p(cons, v))
  case-of(v, as1)

fun alt-p(cons: map<string, list<con-info>>, v: vval): pe alt
  // the fields of the product `v.C`, or `v.C` itself if there is one (`open-steps`)
  fun open-binders(c: name, raws: list<raw-path>): pe list<path>
    match raws
      [rp] -> [child-binder(v, fn(_) SOpen(c), rp)]
      _ -> raws.map-indexed fn(i, rp)
             val (_, ps) = rp
             match (v, ps.last)
               (Var(z), Just(p)) -> bind(rp, child(child(z, SOpen(c)), SField(i, Field(label-name(p)))))
               _ -> root-binder(rp)
  choice([
    fn() {
      val i = numbered("inj-a")
      val rp = path-p()
      sym("->")
      val x = child-binder(v, fn(c) SInjA(i, SumCon(con-name(cons, c))), rp)
      AltA(i, x, expr-p())
    },
    fn() {
      val i = numbered("inj")
      val rp = path-p()
      sym("->")
      val x = child-binder(v, fn(c) SInjV(i, SumCon(label-name(c))), rp)
      AltV(i, x, expr-p())
    },
    fn() {
      kw("_")
      alt(fn() { sym("->"); AltRest(Nothing, expr-p()) },
          fn() { val rp = path-p(); sym("->"); val x = child-binder(v, fn(_) SRest, rp); AltRest(Just(x), expr-p()) })
    },
    fn() { val l = lit-p(); sym("->"); AltLit(l, expr-p()) },
    fn()
      val c = global-name(name-p())
      val raws = parens-p(fn() comma-sep(path-p))
      sym("->")
      val xs = open-binders(c, raws)
      AltOpen(c, xs, expr-p())
  ])

fun all-just(xs: list<maybe<a>>): maybe<list<a>>
  match xs
    Nil -> Just([])
    Cons(Just(x), rest) -> all-just(rest).map(fn(ys) Cons(x, ys))
    Cons(Nothing, _) -> Nothing

fun case-of(v: vval, as1: list<alt>): pe vexpr
  fun scrut(): pe path
    match v
      Var(z) -> z
      _ -> ir-fail("a case on a value that is not a variable: " ++ v.ppr)
  fun alt-v(a: alt): maybe<(int,path,vexpr)>
    match a { AltV(i, x, e) -> Just((i, x, e)); _ -> Nothing }
  fun alt-a(a: alt): maybe<(int,path,vexpr)>
    match a { AltA(i, x, e) -> Just((i, x, e)); _ -> Nothing }
  fun alt-lit(a: alt): maybe<(lit,vexpr)>
    match a { AltLit(l, e) -> Just((l, e)); _ -> Nothing }
  fun alt-open(a: alt): maybe<(name,list<path>,vexpr)>
    match a { AltOpen(c, xs, e) -> Just((c, xs, e)); _ -> Nothing }
  val init = as1.init
  val last = as1.last
  match all-just(as1.map(alt-v))
    Just(alts) -> CaseV(v, alts)
    Nothing -> match all-just(as1.map(alt-a))
      Just(alts) -> CaseA(scrut(), alts, Nothing)
      Nothing -> match (all-just(init.map(alt-a)), last)
        (Just(alts), Just(AltRest(Just(x), e))) -> CaseA(scrut(), alts, Just((x, e)))
        _ -> match (all-just(init.map(alt-lit)), last)
          (Just(alts), Just(AltRest(Nothing, e))) -> CaseLit(v, alts, e)
          _ -> match (all-just(init.map(alt-open)), last)
            (Just(alts), Just(AltRest(Nothing, e))) -> CaseOpen(scrut(), alts, e)
            _ -> ir-fail("inconsistent alternatives")

// a side of `split` or `if-whnf`
fun side-p(z: path, step: step): pe (path, vexpr)
  val rp = path-p()
  sym("->")
  val x = child-binder(Var(z), fn(_) step, rp)
  (x, expr-p())

fun split-p(): pe vexpr
  val z = local-p()
  kw("at")
  val k = int-p()
  kw("of")
  val lo = side-p(z, SLo)
  SplitA(z, k, lo, side-p(z, SHi))

fun is-null-p(): pe vexpr
  val v = val-p()
  kw("of")
  kw("null")
  sym("->")
  val n = expr-p()
  val rp = path-p()
  sym("->")
  val x = child-binder(v, fn(_) SSome, rp)
  IsNull(v, n, (x, expr-p()))

fun if-yielding-p(): pe vexpr
  val v = val-p()
  kw("of")
  kw("yield")
  val k3 = root-binder(path-p())
  sym("->")
  val e3 = expr-p()
  val k2 = root-binder(path-p())
  sym("->")
  val e2 = expr-p()
  IfYielding(v, (k3, e3), (k2, e2))

fun if-whnf-p(): pe vexpr
  val z = local-p()
  kw("of")
  kw("whnf")
  val w = side-p(z, SWhnf)
  kw("delay")
  IfWhnf(z, w, side-p(z, SDelay))

fun join-p(): pe vexpr
  fun join-head(): pe (name, list<tvar>, list<(path,mode,vtype)>)
    val j = local-name(name-p())
    val tvs = ty-params-p()
    (j, tvs, params-p())
  fun def-p(j: name, tvs: list<tvar>, ps: list<(path,mode,vtype)>): pe join-def
    sym("=")
    JoinDef(j, tvs, ps, expr-p())
  val r = option(False, fn() { kw("rec"); True })
  if r then
    val (j, tvs, ps) = join-head()
    sym(":")
    val t = v-p()
    val d = def-p(j, tvs, ps)
    val ds = many(fn() { kw("and"); val (k, ks, qs) = join-head(); def-p(k, ks, qs) })
    kw("in")
    JoinRec(t, Cons(d, ds), expr-p())
  else
    val (j, tvs, ps) = join-head()
    sym("=")
    val e1 = expr-p()
    kw("in")
    Join(j, tvs, ps, e1, expr-p())

fun memoize-p(): pe vexpr
  val c = atom-val-p()
  sym("(")
  val d = alt(fn() { kw("whnf"); Whnf }, fn() { kw("delay"); Delay })
  sym("(")
  val k = numbered("inj")
  val v = atom-val-p()
  sym(")")
  sym(")")
  Memoize(c, d, k, v)

//--------------------------------------------------------------------------
// Programs
//--------------------------------------------------------------------------

type item
  IType(tdef: type-def)
  ISig(name: name, sig: sig)
  IExtern(name: name, ext: extern-def)
  IForeign(kind: string, code: string)
  IDef(fip: fip, def: def)

// (of a reference datatype, as `pretty`'s `fields-of`)
fun cons-of(is-local: bool, d: type-def, cons: map<string, list<con-info>>): map<string, list<con-info>>
  match d.body
    BodyRef ->
      fun add(m: map<string, list<con-info>>, l: con-label): map<string, list<con-info>>
        val k = SumCon(l.con-name).show
        m.set(k, m.lookup(k).default([]) ++ [ConInfo(l.con-name, is-local, l.fields.map(show))])
      d.labels.foldl(cons, add)
    _ -> cons

// Parses a program, given the imported datatypes, signatures and externals. Its datatypes,
// signatures and externals include them.
pub fun parse-program(types: type-defs, sigs: sigs, externs: externs, src: string): div either<string, program>
  match lex-tokens(src)
    Left(msg) -> Left(msg)
    Right(toks) ->
      val st0 = Pstate(types.values.foldl(map/empty(), fn(m, d) cons-of(False, d, m)), map/empty())
      match run-parser(program-p, st0, toks)
        Left(msg) -> Left(msg)
        Right((m, items)) ->
          val defs = items.flatmap(fn(it) match it { IDef(_, d) -> [d]; _ -> [] })
          fun code(k: string): list<string>
            items.flatmap(fn(it) match it { IForeign(k', c) | k' == k -> [c]; _ -> [] })
          Right(Program(m,
            map/from-list(items.flatmap(fn(it) match it { IType(d) -> [(d.name, d)]; _ -> [] })).union(types),
            unions([map/from-list(items.flatmap(fn(it) match it { ISig(n, s) -> [(n, s)]; _ -> [] })),
                    map/from-list(items.flatmap(fn(it) match it { IDef(fip, d) -> [(d.name, sig-of(fip, d))]; _ -> [] })),
                    sigs]),
            map/from-list(items.flatmap(fn(it) match it { IExtern(n, x) -> [(n, x)]; _ -> [] })).union(externs),
            Foreign(code("header"), code("end"), code("source")),
            defs))

fun run-parser(p: () -> pe a, st0: pstate, toks: vector<token>): div either<string, a>
  var pos := 0
  var st := st0
  with handler
    fun peek-tok() toks.at(pos)
    fun get-pos() pos
    fun set-pos(i) pos := i
    fun get-state() st
    fun put-state(s) st := s
  attempt(p)

fun sig-of(fip: fip, d: def): sig
  match d
    DefFun(_, tvs, ps, q, r) -> SigFun(tvs, ps.map(fn((_, m, t)) (m, t)), q, r, fip)
    DefVal(_, tvs, _, t) -> SigVal(tvs, t)

fun program-p(): pe (name, list<item>)
  kw("module")
  val m = new-module-name(name-p())
  val items = many(item-p)
  eof()
  (m, items)

fun item-p(): pe item
  modify-state(fn(st) st(binders = map/empty()))
  choice([data-p, fun-p, val-def-p, con-p, extern-p, foreign-p])

fun fun-p(): pe item
  fun param(): pe (mode, maybe<path>, vtype)
    val m = mode-p()
    val mx = option-maybe(fn() ptry(fn() { val rp = path-p(); sym(":"); rp }))
    val t = v-p()
    val x = match mx
              Just(rp) -> Just(root-binder(rp))
              Nothing -> Nothing
    (m, x, t)
  val inl = option(InlineAuto, fn() alt(fn() { kw("inline"); InlineAlways }, fn() { kw("noinline"); InlineNever }))
  val pa = DefPasses(option(True, fn() { kw("noreuse"); False }), option(True, fn() { kw("noextract"); False }))
  val fip = fip-p()
  kw("fun")
  val n = global-name(name-p())
  val tvs = ty-params-p()
  val ps = parens-p(fn() comma-sep(param))
  sym(":")
  val q = mode-p()
  val r = v-p()
  alt(fn() {
        sym("=")
        val args = ps.map(fn((m, mx, t)) match mx { Just(x) -> (x, m, t); Nothing -> ir-fail("a parameter without a name") })
        val e = expr-p()
        IDef(fip, DefFun(n, tvs, args, q, r, e, inl, pa))
      },
      fn() {
        match inl
          InlineAuto -> ()
          _ -> ir-fail("a " ++ inl.show ++ " function without a body")
        if pa != all-passes then ir-fail("a function without a body that opts out of passes")
        val ts = ps.map(fn((m, mx, t)) match mx { Nothing -> (m, t); Just -> ir-fail("a named parameter of a function without a body") })
        ISig(n, SigFun(tvs, ts, q, r, fip))
      })

// an annotation as `fip/show` prints it (`tail` is no keyword, as it is a common name)
fun fip-p(): pe fip
  fun alloc-p(): pe fip-alloc
    option(AllocAtMost(0), fn() {
      sym("(")
      val n = choice([fn() AllocAtMost(int-p()), fn() { kw("n"); AllocFinitely }, fn() { kw("inf"); AllocUnlimited }])
      sym(")")
      n
    })
  val t = option(False, fn() { kw("tail"); True })
  option(NoFip(t), fn() alt(fn() { kw("fip"); Fip(alloc-p()) }, fn() { kw("fbip"); Fbip(alloc-p(), t) }))

fun val-def-p(): pe item
  val ini = option(AtLoad, fn() { kw("ondemand"); OnDemand })
  kw("val")
  val n = global-name(name-p())
  val tvs = ty-params-p()
  sym(":")
  val t = v-p()
  alt(fn() { sym("="); val e = expr-p(); IDef(NoFip(False), DefVal(n, tvs, ini, t, e)) },
      fn() {
        match ini
          OnDemand -> ir-fail("an on-demand value without a body")
          AtLoad -> ISig(n, SigVal(tvs, t))
      })

fun extern-p(): pe item
  fun ktype-p(): pe ktype
    choice([fn() { kw("box"); KBox }, fn() { kw("fun"); KFun }, fn() KCon(global-name(name-p()))])
  kw("extern")
  val n = global-name(name-p())
  val ps = parens-p(fn() comma-sep(fn() { val x = global-name(name-p()); sym(":"); (x, ktype-p()) }))
  sym(":")
  val r = ktype-p()
  sym("=")
  val fmt = string-p()
  IExtern(n, ExternDef(fmt, ps, r))

fun foreign-p(): pe item
  kw("foreign")
  val k = choice(["header", "end", "source"].map(fn(k) fn() { kw(k); k }))
  IForeign(k, string-p())

fun string-p(): pe string
  token-p(fn(t) match t { TString(s) -> Just(s); _ -> Nothing }, "string")

fun con-p(): pe item
  kw("con")
  val n = global-name(name-p())
  val tvs = ty-params-p()
  val ts = parens-p(fn() comma-sep(v-p))
  sym(":")
  val t = global-name(name-p())
  ty-params-p()
  ISig(n, SigCon(tvs, ts, t))

// the alternatives of a datatype in the order they print: a sum, a lazy sum, or one alternative
type body
  BSum(alts: list<balt>)
  BLazy(lazy: body, strict: body)
  BOne(alt: balt)

// an alternative: its tag or the name of its constructor, its shape and the names of its fields
alias balt = (either<int,string>, atype, list<field>)

fun data-p(): pe item
  kw("data")
  val n = global-name(name-p())
  val tvs = ty-params-p()
  val (body, labels) = choice([
    fn() { sym(":"); sym("="); val (t, labels) = number-body(n, body-p()); (BodyRef(t), labels) },
    fn() { kw("value"); sym(":"); sym("="); val (t, labels) = value-body-p(n); (BodyValue(t), labels) },
    fn() { kw("open"); (BodyOpen, []) },
    fn() (BodyAbstract, [])
  ])
  val decls = many fn()
    kw("decl")
    val c = label-p()
    val ds = parens-p(fn() comma-sep(fn() alt(fn() { kw("_"); Nothing }, fn() Just(global-name(name-p())))))
    (con-of(n, c), ds)
  fun label(ConLabel(c, fs, _): con-label): con-label
    ConLabel(c, fs, decls.find-maybe(fn((c', ds)) if c' == c then Just(ds) else Nothing).default(fs.map(fn(_) Nothing)))
  val d = TypeDef(n, tvs, body, labels.map(label))
  modify-state fn(st)
    // the constructors of the module come first
    val local = cons-of(True, d, map/empty())
    st(cons = local.foldl(st.cons, fn(m, k, cs) m.set(k, cs ++ m.lookup(k).default([]))))
  IType(d)

fun prod-labels(v: vtype): list<field>
  match v
    VProd(fs) -> fs.map(fst)
    VExists(_, b) -> prod-labels(b)
    _ -> []

// The body of a value datatype: a raw type, or its constructors, whose fields are labelled as
// a product (even a single one, which the type does not wrap)
fun value-body-p(tname: name): pe (vtype, list<con-label>)
  fun alt-p'(): pe (string, vtype)
    val c = label-p()
    sym(":")
    (c, v-p())
  fun unlabel(v: vtype): vtype
    match v
      VProd([(_, t)]) -> t
      VExists(vs, b) -> VExists(vs, unlabel(b))
      _ -> v
  alt(fn() (VRaw(raw-p()), []), fn() {
    val alts = alt(fn() { sym("("); val as1 = sep-by1(alt-p', fn() sym("+")); sym(")"); as1 }, fn() [alt-p'()])
    val labels = alts.map(fn((c, v)) ConLabel(con-of(tname, c), prod-labels(v), []))
    val ts = alts.map(fn((_, v)) unlabel(v))
    match ts
      [t] -> (t, labels)
      _ -> (VSum(zip(labels.map(fn(l) SumCon(l.con-name)), ts)), labels)
  })

fun body-p(): pe body
  // the only field of a constructor is labelled in its box
  fun shape-p(): pe (atype, list<field>)
    alt(fn() {
          val f = ptry(fn() { kw("Box"); sym("("); val f = label-p(); sym(":"); f })
          val v = v-p()
          sym(")")
          (ABox(v), [Field(label-name(f))])
        },
        fn() {
          val t = a-p()
          (t, match t { ABox(v) -> prod-labels(v); _ -> [] })
        })
  fun alt-p'(): pe balt
    val lbl = alt(fn() Left(int-p()), fn() Right(label-p()))
    sym(":")
    val (t, fs) = shape-p()
    (lbl, t, fs)
  fun lazy(): pe body
    look-ahead(fn() sym("("))
    val l = body-p()
    sym("~>")
    val s = body-p()
    sym(")")
    BLazy(l, s)
  fun sum-p(): pe body
    val as1 = sep-by1(alt-p', fn() sym("+"))
    sym(")")
    BSum(as1)
  alt(fn() { sym("("); alt(lazy, sum-p) }, fn() BOne(alt-p'()))

// a constructor of a datatype: it is in the module of the datatype, and may have a local qualifier
fun con-of(tname: name, s: string): pe name
  val c = local-name(s)
  new-locally-qualified(tname.nameModule, c.nameLocalQual, c.nameStem)

// The indices of the alternatives of a datatype are the positions of its constructors, where the
// strict alternatives S of a lazy sum `L ~> S` come first. Alternatives without a constructor
// print their tags.
fun number-body(tname: name, body: body): pe (atype, list<con-label>)
  fun alts-of(b: body): div list<balt>
    match b
      BSum(as1) -> as1
      BOne(a) -> [a]
      BLazy(l, s) -> alts-of(s) ++ alts-of(l)
  val tagged = alts-of(body).map-indexed(fn(k, (lbl, t, fs)) (match lbl { Left(i) -> i; Right -> k }, lbl, t, fs))
  fun sum-of(ts: list<(int, either<int,string>, atype, list<field>)>): atype
    ASum(ts.map(fn((i, _, t, _)) (i, t)))
  val labels = tagged.flatmap(fn((_, lbl, _, fs)) match lbl { Right(c) -> [ConLabel(con-of(tname, c), fs, [])]; Left -> [] })
  val shape = match body
                BOne((_, t, _)) -> t
                BSum -> sum-of(tagged)
                BLazy(_, s) ->
                  val n = alts-of(s).length
                  ALazy(sum-of(tagged.drop(n)), sum-of(tagged.take(n)))
  (shape, labels)

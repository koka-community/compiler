// Pass-by-pass comparison with the typed backend. With `KOKA_TYPED_STAGES` set, the typed
// reference writes, next to each module's `.ir`, the program after elaboration and after each pass
// (`<mod>.stageNN-<pass>.ir`) and the lazy constructors (`<mod>.lazies`). For each pass that is
// ported, this parses the stage before it, runs the pass, and compares the printed result with the
// stage after it. The final `.ir` files of the other modules in the build directory supply the
// imported datatypes and signatures, as in `roundtrip`.
//
// Run: test_lidar_stages <build-dir> <module-base>...   (e.g. `sieve` for `<build-dir>/sieve.stage*.ir`)
module test/lidar/stages

import std/os/env
import std/os/file
import std/os/path
import std/os/dir
import std/data/map
import std/data/set
import std/data/sort
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/parse
import compiler/lidar/pretty
import compiler/lidar/env
import compiler/lidar/annotate
import compiler/lidar/passes/paths
import compiler/lidar/passes/lazy
import compiler/lidar/passes/contify
import compiler/lidar/passes/anf
import compiler/lidar/passes/simplify
import compiler/lidar/passes/yields
import compiler/lidar/passes/liftlams
import compiler/lidar/passes/check-linear
import compiler/lidar/passes/perceus
import compiler/lidar/passes/tailrec
import compiler/lidar/passes/uniquejoins
import compiler/lidar/passes/dropspec
import compiler/lidar/passes/reuse
import compiler/lidar/passes/closed
import compiler/lidar/passes/match
import compiler/lidar/passes/sinkjoins
import compiler/lidar/passes/joinargs
import compiler/lidar/passes/fillcredits
import compiler/lidar/passes/expandreuse
import compiler/lidar/passes/inline
import compiler/lidar/passes/peephole
import compiler/lidar/passes/coalesce-rc
import compiler/lidar/passes/check-fip
import compiler/lidar

struct imports
  im-types: type-defs
  im-sigs: sigs
  im-externs: externs

fun first-diff(xs: list<string>, ys: list<string>, n: int): div maybe<(int, string, string)>
  match xs
    Nil -> match ys
      Nil -> Nothing
      Cons(y, _) -> Just((n, "<end>", y))
    Cons(x, xr) -> match ys
      Nil -> Just((n, x, "<end>"))
      Cons(y, yr) -> if x == y then first-diff(xr, yr, n + 1) else Just((n, x, y))

// The lazy constructors, read through the IR parser: each line of `<mod>.lazies` becomes the
// signature of a bodyless function, so that names and types are read as in a program.
fun read-lazies(src: string): div either<string, lazies>
  var decls : list<string> := []
  var cons : list<(string,int,int,int)> := []
  var locked : list<string> := []
  var inds : list<(int,int)> := []
  var cur : maybe<(string,int,int,list<string>)> := Nothing
  fun flush()
    match cur
      Just((f, k, n, ts)) -> { cons := Cons((f, k, n, ts.length), cons); decls := Cons("fun " ++ f ++ "(" ++ ts.reverse.join(", ") ++ ") : I", decls) }
      Nothing -> ()
    cur := Nothing
  src.lines.foreach fn(l)
    match l.trim.split(" ")
      ["cons", f, k, n] -> { flush(); cur := Just((f, k.parse-int.default(0), n.parse-int.default(0), [])) }
      Cons("field", ws) -> match cur
        Just((f, k, n, ts)) -> cur := Just((f, k, n, Cons(ws.join(" "), ts)))
        Nothing -> ()
      ["locked", f] -> { flush(); locked := Cons(f, locked); decls := Cons("fun " ++ f ++ "() : I", decls) }
      ["indirect", t, i] -> { flush(); val j = inds.length; inds := Cons((j, i.parse-int.default(0)), inds); decls := Cons("fun lz/ind" ++ j.show ++ "(" ++ t ++ "*) : I", decls) }
      _ -> ()
  flush()
  match parse-program(map/empty(), map/empty(), map/empty(), "module lz\n" ++ decls.reverse.join("\n"))
    Left(msg) -> Left("lazies: " ++ msg)
    Right(p) ->
      fun sig-params(f: string): div list<vtype>
        match p.sigs.list.find(fn((g, _)) g.show == f)
          Just((_, SigFun(_, ps))) -> ps.map(snd)
          _ -> []
      fun sig-name(f: string): div name
        match p.sigs.list.find(fn((g, _)) g.show == f)
          Just((g, _)) -> g
          Nothing -> f.new-name
      val cmap = map/from-list(cons.map(fn((f, k, n, _)) (sig-name(f), (k, n, sig-params(f)))))
      fun ind((j, i): (int, int)): div (name, int)
        match sig-params("lz/ind" ++ j.show)
          [VPtr(ACon(t))] -> (t, i)
          _ -> ("?".new-name, i)
      val imap = map/from-list(inds.map(ind))
      Right(Lazies(cmap, set/from-list(locked.map(sig-name)), imap))

// The top-level items of printed IR, each from its unindented first line.
fun items(lines: list<string>): div list<list<string>>
  match lines
    Nil -> Nil
    Cons(l, rest) ->
      val body = rest.take-while(fn(r) r.starts-with(" ").is-just || r.is-empty)
      Cons(Cons(l, body), items(rest.drop(body.length)))

// whether an item defines one of the names `ns` (shown)
fun defines(item: list<string>, ns: list<string>): bool
  match item
    Cons(hd, _) -> ns.any(fn(n) [" " ++ n ++ "(", " " ++ n ++ "<", " " ++ n ++ " :"].any(fn(k) hd.contains(k)))
    Nil -> False

// run the ported pass `name` on a program, if it is ported
fun run-pass(name: string, lz: lazies, prog: program): div maybe<(program, list<string>)>
  match name
    "paths" -> Just((paths-program(prog), []))
    "lazy" -> Just(lazy-program(lz, prog))
    "contify" -> Just(contify-program(prog))
    "anf" -> Just(anf-program(prog))
    "simplify" -> Just(simplify-program(prog))
    "yields" -> Just((yields-program(prog), []))
    "liftlams" -> Just((liftlams-program(prog), []))
    "perceus" -> Just(perceus-program(prog))
    "tailrec" -> Just((tailrec-program(prog), []))
    "uniquejoins" -> Just((uniquejoins-program(prog), []))
    "dropspec" -> Just(dropspec-program(prog))
    "reuse" -> Just(reuse-program(prog))
    // the extractable functions come from Core, which printed stages lack: every name is
    // extractable here, as in `runpass`
    "closed" -> Just(closed-program(fn(_) False, fn(_) True, prog))
    "match" -> Just(match-program(prog))
    "sinkjoins" -> Just((sinkjoins-program(prog), []))
    "joinargs" -> Just((joinargs-program(prog), []))
    "fillcredits" -> Just((fillcredits-program(prog), []))
    "expandreuse" -> Just((expandreuse-program(prog), []))
    "inline" -> Just(inline-program(prog))
    "peephole" -> Just(peephole-program(prog))
    "coalesce-rc" -> Just((coalesce-rc-program(prog), []))
    _ -> Nothing

pub fun main()
  match get-args()
    Cons(dir, mods) ->
      val d = dir.path
      val finals = list-directory(d).filter(fn(p) p.extname == "ir" && !p.stemname.contains("."))
      fun add(im: imports, p: std/os/path/path): <div,fsys,exn> imports
        match parse-program(map/empty(), map/empty(), map/empty(), read-text-file(p).trim-right)
          Right(prog) -> Imports(im.im-types.union(prog.types), im.im-sigs.union(prog.sigs), im.im-externs.union(prog.externs))
          Left -> im
      // a module's own final signatures include definitions that only later passes make
      fun imports-of(m: string): <div,fsys,exn> imports
        finals.filter(fn(p) p.stemname != m).foldl(Imports(map/empty(), map/empty(), map/empty()), add)
      var ok := 0
      var bad := 0
      var skipped := 0
      var linear := 0
      var linear-bad := 0
      var fip-ok := 0
      var fip-bad := 0
      var pipe-ok := 0
      var pipe-bad := 0
      mods.foreach fn(m)
        val im = imports-of(m)
        val stages = list-directory(d).filter(fn(p) p.basename.starts-with(m ++ ".stage").is-just && p.extname == "ir").map(fn(p) p.string).sort
        val lz = match read-lazies(read-text-file((d / (m ++ ".lazies"))))
          Right(l) -> l
          Left(msg) -> { println(m ++ ": " ++ msg); Lazies(map/empty(), set/empty(), map/empty()) }
        fun step(prev: string, next: string)
          val pass = next.path.stemname.split("-").drop(1).join("-")
          val src = read-text-file(prev.path).trim-right
          // From `perceus` on, the stage dump is not the reference's output on printed input: printed
          // externs lose their parameter modes. With `LIDAR_REF_DIR`, a pass's expected output is the
          // reference pass run on the same printed stage (`<stage>.<pass>.ir`, from `runpass`), if present.
          val alt = match get-env-value("LIDAR_REF_DIR")
            Just(rd) -> Just(rd.path / (prev.path.stemname ++ "." ++ pass ++ ".ir"))
            Nothing -> Nothing
          val use-alt = match alt
            Just(ap) -> is-file(ap)
            Nothing -> False
          val expected = match alt
            Just(ap) | use-alt -> read-text-file(ap).trim-right
            _ -> read-text-file(next.path).trim-right
          match parse-program(im.im-types, im.im-sigs, im.im-externs, src)
            Left(msg) -> println(prev ++ ": PARSE " ++ msg)
            // printed IR omits the types that `annotate` infers
            Right(prog) -> match run-pass(pass, lz, annotate-program(prog).fst)
              Nothing -> ()
              Just((out, errs)) ->
                // a definition that the pass rejects is kept as it was; the printed IR lacks
                // types that the reference had (an injection prints without its sum), so it is not compared
                val failed = errs.map(fn(e) e.split(": ").head.default(e))
                skipped := skipped + failed.length
                errs.foreach(fn(e) println(m ++ " " ++ pass ++ ": SKIP " ++ e))
                fun kept(t: string): div list<string>
                  items(t.lines).filter(fn(it) !it.defines(failed)).concat
                match first-diff(kept(expected), kept(out.ppr.trim-right), 1)
                  Nothing -> { ok := ok + 1; println(m ++ " " ++ pass ++ ": same") }
                  Just((n, a, b)) -> { bad := bad + 1; println(m ++ " " ++ pass ++ ":" ++ n.show ++ ": DIFF\n  ref : " ++ a ++ "\n  port: " ++ b) }
        zip(stages, stages.drop(1)).foreach(fn((a, b)) step(a, b))
        // The pipeline from the elaborated program: its passes are those of the dump, in order, and
        // its programs are the dump's up to `liftlams` (from `perceus` on, printed externs lack modes).
        match stages
          Cons(elab, later) -> match parse-program(im.im-types, im.im-sigs, im.im-externs, read-text-file(elab.path).trim-right)
            Left(msg) -> println(elab ++ ": PARSE " ++ msg)
            Right(prog) ->
              val opts = Options(True, True, lz, False, fn(_) False, fn(_) True)
              val got = lower-program-stages(opts, annotate-program(prog).fst)
              val names = later.map(fn(st) st.path.stemname.split("-").drop(1).join("-"))
              if got.map(fst) != names.take(got.length) || got.length > names.length then
                pipe-bad := pipe-bad + 1
                println(m ++ " pipeline passes: DIFF\n  ref : " ++ names.join(",") ++ "\n  port: " ++ got.map(fst).join(","))
              else
                zip(got, later).take(7).foreach fn(((pass, out), st))
                  match first-diff(read-text-file(st.path).trim-right.lines, out.ppr.trim-right.lines, 1)
                    Nothing -> pipe-ok := pipe-ok + 1
                    Just((k, a, b)) -> { pipe-bad := pipe-bad + 1; println(m ++ " pipeline " ++ pass ++ ":" ++ k.show ++ ": DIFF\n  ref : " ++ a ++ "\n  port: " ++ b) }
                if got.length != names.length then println(m ++ " pipeline stopped after " ++ got.map(fst).last.default("?") ++ " of " ++ names.length.show ++ " passes")
          Nil -> ()
        // the reference requires `check-linear` of the result of every pass from `perceus` on
        stages.foreach fn(st)
          val n = st.path.stemname.split(".stage").last.default("").split("-").head.default("").parse-int.default(0)
          if n >= 8 then
            match parse-program(im.im-types, im.im-sigs, im.im-externs, read-text-file(st.path).trim-right)
              Left(msg) -> println(st ++ ": PARSE " ++ msg)
              Right(prog) ->
                val pass = st.path.stemname.split("-").drop(1).join("-")
                // the FIP check advises on the result of every pass from `reuse` on; the reference's
                // messages on the same printed stage are `<stage>.fip.ir` (from `runpass ... fip`)
                val fip-ref = match get-env-value("LIDAR_REF_DIR")
                  Just(rd) -> Just(rd.path / (st.path.stemname ++ ".fip.ir"))
                  Nothing -> Nothing
                val fip-ref' = match fip-ref
                  Just(fp) -> if n >= 12 && is-file(fp) then Just(fp) else Nothing
                  Nothing -> Nothing
                match fip-ref'
                  Just(fp) ->
                    val expected = read-text-file(fp).lines.filter(fn(l) !l.is-empty)
                    val got = check-fip(annotate-program(prog).fst)
                    match first-diff(expected, got, 1)
                      Nothing -> fip-ok := fip-ok + 1
                      Just((k, a, b)) -> { fip-bad := fip-bad + 1; println(m ++ " fip after " ++ pass ++ ":" ++ k.show ++ ": DIFF\n  ref : " ++ a ++ "\n  port: " ++ b) }
                  _ -> ()
                val errs = check-linear(annotate-program(prog).fst)
                linear := linear + 1
                if errs.is-nil then println(m ++ " linear after " ++ pass ++ ": ok")
                else
                  linear-bad := linear-bad + 1
                  errs.foreach(fn(e) println(m ++ " linear after " ++ pass ++ ": ERROR " ++ e))
      println("stages: " ++ ok.show ++ " same, " ++ bad.show ++ " different, " ++ skipped.show ++ " definitions skipped")
      println("linear: " ++ (linear - linear-bad).show ++ " of " ++ linear.show ++ " stages accepted")
      println("fip: " ++ fip-ok.show ++ " same, " ++ fip-bad.show ++ " different")
      println("pipeline: " ++ pipe-ok.show ++ " same, " ++ pipe-bad.show ++ " different")
    Nil -> println("usage: test_lidar_stages <build-dir> <module-base>...")

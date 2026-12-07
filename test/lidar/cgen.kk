// Compare the typed C generator with the reference compiler's output.
//
// usage: test_lidar_cgen <build-dir> <module-base>...
//
// For each module, generate C from its printed final IR (`<mod>.ir`, the input of C generation)
// and compare the header and source with the reference's `<mod>.h` and `<mod>.c`. The imported
// modules are the headers that the reference header includes, as printed IR records no imports.
module test/lidar/cgen

import std/os/env
import std/os/file
import std/os/path
import std/os/dir
import std/data/map
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/parse
import compiler/lidar/annotate
import compiler/backend/typed/cgen/cgen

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

// the C file bases (`<base>.h`) that a reference header includes, in order
fun included-headers(hdr: string): list<string>
  hdr.lines.filter-map fn(l)
    match l.starts-with("#include \"")
      Just(rest) -> match rest.string.split(".h\"")
        [m, ""] -> Just(m)
        _ -> Nothing
      Nothing -> Nothing

pub fun main()
  match get-args()
    Cons(dir, mods) ->
      val d = dir.path
      // every final program, by its C file base; one that does not parse cannot be an import
      val finals = list-directory(d).filter(fn(p) p.extname == "ir" && !p.stemname.contains(".")).filter-map fn(p)
        match parse-program(map/empty(), map/empty(), map/empty(), read-text-file(p).trim-right)
          Right(prog) -> Just((p.stemname, prog))
          Left(msg) -> { println(p.stemname ++ ": IMPORT PARSE " ++ msg); Nothing }
      fun add(im: imports, (_, prog): (string, program)): imports
        Imports(im.im-types.union(prog.types), im.im-sigs.union(prog.sigs), im.im-externs.union(prog.externs))
      fun module-of(base: string): console name
        match finals.find(fn((b, _)) b == base)
          Just((_, prog)) -> prog.name
          Nothing -> { println("no final IR for the included header " ++ base); base.new-name }
      var same := 0
      var diff := 0
      mods.foreach fn(m)
        val im = finals.filter(fn((b, _)) b != m).foldl(Imports(map/empty(), map/empty(), map/empty()), add)
        val ref-h = read-text-file(d / (m ++ ".h"))
        val ref-c = read-text-file(d / (m ++ ".c"))
        match parse-program(im.im-types, im.im-sigs, im.im-externs, read-text-file(d / (m ++ ".ir")).trim-right)
          Left(msg) -> { diff := diff + 1; println(m ++ ": PARSE " ++ msg) }
          Right(prog) ->
            val p = annotate-program(prog).fst
            val (h, c, errs) = cgen-module(Cenv(p.name, included-headers(ref-h).filter(fn(b) b != m).map(module-of)), p)
            errs.foreach(fn(e) println(m ++ ": ERROR " ++ e))
            [("h", ref-h, h), ("c", ref-c, c)].foreach fn((ext, expected, got))
              match get-env-value("CGEN_OUT")
                Just(out) -> write-text-file(out.path / (m ++ "." ++ ext), got)
                Nothing -> ()
              match first-diff(expected.lines, got.lines, 1)
                Nothing -> { same := same + 1; println(m ++ "." ++ ext ++ ": same") }
                Just((k, a, b)) -> { diff := diff + 1; println(m ++ "." ++ ext ++ ":" ++ k.show ++ ": DIFF\n  ref : " ++ a ++ "\n  port: " ++ b) }
      println("cgen: " ++ same.show ++ " same, " ++ diff.show ++ " different")
    Nil -> println("usage: test_lidar_cgen <build-dir> <module-base>...")

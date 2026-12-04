// Round trip of printed typed IR: parse each `.ir` file that the typed backend writes, print it
// again and compare the text, then annotate it and check its types. Imported datatypes and
// signatures are not printed, so a first pass collects those of all the given files, and the
// second passes them to each as its imports.
//
// Run: koka --sharedir=. -i. -e test/lidar/roundtrip.kk -- <file.ir>...
module test/lidar/roundtrip

import std/os/env
import std/os/file
import std/os/path
import std/data/map
import compiler/common/name
import compiler/common/name-collections
import compiler/lidar/syntax
import compiler/lidar/parse
import compiler/lidar/pretty
import compiler/lidar/annotate
import compiler/lidar/passes/check-types
import compiler/lidar/passes/paths

fun first-diff(xs: list<string>, ys: list<string>, n: int): div maybe<(int, string, string)>
  match xs
    Nil -> match ys
      Nil -> Nothing
      Cons(y, _) -> Just((n, "<end>", y))
    Cons(x, xr) -> match ys
      Nil -> Just((n, x, "<end>"))
      Cons(y, yr) -> if x == y then first-diff(xr, yr, n + 1) else Just((n, x, y))

struct imports
  im-types: type-defs
  im-sigs: sigs
  im-externs: externs

// whether the program prints back the same, and its type errors
fun check(f: string, src: string, im: imports): <console,div> (bool, int)
  match parse-program(im.im-types, im.im-sigs, im.im-externs, src)
    Left(msg) -> { println(f ++ ": PARSE " ++ msg); (False, 0) }
    Right(prog) ->
      val out = prog.ppr.trim-right
      val same = if out == src then True
                 else match first-diff(src.lines, out.lines, 1)
                   Just((n, a, b)) -> { println(f ++ ":" ++ n.show ++ ": DIFF\n  in : " ++ a ++ "\n  out: " ++ b); False }
                   Nothing -> { println(f ++ ": DIFF (whitespace)"); False }
      val (annotated, msgs) = annotate-program(prog)
      msgs.foreach(fn(nms) nms.snd.foreach(fn(m) println(f ++ ": ANNOTATE " ++ nms.fst.show ++ ": " ++ m)))
      val errs = check-program(annotated)
      errs.foreach(fn(e) println(f ++ ": TYPE " ++ e))
      // the printed IR already names its binders by their paths, so `paths` leaves it as it is
      match first-diff(out.lines, paths-program(prog).ppr.trim-right.lines, 1)
        Just((n, a, b)) -> println(f ++ ":" ++ n.show ++ ": PATHS\n  in : " ++ a ++ "\n  out: " ++ b)
        Nothing -> ()
      (same, errs.length)

pub fun main()
  val fs = get-args()
  val srcs = fs.map(fn(f) (f, read-text-file(f.path).trim-right))
  // a program's own datatypes and signatures do not depend on its imports
  fun add(im: imports, fsrc: (string, string)): div imports
    match parse-program(map/empty(), map/empty(), map/empty(), fsrc.snd)
      Right(prog) -> Imports(im.im-types.union(prog.types), im.im-sigs.union(prog.sigs), im.im-externs.union(prog.externs))
      Left -> im
  val im = srcs.foldl(Imports(map/empty(), map/empty(), map/empty()), add)
  val results = srcs.map(fn(fs1) check(fs1.fst, fs1.snd, im))
  val same = results.filter(fn(r) r.fst).length
  val errs = results.map(fn(r) r.snd).sum
  println("roundtrip: " ++ same.show ++ "/" ++ fs.length.show ++ " files identical, " ++ errs.show ++ " type errors")

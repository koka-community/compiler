//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

/* The typed intermediate representation of Koka's typed backend, and its passes.

  The public API for clients: `check-types`, which checks a program before lowering, and
  `lower-program`, which runs the passes. Clients that build, print, read or analyse IR
  import the modules below `compiler/lidar` (`syntax`, `pretty`, `parse`, `annotate`,
  `types`, `traversal`, `layout`, `build`, `env`, `query`) directly.
*/
module compiler/lidar

import std/time/duration
import std/time/timer
import std/num/ddouble
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/env
import compiler/lidar/passes/anf
import compiler/lidar/passes/check-fip
import compiler/lidar/passes/check-linear
import compiler/lidar/passes/check-types
import compiler/lidar/passes/coalesce-rc
import compiler/lidar/passes/closed
import compiler/lidar/passes/contify
import compiler/lidar/passes/dropspec
import compiler/lidar/passes/expandreuse
import compiler/lidar/passes/fillcredits
import compiler/lidar/passes/inline
import compiler/lidar/passes/joinargs
import compiler/lidar/passes/liftlams
import compiler/lidar/passes/lazy
import compiler/lidar/passes/match
import compiler/lidar/passes/paths
import compiler/lidar/passes/peephole
import compiler/lidar/passes/perceus
import compiler/lidar/passes/reuse
import compiler/lidar/passes/simplify
import compiler/lidar/passes/sinkjoins
import compiler/lidar/passes/tailrec
import compiler/lidar/passes/uniquejoins
import compiler/lidar/passes/yields

// what the client tells the passes about the program
pub struct options
  reuse: bool                    // reuse memory (and check FIP annotations)
  peephole: bool                 // run the final peephole pass
  lazies: lazies                 // the lazy constructors (`passes/lazy`)
  check-between: bool            // run the required checks after every pass, not only after the
                                 // last one (to find the pass that breaks them)
  foldable: (name) -> bool       // the functions whose calls with ground arguments the client
                                 // folds at compile time (`passes/closed`)
  extractable: (name) -> bool    // the pure functions whose calls with ground arguments may be
                                 // initialised on demand, once (`passes/closed`)

// the lowered program, its errors and its warnings, labeled by the pass that produced them
pub alias lowered = (program, list<(string,string)>, list<(string,string)>)

// How the pipeline runs each pass and check, in the order they run: `lower-program` runs them,
// `lower-program-timed` also times them.
effect step
  fun pass-step(label: string, run: () -> div (program, list<string>)): (program, list<string>)
  fun check-step(label: string, run: () -> div list<string>): list<string>

// lowers a program for which `check-types` reports no errors
pub fun lower-program(opts: options, prog: program): div lowered
  with handler
    fun pass-step(_, run) run()
    fun check-step(_, run) run()
  run-pipeline(opts, prog)

// `lower-program`, also returning the time in seconds of each pass and check, in the order they ran
pub fun lower-program-timed(opts: options, prog: program): <ndet,div> (lowered, list<(string,float64)>)
  var times := []
  val lowered = timed-pipeline(opts, prog, fn(l, secs) times := Cons((l, secs), times))
  (lowered, times.reverse)

fun timed-pipeline(opts: options, prog: program, record: (string, float64) -> <ndet,div|e> ()): <ndet,div|e> lowered
  with handler
    fun pass-step(l, run)
      val t0 = ticks()
      val x = run()
      record(l, (ticks() - t0).seconds.float64)
      x
    fun check-step(l, run)
      val t0 = ticks()
      val x = run()
      record(l, (ticks() - t0).seconds.float64)
      x
  run-pipeline(opts, prog)

// Debugging (port validation): the program after each pass, without the checks, up to and
// including the first pass that reports errors.
pub fun lower-program-stages(opts: options, prog0: program): div list<(string,program)>
  fun go(prog: program, steps: list<(string,(program) -> div (program, list<string>))>): div list<(string,program)>
    match steps
      Nil -> Nil
      Cons((label, pass), rest) ->
        val (prog', errs) = pass(prog)
        Cons((label, prog'), if errs.is-nil then go(prog', rest) else Nil)
  go(prog0, pipeline(opts).filter-map(fn(s) match s { Pass(label, pass) -> Just((label, pass)); _ -> Nothing }))

alias checker = (program) -> div list<string>

// `Require` and `Advise` add a check to the result of every subsequent pass:
// a required check reports errors, an advisory check warnings.
type pipeline-step
  Pass(label: string, pass: (program) -> div (program, list<string>))
  Require(label: string, check: checker)
  Advise(label: string, check: checker)

fun pipeline(opts: options): list<pipeline-step>
  fun pure-pass(label: string, pass: (program) -> div program): pipeline-step
    Pass(label, fn(p) (pass(p), []))
  fun when-reuse(steps: list<pipeline-step>): list<pipeline-step>
    if opts.reuse then steps else []
  [ Require("check", check-program),
    pure-pass("paths", paths-program),
    Pass("lazy", fn(p) lazy-program(opts.lazies, p)),
    Pass("contify", contify-program),
    Pass("anf", anf-program),
    Pass("simplify", simplify-program),
    pure-pass("yields", yields-program),
    pure-pass("liftlams", liftlams-program),
    Require("linear", check-linear),
    Pass("perceus", perceus-program),
    pure-pass("tailrec", tailrec-program),
    pure-pass("uniquejoins", uniquejoins-program),
    Pass("dropspec", dropspec-program) ]
  // Without reuse every constructor allocates, so FIP is checked only with reuse.
  ++ when-reuse([ Advise("fip", check-fip),
                  Pass("reuse", reuse-program) ])
  // Only the allocations that reuse leaves fresh are extracted, so before `expandreuse`.
  ++ [ Pass("closed", fn(p) closed-program(opts.foldable, opts.extractable, p)),
       Pass("match", match-program),
       pure-pass("sinkjoins", sinkjoins-program),
       pure-pass("joinargs", joinargs-program) ]
  ++ when-reuse([ pure-pass("fillcredits", fillcredits-program),
                  pure-pass("expandreuse", expandreuse-program) ])
  ++ [Pass("inline", inline-program)]
  ++ (if opts.peephole then [Pass("peephole", peephole-program)] else [])
  ++ [pure-pass("coalesce-rc", coalesce-rc-program)]

// Stop at the first failing pass or required check, so that the errors identify the pass
// responsible. Report each warning only after the first pass where it appears.
// Unless `check-between`, the required checks run only after the last pass.
fun run-pipeline(opts: options, prog0: program): <step,div> lowered
  fun run-check(after: string, prog: program, (kind, check): (string, checker)): <step,div> list<(string,string)>
    val l = kind ++ " after " ++ after
    label(l, check-step(l, { check(prog) }))
  fun go(required: list<(string,checker)>, advisory: list<(string,checker)>, prog: program, steps: list<pipeline-step>): <step,div> lowered
    match steps
      Nil ->
        if opts.check-between then (prog, [], [])
        else (prog, first-errors(required.map(fn(c) run-check("all passes", prog, c))), [])
      Cons(Require(l, check), rest) -> go(required ++ [(l, check)], advisory, prog, rest)
      Cons(Advise(l, check), rest) -> go(required, advisory ++ [(l, check)], prog, rest)
      Cons(Pass(l, pass), rest) ->
        val (prog', errs) = pass-step(l, { pass(prog) })
        val errss = if opts.check-between then required.map(fn(c) run-check(l, prog', c)) else []
        match first-errors(Cons(label(l, errs), errss))
          Nil ->
            val warningss = advisory.map(fn(c) run-check(l, prog', c))
            val (lowered-prog, errors, warnings) = go(required, advisory, prog', rest)
            (lowered-prog, errors, warningss.concat ++ warnings)
          first-errs -> (prog', first-errs, [])
  val (lowered-prog, errs, warnings) = go([], [], prog0, pipeline(opts))
  (lowered-prog, errs, warnings.nub-by(fn((_, m1), (_, m2)) m1 == m2))

fun first-errors(errss: list<list<(string,string)>>): list<(string,string)>
  match errss.drop-while(is-nil)
    Cons(errs, _) -> errs
    Nil -> []

fun label(l: string, msgs: list<string>): list<(string,string)>
  msgs.map(fn(msg) (l, msg))

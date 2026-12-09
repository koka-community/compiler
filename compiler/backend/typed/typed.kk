//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Koka's typed backend: Core to lowered typed IR.
module compiler/backend/typed/typed

import std/data/set
import compiler/common/name
import compiler/common/name-prim
import compiler/common/syntax
import compiler/common/unique
import compiler/kind/newtypes
import compiler/type/type
import compiler/core/core
import compiler/lidar
import compiler/lidar/syntax
import compiler/lidar/passes/check-types
import compiler/backend/typed/elab/match
import compiler/backend/typed/elab/from-core
import compiler/backend/typed/elab/lazy

// The lowered program, its errors and its warnings, each labeled by the phase that produced it.
// Lidar names are Koka names, so no translation is needed between the two.
pub fun typed-from-core(enable-reuse: bool, check-all: bool, nt: newtypes, ffi: foreign, imports: list<core>, uniq: int, core: core): <div,exn> lowered
  val acore = run-unique(uniq) { match-core(nt, core) }
  val (eprog, elab-errs, notes) = elab-program(nt, ffi, imports, acore)
  val extractable = extractable-of(Cons(core, imports))
  val opts = Options(enable-reuse, elab-errs.is-nil, lazy-funs(nt, eprog.types), check-all,
                     fn(_) False, fn(n) extractable.member(n))
  // Elaboration does not name paths (`passes/paths` does), so only its types are checked.
  val type-errs = label("check after elab", check-types(eprog))
  val (lowered-prog, errs, warnings) = if type-errs.is-nil then lower-program(opts, eprog) else (eprog, type-errs, [])
  // as in Koka's own checker, the FIP annotations of `std/core/debug` are trusted
  fun trusted((l, _): (string, string)): bool
    core.coreName == nameCoreDebug && l.starts-with("fip ").is-just
  (lowered-prog, label("elab", elab-errs) ++ errs, warnings.filter(fn(w) !trusted(w)) ++ label("note", notes))

fun label(l: string, msgs: list<string>): list<(string,string)>
  msgs.map(fn(m) (l, m))

// The pure functions and values whose calls with ground arguments may be initialised on demand
// (`passes/closed`). The effect primitives and the unsafe modules are excluded.
fun extractable-of(cores: list<core>): div set<name>
  fun total(eff: type/ktype): bool
    is-type-total(expand-syn(eff))
  fun total-arg(tp: type/ktype): bool
    match split-fun-type(expand-syn(tp))
      Just((_, eff, _)) -> total(eff)
      Nothing -> True
  fun pure-fun(tp: type/ktype): bool
    match split-fun-scheme(tp)
      Just((_, pars, eff, _)) -> total(eff) && pars.all(fn((_, t)) total-arg(t))
      Nothing -> False
  val excluded = Cons(nameCoreHnd, ["std/core/undiv", "std/core/unsafe", "std/core/lazy"].map(new-module-name))
  val ordinary = cores.filter(fn(c) !excluded.any(fn(n) n == c.coreName))
  val defs = ordinary.flatmap(fn(c) c.defs.flatten.filter(fn(d) pure-fun(d.ktype) || d.sort.is-defVal).map(fn(d) d.def-name))
  fun ext(x: external): div maybe<name>
    match x
      External(n, tp) -> if !is-hidden-name(n) && pure-fun(tp) then Just(n) else Nothing
      _ -> Nothing
  val exts = ordinary.flatmap(fn(c) c.externals.filter-map(ext))
  set/from-list(defs ++ exts)

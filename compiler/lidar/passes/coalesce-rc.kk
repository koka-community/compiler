//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// The dups of a path within a straight-line block become one `dup n` at the first of them.
module compiler/lidar/passes/coalesce-rc

import std/data/map
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/passes/common

// the largest count of one `dup n`, as upstream's `maxBound :: Int` (a 64-bit `Int`)
val max-count = 9223372036854775807

pub fun coalesce-rc-program(prog: program): div program
  fun block(e: vexpr): div vexpr
    scan(prog.sigs, map/empty(), e).snd
  prog(defs = prog.defs.map(fn(d) d.with-body(block(d.body))))

// Accumulate counts going forward. On the way back, only the first dup of
// each path reads its total. Paths are bound once in a scope (`paths`).
fun scan(sigs: sigs, counts: map<path,int>, expr: vexpr): div (map<path,int>, vexpr)
  fun block(e: vexpr): div vexpr
    scan(sigs, map/empty(), e).snd
  fun nested(e: vexpr): div vexpr
    map-all(fn(_, b) block(b), e)
  fun value(v: vval): div vval
    map-lams(fn(_, _, b) block(b), v)
  fun next(wrap: (vexpr) -> div vexpr, e: vexpr): div (map<path,int>, vexpr)
    val (totals, body) = scan(sigs, counts, e)
    (totals, wrap(body))
  // A later dup keeps a reference alive across a call. If the callee
  // receives another owned reference to that object, it already sees it
  // shared. A borrowed argument can alias the sole surviving reference,
  // so end the block there. Closure applications take owned arguments.
  fun straight(rhs: vexpr): bool
    match rhs
      Ret -> True
      App -> True
      Call(f) -> match sigs.lookup(f)
        Just(SigFun(_, ps)) -> ps.all(fn((m, _)) m == Owned)
        _ -> False
      _ -> False
  match expr
    Dup(n, x, e) ->
      val old = counts.lookup(x).default(0)
      if n <= max-count - old then
        val (totals, body) = scan(sigs, counts.set(x, old + n), e)
        (totals, if old == 0 then Dup(totals.lookup(x).default(n), x, body) else body)
      else (counts, block(expr))
    Let(x, t, rhs, e) | straight(rhs) -> next(fn(b) Let(x, t, nested(rhs), b), e)
    LetGlob(x, g, ts, e) -> next(fn(b) LetGlob(x, g, ts, b), e)
    Proj(v, i, x, e) -> next(fn(b) Proj(value(v), i, x, b), e)
    Deref(v, x, e) -> next(fn(b) Deref(value(v), x, b), e)
    LetCast(v, t, x, e) -> next(fn(b) LetCast(value(v), t, x, b), e)
    Unpack(v, ts, x, e) -> next(fn(b) Unpack(value(v), ts, x, b), e)
    Unbox(z, x, e) -> next(fn(b) Unbox(z, x, b), e)
    Unroll(z, x, e) -> next(fn(b) Unroll(z, x, b), e)
    Unscalar(z, x, e) -> next(fn(b) Unscalar(z, x, b), e)
    Drop(x, e) -> next(fn(b) Drop(x, b), e)
    Free(r, e) -> next(fn(b) Free(r, b), e)
    _ -> (counts, nested(expr))

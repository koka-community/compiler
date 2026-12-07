//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

module compiler/backend/typed/cgen/reuse-slots

import compiler/lidar/syntax
import compiler/lidar/traversal
import compiler/lidar/types
import compiler/lidar/layout
import compiler/backend/typed/cgen/layout

// A leaf of a payload: its offset and layout, and its value with the index of the leaf in it.
alias slot = ((int,ct),(vval,int))

fun slot-eq(((o1, c1), (v1, i1)): slot, ((o2, c2), (v2, i2)): slot): div bool
  o1 == o2 && c1 == c2 && i1 == i2 && v1 == v2

// The tag and the scan size that the description of a credit records for its block, and for
// each leaf of the new payload whether its C slot already holds its bits: the old payload has
// a leaf at the same offset, with the same layout and the same value (`inline` makes equal
// values syntactically equal, so the payload names the variables of the description).
// Payloads of different types can thus share slots. If the description forgot the contents,
// no slot holds the bits of a leaf. A dup preserves a field's bits, but its
// reference-count effect must still run.
pub fun kept-leaves(rt: ty, t: vtype, v: vval): div maybe<(maybe<int>, int, list<bool>)>
  fun slots(s: vtype, w: vval): div list<slot>
    zip(leaf-slots(layout(s)), leaf-values(s, w))
  match rt
    V(VReuse(_, _, Just(Contents(k, old, ot)))) ->
      val kept = match old
        Just(w) -> slots(ot, w)
        Nothing -> []
      Just((k, scan-of(layout(ot)), slots(t, v).map(fn(leaf) kept.any(fn(k') slot-eq(leaf, k')))))
    _ -> Nothing

// The value of each leaf of a value of type `t`, as a value in normal form (`collapse`) and
// the index of a leaf in it: equal descriptions have equal bits. A variable of a product or
// existential type is expanded into its children. Sums stay whole fields, so
// their inactive slots are kept safe.
fun leaf-values(t: vtype, v: vval): div list<(vval,int)>
  match (t, v)
    (VProd(fs), Tuple(ws)) -> zip(fs.map(snd), ws).flatmap(fn((s, w)) leaf-values(s, w))
    (VProd, Var(x)) -> fields-at(x, t).flatmap(fn((y, _, s)) leaf-values(s, Var(y)))
    (VExists(_, s), Pack(_, _, w)) -> leaf-values(s, w)
    (VExists(_, s), Var(x)) -> leaf-values(s, Var(child(x, SPack)))
    _ ->
      val c = collapse(v)
      list(0, leaves(t).length - 1).map(fn(i) (c, i))

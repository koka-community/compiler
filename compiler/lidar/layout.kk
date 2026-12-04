//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// Memory representations shared by typed IR queries, validation and code generation.
// Products are flattened and ordered with scanned words first, then raw fields by
// decreasing alignment. Sums have a tag and storage for their largest alternative; an
// alternative with raw fields starts after padding boxes (`sum-pads`), so that its raw fields
// follow every scanned word of the sum.
// Sizes and alignment currently assume 64-bit words.
module compiler/lidar/layout

import std/core/undiv
import std/data/sort
import compiler/lidar/syntax

// leaves of a product
pub fun leaves(t: vtype): list<vtype>
  match t
    VProd(fs) -> fs.flatmap(fn((_, f)) f.pretend-decreasing.leaves)
    VExists(_, b) -> b.leaves
    VUnit -> []
    VPtr -> [t]
    VSum -> [t]
    VRaw -> [t]
    VReuse -> [t]
    VCtx(_, a, b) -> [VPtr(a), VPtr(b)]
    VCell -> [t]
    VOrNull(b) -> b.leaves
    VToken -> []

pub fun is-enum(t: vtype): bool
  fun is-unit-t(s: vtype): bool
    match s
      VUnit -> True
      VProd(fs) -> fs.all(fn((_, f)) f.pretend-decreasing.is-unit-t)
      VExists(_, b) -> b.is-unit-t
      _ -> False
  match t
    VSum(ts) -> ts.length > 1 && ts.all(fn((_, s)) s.pretend-decreasing.is-unit-t)
    _ -> False

pub type ct
  CBox
  CPrim(rtype: raw-type)
  CUnit
  CEnum(size: enum-size)            // the width of the tag
  CProd(fields: list<(int,ct)>)     // leaves in memory order, with their position in the product
  CSum(alts: list<maybe<ct>>)       // the payload of each alternative (if not unit)
  CReuse                            // a reuse credit

pub type enum-size
  Enum8
  Enum16
  Enum32

pub fun enum-size/(==)(s1: enum-size, s2: enum-size): bool
  s1.enum-bytes == s2.enum-bytes

pub fun ct/(==)(c1: ct, c2: ct): bool
  match (c1, c2)
    (CBox, CBox) -> True
    (CPrim(r1), CPrim(r2)) -> r1 == r2
    (CUnit, CUnit) -> True
    (CEnum(s1), CEnum(s2)) -> s1 == s2
    (CProd(fs1), CProd(fs2)) -> fs1.length == fs2.length && zip(fs1, fs2).all(fn(((i1, f1), (i2, f2))) i1 == i2 && f1.pretend-decreasing == f2)
    (CSum(xs1), CSum(xs2)) -> xs1.length == xs2.length && zip(xs1, xs2).all fn((a1, a2)) match (a1, a2) { (Nothing, Nothing) -> True; (Just(x1), Just(x2)) -> x1.pretend-decreasing == x2; _ -> False }
    (CReuse, CReuse) -> True
    _ -> False

pub fun ct/show(c: ct): string
  match c
    CBox -> "CBox"
    CPrim(r) -> "CPrim " ++ r.raw-name
    CUnit -> "CUnit"
    CEnum(s) -> "CEnum Enum" ++ (8 * s.enum-bytes).show
    CProd(fs) -> "CProd [" ++ fs.map(fn((i, f)) "(" ++ i.show ++ "," ++ f.pretend-decreasing.show ++ ")").join(",") ++ "]"
    CSum(alts) -> "CSum [" ++ alts.map(fn(a) match a { Nothing -> "Nothing"; Just(x) -> "Just (" ++ x.pretend-decreasing.show ++ ")" }).join(",") ++ "]"
    CReuse -> "CReuse"

pub fun enum-bytes(size: enum-size): int
  match size
    Enum8 -> 1
    Enum16 -> 2
    Enum32 -> 4

// A uniform boxed shape can be distinguished by the pointer bit. Nothing means
// either a mixture of heap blocks and immediates or an opaque representation.
pub fun shape-is-heap(a: atype): maybe<bool>
  match a
    AUnit -> Just(False)
    ABox -> Just(True)
    ASum(Cons((_, t), ts)) ->
      match t.shape-is-heap
        Nothing -> Nothing
        Just(b) ->
          val bs = ts.map(fn((_, s)) s.pretend-decreasing.shape-is-heap)
          if bs.all(fn(m) match m { Just(b') -> b' == b; Nothing -> False }) then Just(b) else Nothing
    _ -> Nothing

// The layout of a type, with the leaves of a product in memory order.
pub fun layout(t: vtype): ct
  match t
    VRaw(r) -> CPrim(r)
    VExists(_, b) -> b.layout
    VReuse -> CReuse
    VSum(ts) | t.is-enum -> CEnum(enum-size(ts.length))
    VSum(ts) -> CSum(ts.map(fn((_, s)) match s.pretend-decreasing.layout { CUnit -> Nothing; c -> Just(c) }))
    VProd -> match t.leaves.map(fn(l) l.pretend-decreasing.layout)
               [] -> CUnit
               [c] -> c
               cts -> CProd(order-fields(cts.map-indexed(fn(i, c) (i, c))))
    VUnit -> CUnit
    VPtr -> CBox
    // Koka's `cctx`: `res` and the address of the hole, which is boxed as a value
    // (`kk_field_addr_t`), so duplicating and dropping it does nothing
    VCtx(_, a, b) -> VProd([(pos-field(0), VPtr(a)), (pos-field(1), VPtr(b))]).pretend-decreasing.layout
    // a cell is the pointer to its block
    VCell -> CBox
    VOrNull(b) -> b.layout
    VToken -> CUnit

// The niche of a layout: the leaf at a path of product positions that the dummy of a yield
// (`CGen.yieldedValue`) sets to a pattern that no valid value has: `ctx->kk_box_any` for a
// pointer, and all ones for the tag of an enum (`enumSize` keeps it free) or of a value sum
// (never a small integer tag). Without a niche, the layout is full: the dummy is a valid value.
pub fun niche(c: ct): maybe<(list<int>, ct)>
  match c
    CBox -> Just(([], c))
    CSum -> Just(([], c))
    CEnum -> Just(([], c))
    CProd(fs) -> fs.find-maybe fn((i, f))
                   match f.pretend-decreasing.niche
                     Just((path, leaf)) -> Just((Cons(i, path), leaf))
                     Nothing -> Nothing
    CPrim -> Nothing
    CUnit -> Nothing
    CReuse -> Nothing

// the tags are 0 to n-1; all ones stays free for the dummy of a yield (`niche`)
fun enum-size(n: int): enum-size
  if n <= 255 then Enum8
  elif n <= 65535 then Enum16
  else Enum32

// scanned fields first (pointers before mixed ones), then raw fields by decreasing alignment
// (so that small fields share a word, as in Koka); units take no space
pub fun order-fields(fs: list<(int,ct)>): list<(int,ct)>
  fun not-unit(c: ct): bool
    match c
      CUnit -> False
      _ -> True
  fs.filter(fn((_, c)) c.scan-of > 0 && !c.raw-of) ++
  fs.filter(fn((_, c)) c.scan-of > 0 && c.raw-of) ++
  fs.filter(fn((_, c)) c.scan-of == 0 && c.not-unit).sort(?(<) = fn((_, c1), (_, c2)) c1.size-align.snd > c2.size-align.snd)

pub fun scan-of(c: ct): int
  match c
    CBox -> 1
    CProd(fs) -> fs.map(fn((_, f)) f.pretend-decreasing.scan-of).sum
    CSum(alts) -> 1 + alts.map(fn(a) match a { Nothing -> 0; Just(x) -> x.pretend-decreasing.scan-of }).foldl(0, max)
    CPrim -> 0
    CUnit -> 0
    CEnum -> 0
    CReuse -> 0

// The number of padding boxes in front of each alternative of a sum: the scanned words of the
// sum that come before the alternative's own. An alternative with raw fields needs them, so that
// its raw fields do not overlap a scanned word; the others leave their unused scanned words to
// the null fill of `Inj`. A sum that Koka accepts as a value type has no padding.
pub fun sum-pads(alts: list<maybe<ct>>): list<int>
  val scan = alts.map(fn(a) match a { Nothing -> 0; Just(x) -> x.scan-of }).foldl(0, max)
  alts.map fn(a)
    match a
      Just(x) | x.raw-of -> scan - x.scan-of
      _ -> 0

fun raw-of(c: ct): bool
  match c
    CBox -> False
    CUnit -> False
    CProd(fs) -> fs.any(fn((_, f)) f.pretend-decreasing.raw-of)
    CSum(alts) -> alts.any(fn(a) match a { Nothing -> False; Just(x) -> x.pretend-decreasing.raw-of })
    CPrim -> True
    CEnum -> True
    CReuse -> True

// The size in bytes of the block of a box (checked by the C compiler where it is reused).
pub fun block-size(c: ct): int
  match c
    CUnit -> 8
    _ -> struct-size([(8, 4), c.size-align]).fst

pub fun size-align(c: ct): (int, int)
  match c
    CBox -> (8, 8)
    CReuse -> (8, 8)
    CUnit -> (4, 4)
    CEnum(size) -> { val n = size.enum-bytes; (n, n) }
    CPrim(p) -> { val n = p.prim-size; (n, n) }
    CProd(fs) -> struct-size(fs.map(fn((_, f)) f.pretend-decreasing.size-align))
    CSum(alts) ->
      val scan = c.scan-of - 1
      fun padded(p: int, sa: (int, int)): (int, int)
        if p > 0 then struct-size([(8 * p, 8), sa]) else sa
      val members = zip(alts, sum-pads(alts)).flatmap(fn((a, p)) match a { Nothing -> []; Just(x) -> [padded(p, x.pretend-decreasing.size-align)] })
                    ++ [if scan > 0 then (8 * scan, 8) else (4, 4)]
      val al = members.map(snd).foldl(0, max)
      val union = (align-up(members.map(fst).foldl(0, max), al), al)
      struct-size([(8, 8), union])

fun struct-size(fields: list<(int,int)>): (int, int)
  val al = fields.map(snd).foldl(1, max)
  val end = fields.foldl(0, fn(off, (size, a)) align-up(off, a) + size)
  (align-up(end, al), al)

pub fun field-offsets(fields: list<(int,int)>): list<int>
  fun go(off: int, fs: list<(int,int)>): list<int>
    match fs
      Nil -> Nil
      Cons((size, al), rest) ->
        val start = align-up(off, al)
        Cons(start, go(start + size, rest))
  go(0, fields)

fun align-up(n: int, a: int): int
  ((n + a - 1) / a) * a

fun prim-size(r: raw-type): int
  match r
    RInt(t) -> t.width.width-bits / 8
    RChar -> 4
    RFloat32 -> 4
    RFloat64 -> 8

// Every advertised scanned word must be a boxed word, at the start of the
// object. Counts alone are insufficient for products of mixed aggregates.
pub fun check-layout(c: ct): list<string>
  fun fields(fs: list<(int,ct)>): list<(int,ct)>
    zip(field-offsets(fs.map(fn((_, f)) f.size-align)), fs.map(snd))
  fun scanned(x: ct): list<int>
    match x
      CBox -> [0]
      CProd(fs) -> fields(fs).flatmap(fn((off, f)) f.pretend-decreasing.scanned.map(fn(i) off + i))
      CSum -> list(0, x.scan-of - 1).map(fn(i) 8 * i)
      _ -> []
  fun raw-ranges(x: ct): list<(int,int)>
    match x
      CProd(fs) -> fields(fs).flatmap(fn((off, f)) f.pretend-decreasing.raw-ranges.map(fn((i, n)) (off + i, n)))
      CSum(alts) -> zip(alts, sum-pads(alts)).flatmap(fn((a, p)) match a { Nothing -> []; Just(y) -> y.pretend-decreasing.raw-ranges.map(fn((i, n)) (8 + 8 * p + i, n)) })
      CBox -> []
      CUnit -> []
      _ -> [(0, x.size-align.fst)]
  val scan = c.scan-of
  val expected = list(0, scan - 1).map(fn(i) 8 * i)
  val sc = c.scanned
  val bad-prefix = sc.length != expected.length || zip(sc, expected).any(fn((a, b)) a != b)
                   || c.raw-ranges.any(fn((off, n)) off < 8 * scan && off + n > 0)
  val prefix-errs = if bad-prefix then ["invalid scanned prefix in " ++ c.show] else []
  val nested = match c
                 CProd(fs) -> fs.flatmap(fn((_, f)) f.pretend-decreasing.check-layout)
                 CSum(alts) -> alts.flatmap(fn(a) match a { Nothing -> []; Just(y) -> y.pretend-decreasing.check-layout })
                 _ -> []
  prefix-errs ++ nested

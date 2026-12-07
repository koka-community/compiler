//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// C names, declarations and runtime operations for the shared memory layouts.
// Struct names are hashes of their canonical layouts so modules agree on them.
module compiler/backend/typed/cgen/layout

import std/num/int64
import std/core/undiv
import std/data/sort
import compiler/common/name
import compiler/lidar/syntax
import compiler/lidar/layout

// the C name of a top-level value (Koka's own names are `kk_` names, see `cgen/koka`)
pub fun c-name(n: name): string
  "kt_" ++ encode(n.show)

pub fun encode(s: string): string
  fun enc(c: char): string
    if (c.is-alpha-num && c.int < 128) then c.string
    elif c == '_' then "__"
    elif c == '/' then "_s_"
    elif c == '-' then "_d_"
    elif c == '@' then "_a_"
    elif c == '.' then "_o_"
    else "_x" ++ hex(c.int) ++ "_"
  s.list.map(enc).join

// lowercase hexadecimal without padding, as Haskell's `showHex`
fun hex(i: int): string
  i.show-hex(use-capitals = False, pre = "")

pub fun ct-name(c: ct): string
  name-of(c, False)

fun canon-ct(c: ct): string
  name-of(c, True)

// The C name of a type, or with `canon` its name inside the canonical layout of a struct, which
// abbreviates the types that need no struct.
fun name-of(c: ct, canon: bool): string
  match c
    CBox -> if canon then "B" else "kk_box_t"
    CPrim(p) -> prim-name(p)
    CUnit -> if canon then "U" else "kk_unit_t"
    CEnum(size) | canon -> "E" ++ enum-bytes(size).show
    CEnum(Enum8) -> "uint8_t"
    CEnum(Enum16) -> "uint16_t"
    CEnum(Enum32) -> "uint32_t"
    CProd(fs) -> struct-name("P(" ++ fs.map(fn((i, f)) i.show ++ ":" ++ name-of(f.pretend-decreasing, True)).join(",") ++ ")")
    CSum(alts) -> struct-name("S[" ++ alts.map(fn(a) match a { Nothing -> "U"; Just(x) -> name-of(x.pretend-decreasing, True) }).join("|") ++ "]")
    CReuse -> "kk_reuse_t"

fun struct-name(canon: string): string
  "kt_s" ++ hex(fnv(canon))

// 64-bit FNV-1a, as an unsigned integer
pub fun fnv(s: string): int
  val basis = (14695981039346656037 - 18446744073709551616).int64   // 0xcbf29ce484222325 as a signed int64
  val prime = 1099511628211.int64
  s.list.foldl(basis, fn(h, c) xor(h, c.int.int64) * prime).uint

pub fun needs-rc(c: ct): bool
  c.scan-of > 0

// struct definitions

// the definitions of the structs used by a type, nested ones first
pub fun struct-defs(c: ct): list<(string,string)>
  val n = ct-name(c)
  match c
    CProd(fs) -> fs.flatmap(fn((_, f)) struct-defs(f.pretend-decreasing)) ++ [(n, prod-def(n, fs.map(fn((i, f)) ("f" ++ i.show, f))))]
    CSum(alts) -> alts.flatmap(fn(a) match a { Just(x) -> struct-defs(x.pretend-decreasing); Nothing -> [] }) ++ [(n, sum-def(n, alts, c.scan-of - 1))]
    _ -> []

fun guarded(n: string, body: string): string
  "#ifndef " ++ n ++ "_DEF\n#define " ++ n ++ "_DEF\n" ++ body ++ "#endif\n"

fun prod-def(n: string, fs: list<(string,ct)>): string
  guarded(n, "typedef struct " ++ n ++ " {\n" ++ fs.map(fn((f, c)) "  " ++ ct-name(c) ++ " " ++ f ++ ";\n").join ++ "} " ++ n ++ ";\n"
             ++ dup-drop-defs(n, fs.filter(fn((_, c)) needs-rc(c)).map(fn((f, c)) ("x." ++ f, c))))

fun sum-def(n: string, alts: list<maybe<ct>>, scan: int): string
  fun alt-type(c: ct, p: int): string
    if p > 0 then "struct { kk_box_t _pad[" ++ p.show ++ "]; " ++ ct-name(c) ++ " v; }" else ct-name(c)
  val members = zip(list(0, alts.length - 1), zip(alts, sum-pads(alts))).flatmap fn((i, (a, p)))
    match a
      Just(c) -> ["    " ++ alt-type(c, p) ++ " c" ++ i.show ++ ";\n"]
      Nothing -> []
  guarded(n, "typedef struct " ++ n ++ " {\n  kk_value_tag_t _tag;\n  union {\n"
             ++ members.join
             ++ (if scan > 0 then "    kk_box_t _fields[" ++ scan.show ++ "];\n" else "    int32_t _unused;\n")
             ++ "  } _cons;\n} " ++ n ++ ";\n"
             ++ dup-drop-defs(n, list(0, scan - 1).map(fn(i) ("x._cons._fields[" ++ i.show ++ "]", CBox))))

// the member of the union of a sum that holds alternative i, after its padding (`sum-pads`)
pub fun alt-member(alts: list<maybe<ct>>, i: int): string
  "c" ++ i.show ++ (if sum-pads(alts)[i].default(0) > 0 then ".v" else "")

// `_dup` is always inlined, as in Koka's C backend, which dups the fields one by one:
// on a cold path (the shared branch of `IsUnique`) clang would otherwise call it out
// of line, which passes the struct through the stack and enlarges the caller's frame.
fun dup-drop-defs(n: string, fs: list<(string,ct)>): string
  "static inline __attribute__((always_inline)) " ++ n ++ " " ++ n ++ "_dup(" ++ n ++ " x, kk_context_t* _ctx) {\n"
  ++ fs.map(fn((f, c)) "  " ++ dup-expr(c, f) ++ ";\n").join
  ++ "  return x;\n}\n"
  ++ "static inline __attribute__((always_inline)) void " ++ n ++ "_dup_n(" ++ n ++ " x, uint64_t n, kk_context_t* _ctx) {\n"
  ++ fs.flatmap(fn((f, c)) match dup-fun(c) { Just(dup) -> ["  " ++ dup ++ "_n(" ++ f ++ ",n,_ctx);\n"]; Nothing -> [] }).join
  ++ "}\n"
  ++ "static inline void " ++ n ++ "_drop(" ++ n ++ " x, kk_context_t* _ctx) {\n"
  ++ fs.map(fn((f, c)) "  " ++ drop-stmt(c, f) ++ "\n").join
  ++ "}\n"

// the functions that duplicate and drop a value of a C type, where it needs one
pub fun dup-fun(c: ct): maybe<string>
  match c
    CBox -> Just("kk_box_dup")
    CProd | needs-rc(c) -> Just(ct-name(c) ++ "_dup")
    CSum | needs-rc(c) -> Just(ct-name(c) ++ "_dup")
    _ -> Nothing   // raw values need none; credits are linear and never duplicated

pub fun drop-fun(c: ct): maybe<string>
  match c
    CBox -> Just("kk_box_drop")
    CReuse -> Just("kt_reuse_drop")
    CProd | needs-rc(c) -> Just(ct-name(c) ++ "_drop")
    CSum | needs-rc(c) -> Just(ct-name(c) ++ "_drop")
    _ -> Nothing

// the boxed fields of a C value `e` of a C type, as C expressions (those that `_dup` dups)
pub fun box-fields(c: ct, e: string): list<string>
  match c
    CBox -> [e]
    CProd(fs) -> fs.flatmap(fn((i, f)) box-fields(f.pretend-decreasing, e ++ ".f" ++ i.show))
    CSum -> list(0, c.scan-of - 2).map(fn(i) e ++ "._cons._fields[" ++ i.show ++ "]")
    _ -> []

pub fun dup-expr(c: ct, e: string): string
  match dup-fun(c)
    Just(f) -> f ++ "(" ++ e ++ ",_ctx)"
    Nothing -> e

pub fun drop-stmt(c: ct, e: string): string
  match drop-fun(c)
    Just(f) -> f ++ "(" ++ e ++ ",_ctx);"
    Nothing -> ""

// heap blocks of boxes

pub fun block-name(c: ct): string
  "kt_b" ++ hex(fnv("B:" ++ canon-ct(c)))

pub fun block-def(c: ct): (string,string)
  val n = block-name(c)
  val payload = match c
    CUnit -> ""
    _ -> " " ++ ct-name(c) ++ " p;"
  (n, guarded(n, "struct " ++ n ++ " { kk_block_t _block;" ++ payload ++ " };\n"))

// the offset and layout of each leaf of a payload, in the order of `leaves`
pub fun leaf-slots(c: ct): list<(int,ct)>
  match c
    CProd(fs) ->
      val offsets = field-offsets(fs.map(fn((_, f)) size-align(f)))
      zip(fs.map(fst), zip(offsets, fs.map(snd))).sort(?(<) = fn((i, _), (j, _)) i < j).map(snd)
    CUnit -> []
    _ -> [(0, c)]

fun prim-name(r: raw-type): string
  match r
    RChar -> "kk_char_t"
    RFloat64 -> "double"
    RFloat32 -> "float"
    RInt(t) -> match koka-width(t)
      WSize -> "kk_ssize_t"
      WPtr -> "intptr_t"
      _ -> raw-name(r) ++ "_t"

// the width of a raw integer type of Koka: the signed ones and `uint8`; the unsigned types wider
// than `uint8` are Lean's, and Koka's elaboration never produces them
fun koka-width(t: int-type): width
  match t
    IntType(Signed, w) -> w
    IntType(_, W8) -> W8
    _ -> impossible("compiler/backend/typed/cgen/layout: no Koka type for the raw type " ++ raw-name(RInt(t)))

// immediate boxing of raw values (as in Koka)
// the largest `KK_INTF_SIZE` at which Koka's box of a scalar may be a heap block (kklib's
// `box.h`), or `Nothing` if it may be one on every target
pub fun scalar-heap-size(r: raw-type): maybe<int>
  match r
    RFloat32 -> Just(4)
    RChar -> Just(4)
    RFloat64 -> Just(8)
    RInt(t) -> match koka-width(t)
      W8 -> Just(0)
      W16 -> Just(2)
      W32 -> Just(4)
      W64 -> Just(8)
      _ -> Nothing

pub fun prim-box(r: raw-type): (string,string)
  val base = match r
    RChar -> "kk_char"
    RFloat64 -> "kk_double"
    RFloat32 -> "kk_float"
    RInt(t) -> match koka-width(t)
      WSize -> "kk_ssize"
      WPtr -> "kk_intptr"
      _ -> "kk_" ++ raw-name(r)
  (base ++ "_box", base ++ "_unbox")

// The small free path requires a fixed allocation of at most 128 words and a kklib tag (`kk-tag`)
// of at most 0xFFC0, excluding runtime objects such as strings, vectors and arbitrary opaque boxes.
// Like the rest of the layout calculations, sizes here use 64-bit words.
pub fun shape-is-small(a: atype): div bool
  match a
    AUnit -> True
    ABox(v) -> block-size(layout(v)) <= 128 * 8
    ASum(ts) -> !ts.is-nil && ts.all(fn((i, b)) i >= 0 && i < 0xFFC0 && shape-is-small(b))
    _ -> False

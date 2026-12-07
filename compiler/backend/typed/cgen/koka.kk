//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

module compiler/backend/typed/cgen/koka

import std/core/undiv
import pretty/pprint
import compiler/common/name
import compiler/common/name-prim
import compiler/lidar/syntax
import compiler/lidar/layout
import compiler/backend/typed/cgen/layout

// kklib's tag of the alternative with index i of a boxed sum: kklib reserves tag 0 for
// `KK_TAG_INVALID`
pub fun kk-tag(i: int): int
  i + 1

// Koka's C names (see `backend/c/from-core`)
pub fun koka-name(n: name): string
  if n.is-qualified then "kk_" ++ ascii-encode(n.qualifier.show, True) ++ "_" ++ ascii-encode(n.unqualify.show, False)
  else ascii-encode(n.show, False)

pub fun koka-type-name(n: name): string
  koka-name(prepend-raw("@", n))

pub fun koka-local(n: name): string
  val s = ascii-encode(n.show, False)
  val bad = s.starts-with("kk_").is-just || s.is-empty || s.head-char.map(is-digit).default(False) || c-reserved.any(fn(r) r == s)
  if bad then "kkloc_" ++ s else s

val c-reserved: list<string> =
  ["bool","toString","arguments","eval","char","int","intptr_t","long","short","signed","size_t","ssize_t","intptr_t","uintptr_t","unsigned","uint8_t","double","auto","extern","float","goto","inline","restrict","sizeof","static","volatile","async","await","break","case","catch","class","continue","const","debugger","default","delete","do","else","finally","for","function","if","in","instanceof","new","return","register","switch","struct","this","throw","try","typeof","typedef","union","var","void","while","with","yield","class","enum","export","extends","import","super","errno","exception_info","or","timezone"]

// conversions between our C types and Koka's C types

pub val koka-prim-types: list<(name,string)> =
  [(nameTpInt,"kk_integer_t"),(nameTpString,"kk_string_t"),(nameTpBytes,"kk_bytes_t"),(nameTpVector,"kk_vector_t"),
   (nameTpEvv,"kk_evv_t"),(nameTpChar,"kk_char_t"),(nameTpSSizeT,"kk_ssize_t"),(nameTpIntPtrT,"intptr_t"),
   (nameTpFloat,"double"),(nameTpBool,"bool"),(nameTpUnit,"kk_unit_t"),(nameTpInt64,"int64_t"),(nameTpByte,"uint8_t"),
   (nameTpInt8,"int8_t"),(nameTpInt16,"int16_t"),(nameTpInt32,"int32_t"),(nameTpMarker,"int32_t"),
   (nameTpFloat32,"float"),(nameTpFloat16,"float"),(nameTpRef,"kk_ref_t"),(nameTpLocalVar,"kk_ref_t"),
   (nameTpBox,"kk_box_t"),(nameTpAny,"kk_box_t"),(nameTpReuse,"kk_reuse_t"),(nameTpFieldAddr,"kk_field_addr_t")]

fun lookup-prim(n: name): maybe<string>
  koka-prim-types.find(fn((m, _)) m == n).map(snd)

// Koka's C type of a builtin IR type
pub fun koka-prim-type(p: prim): string
  match p
    PInt -> "kk_integer_t"
    PString -> "kk_string_t"

pub fun to-koka(c: ct, kt: string, e: doc): doc
  if ct-name(c) == kt then e
  else match c
    CEnum -> "((".text |.| kt.text |.| ")(".text |.| e |.| "))".text
    CPrim -> "((".text |.| kt.text |.| ")(".text |.| e |.| "))".text
    _ -> "kt_pun(".text |.| kt.text |.| ",".text |.| e |.| ")".text

pub fun from-koka(kt: string, c: ct, e: doc): doc
  if ct-name(c) == kt then e
  else match c
    CEnum -> "((".text |.| ct-name(c).text |.| ")(".text |.| e |.| "))".text
    CPrim -> "((".text |.| ct-name(c).text |.| ")(".text |.| e |.| "))".text
    _ -> "kt_pun(".text |.| ct-name(c).text |.| ",".text |.| e |.| ")".text

// Koka passes type variables of its lazy internals at their instance (see `backend/c/box`)
pub fun extern-c-type(f: name, kt: ktype, t: vtype): string
  match (kt, t)
    (KBox, VPtr(ACon(n, _))) | unboxed-internals.any(fn(u) u == f) -> koka-k-type(KCon(n))
    _ -> koka-k-type(kt)

pub fun koka-k-type(kt: ktype): string
  match kt
    KCon(n) -> lookup-prim(n).default(koka-type-name(n))
    KBox -> "kk_box_t"
    KFun -> "kk_function_t"

val unboxed-internals: list<name> =
  [nameLazyEnter, nameLazyLeave, nameLazyIsWhnf, nameLazyPtrIsWhnf,
   nameDataTypePtrIsThreadShared, nameDataTypePtrIsUnique, nameLazyIndirectCompress]

fun is-ident(c: char): bool
  c.is-alpha-num || c == '_'

// the identifiers in a piece of C code
pub fun c-idents(s: string): list<string>
  fun go(cs: list<char>): list<string>
    match cs.drop-while(fn(c) !is-ident(c))
      Nil -> Nil
      cs' ->
        val (w, rest) = cs'.span(is-ident)
        Cons(w.string, go(rest.pretend-decreasing))
  go(s.list)

pub fun is-comment(fmt: string): bool
  match fmt.list.drop-while(fn(c) c == ' ')
    Cons('/', Cons('*', _)) -> True
    Nil -> True
    _ -> False

pub fun subst-format(fmt: string, args: list<doc>): doc
  fun go(cs: list<char>): doc
    match cs
      Nil -> empty
      Cons('\\', Cons('#', xs)) -> "#".text |.| go(xs)
      Cons('#', Cons(d, xs)) | d.is-digit && d != '0' ->
        val i = d.int - '1'.int
        (match args[i] { Just(a) -> "(".text |.| a |.| ")".text; Nothing -> "/*missing*/".text }) |.| go(xs)
      // Raw C newlines must not add indentation inside backslash-continued strings.
      Cons(x, xs) -> x.string.text |.| go(xs)
  go(fmt.list)

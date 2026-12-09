/*---------------------------------------------------------------------------
  Copyright 2026, Koka-Community Authors

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Typed LLVM IR AST using modern opaque pointers (`ptr`).
module llvm/ir

import std/core/undiv
import std/num/int64
import std/num/float64
import llvm/target

//---------------------------------------------------------------------------
// Types
//---------------------------------------------------------------------------

pub type ll-type
  TyVoid
  TyInt(bits: int)
  TyHalf
  TyBFloat
  TyFloat
  TyDouble
  TyFP128
  TyPtr(addr-space: int = 0)
  TyArray(len: int, elem: ll-type)
  TyVector(len: int, elem: ll-type, scalable: bool = False)
  TyStruct(fields: list<ll-type>, packed: bool = False)
  TyNamedStruct(name: string)
  TyFn(ret: ll-type, params: list<ll-type>, varargs: bool = False)
  TyLabel
  TyMetadata
  TyToken

pub val ty-i1: ll-type = TyInt(1)
pub val ty-i8: ll-type = TyInt(8)
pub val ty-i16: ll-type = TyInt(16)
pub val ty-i32: ll-type = TyInt(32)
pub val ty-i64: ll-type = TyInt(64)
pub val ty-i128: ll-type = TyInt(128)
pub val ty-ptr: ll-type = TyPtr(0)

pub fun ll-type/(==)(a: ll-type, b: ll-type): bool
  with pretend-no-div
  eq-type(a, b)

fun eq-type(a: ll-type, b: ll-type): div bool
  match (a, b)
    (TyVoid, TyVoid) -> True
    (TyInt(x), TyInt(y)) -> x == y
    (TyHalf, TyHalf) -> True
    (TyBFloat, TyBFloat) -> True
    (TyFloat, TyFloat) -> True
    (TyDouble, TyDouble) -> True
    (TyFP128, TyFP128) -> True
    (TyPtr(x), TyPtr(y)) -> x == y
    (TyArray(n1, e1), TyArray(n2, e2)) -> n1 == n2 && eq-type(e1, e2)
    (TyVector(n1, e1, s1), TyVector(n2, e2, s2)) -> n1 == n2 && s1 == s2 && eq-type(e1, e2)
    (TyStruct(fs1, p1), TyStruct(fs2, p2)) -> p1 == p2 && fs1.length == fs2.length && zip(fs1, fs2).all(fn((x, y)) eq-type(x, y))
    (TyNamedStruct(n1), TyNamedStruct(n2)) -> n1 == n2
    (TyFn(r1, ps1, v1), TyFn(r2, ps2, v2)) -> v1 == v2 && eq-type(r1, r2) && ps1.length == ps2.length && zip(ps1, ps2).all(fn((x, y)) eq-type(x, y))
    (TyLabel, TyLabel) -> True
    (TyMetadata, TyMetadata) -> True
    (TyToken, TyToken) -> True
    _ -> False

pub fun is-void(t: ll-type): bool
  match t
    TyVoid -> True
    _ -> False

pub fun is-int(t: ll-type): bool
  match t
    TyInt -> True
    _ -> False

pub fun is-fp(t: ll-type): bool
  match t
    TyHalf -> True
    TyBFloat -> True
    TyFloat -> True
    TyDouble -> True
    TyFP128 -> True
    _ -> False

pub fun is-ptr(t: ll-type): bool
  match t
    TyPtr -> True
    _ -> False

pub fun is-aggregate(t: ll-type): bool
  match t
    TyStruct -> True
    TyNamedStruct -> True
    TyArray -> True
    _ -> False

//---------------------------------------------------------------------------
// Linkage, visibility, calling conventions, and attributes
//---------------------------------------------------------------------------

pub type linkage
  External
  AvailableExternally
  LinkOnceAny
  LinkOnceODR
  WeakAny
  WeakODR
  Appending
  Internal
  Private
  ExternalWeak
  Common

pub fun linkage/(==)(a: linkage, b: linkage): bool
  match (a, b)
    (External, External) -> True
    (AvailableExternally, AvailableExternally) -> True
    (LinkOnceAny, LinkOnceAny) -> True
    (LinkOnceODR, LinkOnceODR) -> True
    (WeakAny, WeakAny) -> True
    (WeakODR, WeakODR) -> True
    (Appending, Appending) -> True
    (Internal, Internal) -> True
    (Private, Private) -> True
    (ExternalWeak, ExternalWeak) -> True
    (Common, Common) -> True
    _ -> False

pub type visibility
  VisDefault
  VisHidden
  VisProtected

pub fun visibility/(==)(a: visibility, b: visibility): bool
  match (a, b)
    (VisDefault, VisDefault) -> True
    (VisHidden, VisHidden) -> True
    (VisProtected, VisProtected) -> True
    _ -> False

pub type dll-storage
  DllDefault
  DllImport
  DllExport

pub type unnamed-addr
  UnnamedNone
  LocalUnnamedAddr
  UnnamedAddr

pub type calling-conv
  Ccc
  Fastcc
  Coldcc
  Swiftcc
  Win64cc
  SysV64cc
  PreserveMostcc
  PreserveAllcc
  Tailcc
  Customcc(id: int)

pub fun calling-conv/(==)(a: calling-conv, b: calling-conv): bool
  a.calling-conv-id == b.calling-conv-id

pub fun calling-conv-id(cc: calling-conv): int
  match cc
    Ccc -> 0
    Fastcc -> 8
    Coldcc -> 9
    Swiftcc -> 16
    PreserveMostcc -> 14
    PreserveAllcc -> 15
    Tailcc -> 18
    Win64cc -> 79
    SysV64cc -> 78
    Customcc(id) -> id

pub type attr
  AttrZeroExt
  AttrSignExt
  AttrInReg
  AttrSRet(ty: ll-type)
  AttrByVal(ty: ll-type)
  AttrByRef(ty: ll-type)
  AttrPreallocated(ty: ll-type)
  AttrInAlloca(ty: ll-type)
  AttrStructRet(ty: ll-type)
  AttrNoAlias
  AttrNoCapture
  AttrCapturesNone
  AttrNonNull
  AttrNoUndef
  AttrReadOnly
  AttrReadNone
  AttrWriteOnly
  AttrWritable
  AttrDeadOnUnwind
  AttrImmArg
  AttrReturned
  AttrAlign(bytes: int)
  AttrDereferenceable(bytes: int)
  AttrDereferenceableOrNull(bytes: int)
  AttrNoReturn
  AttrNoUnwind
  AttrWillReturn
  AttrAlwaysInline
  AttrNoInline
  AttrOptNone
  AttrOptSize
  AttrMinSize
  AttrCold
  AttrHot
  AttrNoRedZone
  AttrNoImplicitFloat
  AttrUwTable(sync: bool = True)
  AttrString(key: string, value: string = "")

pub fun attr/(==)(a: attr, b: attr): bool
  match (a, b)
    (AttrZeroExt, AttrZeroExt) -> True
    (AttrSignExt, AttrSignExt) -> True
    (AttrInReg, AttrInReg) -> True
    (AttrSRet(t1), AttrSRet(t2)) -> t1 == t2
    (AttrByVal(t1), AttrByVal(t2)) -> t1 == t2
    (AttrByRef(t1), AttrByRef(t2)) -> t1 == t2
    (AttrPreallocated(t1), AttrPreallocated(t2)) -> t1 == t2
    (AttrInAlloca(t1), AttrInAlloca(t2)) -> t1 == t2
    (AttrStructRet(t1), AttrStructRet(t2)) -> t1 == t2
    (AttrNoAlias, AttrNoAlias) -> True
    (AttrNoCapture, AttrNoCapture) -> True
    (AttrCapturesNone, AttrCapturesNone) -> True
    (AttrNonNull, AttrNonNull) -> True
    (AttrNoUndef, AttrNoUndef) -> True
    (AttrReadOnly, AttrReadOnly) -> True
    (AttrReadNone, AttrReadNone) -> True
    (AttrWriteOnly, AttrWriteOnly) -> True
    (AttrWritable, AttrWritable) -> True
    (AttrDeadOnUnwind, AttrDeadOnUnwind) -> True
    (AttrImmArg, AttrImmArg) -> True
    (AttrReturned, AttrReturned) -> True
    (AttrAlign(x), AttrAlign(y)) -> x == y
    (AttrDereferenceable(x), AttrDereferenceable(y)) -> x == y
    (AttrDereferenceableOrNull(x), AttrDereferenceableOrNull(y)) -> x == y
    (AttrNoReturn, AttrNoReturn) -> True
    (AttrNoUnwind, AttrNoUnwind) -> True
    (AttrWillReturn, AttrWillReturn) -> True
    (AttrAlwaysInline, AttrAlwaysInline) -> True
    (AttrNoInline, AttrNoInline) -> True
    (AttrOptNone, AttrOptNone) -> True
    (AttrOptSize, AttrOptSize) -> True
    (AttrMinSize, AttrMinSize) -> True
    (AttrCold, AttrCold) -> True
    (AttrHot, AttrHot) -> True
    (AttrNoRedZone, AttrNoRedZone) -> True
    (AttrNoImplicitFloat, AttrNoImplicitFloat) -> True
    (AttrUwTable(s1), AttrUwTable(s2)) -> s1 == s2
    (AttrString(k1, v1), AttrString(k2, v2)) -> k1 == k2 && v1 == v2
    _ -> False

//---------------------------------------------------------------------------
// Constants and values
//---------------------------------------------------------------------------

pub type ll-const
  CInt(bits: int, value: int64)
  CBigInt(bits: int, words: list<int64>)   // little-endian 64-bit limbs for >64-bit ints (e.g. i128)
  CFloat(value: float64)
  CDouble(value: float64)
  CNull(ty: ll-type)
  CUndef(ty: ll-type)
  CPoison(ty: ll-type)
  CZeroInit(ty: ll-type)
  CArray(elem-ty: ll-type, elems: list<ll-const>)
  CVector(elem-ty: ll-type, elems: list<ll-const>)
  CStruct(ty: ll-type, fields: list<ll-const>)
  CBytes(data: bytes, null-terminated: bool = True)
  CGlobalRef(name: string, ty: ll-type)
  CCast(op: cast-op, src: ll-const, dst-ty: ll-type)
  CGep(inbounds: bool, elem-ty: ll-type, base: ll-const, indices: list<ll-const>)

pub type ll-val
  ValConst(c: ll-const)
  ValLocal(id: int, name: string, ty: ll-type)
  ValGlobal(name: string, ty: ll-type)

pub fun const-type(c: ll-const): ll-type
  match c
    CInt(bits, _) -> TyInt(bits)
    CBigInt(bits, _) -> TyInt(bits)
    CFloat -> TyFloat
    CDouble -> TyDouble
    CNull(t) -> t
    CUndef(t) -> t
    CPoison(t) -> t
    CZeroInit(t) -> t
    CArray(elem, xs) -> TyArray(xs.length, elem)
    CVector(elem, xs) -> TyVector(xs.length, elem)
    CStruct(t, _) -> t
    CBytes(bs, z) -> TyArray(bs.length + (if z then 1 else 0), ty-i8)
    CGlobalRef(_, t) -> t
    CCast(_, _, dst) -> dst
    CGep -> ty-ptr

pub fun val-type(v: ll-val): ll-type
  match v
    ValConst(c) -> c.const-type
    ValLocal(_, _, t) -> t
    ValGlobal(_, t) -> t

//---------------------------------------------------------------------------
// Instructions and terminators
//---------------------------------------------------------------------------

pub type bin-op
  OpAdd
  OpSub
  OpMul
  OpUDiv
  OpSDiv
  OpURem
  OpSRem
  OpShl
  OpLShr
  OpAShr
  OpAnd
  OpOr
  OpXor
  OpFAdd
  OpFSub
  OpFMul
  OpFDiv
  OpFRem

pub type wrap-flags
  WrapFlags(nuw: bool = False, nsw: bool = False)

pub type cast-op
  CastTrunc
  CastZExt
  CastSExt
  CastFPTrunc
  CastFPExt
  CastFPToUI
  CastFPToSI
  CastUIToFP
  CastSIToFP
  CastPtrToInt
  CastIntToPtr
  CastBitCast

pub type icmp-pred
  ICmpEq
  ICmpNe
  ICmpUGt
  ICmpUGe
  ICmpULt
  ICmpULe
  ICmpSGt
  ICmpSGe
  ICmpSLt
  ICmpSLe

pub type fcmp-pred
  FCmpFalse
  FCmpOEq
  FCmpOGt
  FCmpOGe
  FCmpOLt
  FCmpOLe
  FCmpONe
  FCmpOrd
  FCmpUno
  FCmpUEq
  FCmpUGt
  FCmpUGe
  FCmpULt
  FCmpULe
  FCmpUNe
  FCmpTrue

pub type tail-kind
  TailNone
  Tail
  MustTail
  NoTail

pub type ll-instr
  IBinOp(res: ll-val, op: bin-op, lhs: ll-val, rhs: ll-val, flags: wrap-flags = WrapFlags())
  IFNeg(res: ll-val, operand: ll-val)
  ICast(res: ll-val, op: cast-op, src: ll-val, dst-ty: ll-type)
  IICmp(res: ll-val, pred: icmp-pred, lhs: ll-val, rhs: ll-val)
  IFCmp(res: ll-val, pred: fcmp-pred, lhs: ll-val, rhs: ll-val)
  ISelect(res: ll-val, cond: ll-val, tval: ll-val, fval: ll-val)
  IPhi(res: ll-val, ty: ll-type, incoming: list<(ll-val, int)>)
  IAlloca(res: ll-val, alloc-ty: ll-type, count: maybe<ll-val> = Nothing, align: int = 0)
  ILoad(res: ll-val, load-ty: ll-type, ptr: ll-val, align: int = 0, is-volatile: bool = False)
  IStore(val': ll-val, ptr: ll-val, align: int = 0, is-volatile: bool = False)
  IGep(res: ll-val, elem-ty: ll-type, base: ll-val, indices: list<ll-val>, inbounds: bool = True)
  IExtractValue(res: ll-val, agg: ll-val, indices: list<int>)
  IInsertValue(res: ll-val, agg: ll-val, elt: ll-val, indices: list<int>)
  IExtractElement(res: ll-val, vec: ll-val, idx: ll-val)
  IInsertElement(res: ll-val, vec: ll-val, elt: ll-val, idx: ll-val)
  ICall(
    res: maybe<ll-val>,
    cc: calling-conv,
    ret-attrs: list<attr>,
    fn-ty: ll-type,
    callee: ll-val,
    args: list<(ll-val, list<attr>)>,
    fn-attrs: list<attr> = [],
    tail: tail-kind = TailNone
  )
  IFreeze(res: ll-val, operand: ll-val)

pub type ll-term
  TRetVoid
  TRet(value: ll-val)
  TBr(target-block: int)
  TCondBr(cond: ll-val, true-block: int, false-block: int)
  TSwitch(value: ll-val, default-block: int, cases: list<(ll-const, int)>)
  TUnreachable

//---------------------------------------------------------------------------
// Module structure
//---------------------------------------------------------------------------

pub struct ll-block
  id: int
  name: string
  instrs: list<ll-instr>
  term: ll-term

pub struct ll-param
  id: int
  name: string
  ty: ll-type
  attrs: list<attr>

pub struct ll-fn
  name: string
  ret-ty: ll-type
  ret-attrs: list<attr>
  params: list<ll-param>
  varargs: bool = False
  linkage: linkage = External
  visibility: visibility = VisDefault
  dll-storage: dll-storage = DllDefault
  dso-local: bool = False
  unnamed-addr: unnamed-addr = UnnamedNone
  calling-conv: calling-conv = Ccc
  attrs: list<attr> = []
  section: maybe<string> = Nothing
  align: int = 0
  gc: maybe<string> = Nothing
  blocks: list<ll-block> = []     // empty => declaration

pub fun is-declaration(f: ll-fn): bool
  f.blocks.is-nil

pub fun fn-type(f: ll-fn): ll-type
  TyFn(f.ret-ty, f.params.map(_.ty), f.varargs)

pub struct ll-global
  name: string
  ty: ll-type
  init: maybe<ll-const> = Nothing   // Nothing => external declaration
  is-constant: bool = False
  linkage: linkage = External
  visibility: visibility = VisDefault
  dll-storage: dll-storage = DllDefault
  dso-local: bool = False
  unnamed-addr: unnamed-addr = UnnamedNone
  align: int = 0
  section: maybe<string> = Nothing
  thread-local: bool = False

pub struct ll-named-type
  name: string
  body: maybe<ll-type>              // Nothing => opaque struct

pub struct ll-module
  name: string
  source-filename: string
  target: target
  named-types: list<ll-named-type> = []
  globals: list<ll-global> = []
  functions: list<ll-fn> = []

//---------------------------------------------------------------------------
// Size / alignment queries over LLVM types under a target data layout
//---------------------------------------------------------------------------

pub fun align-up(n: int, a: int): int
  if a <= 1 then n else ((n + a - 1) / a) * a

pub fun ll-size-align(tgt: target, defs: list<ll-named-type>, t: ll-type): (int, int)
  with pretend-no-div
  size-align-go(tgt, defs, t)

fun size-align-go(tgt: target, defs: list<ll-named-type>, t: ll-type): div (int, int)
  match t
    TyVoid -> (0, 1)
    TyInt(bits) ->
      val bytes = max(1, (bits + 7) / 8)
      val al = if bytes <= 1 then 1
               elif bytes <= 2 then 2
               elif bytes <= 4 then 4
               elif bytes <= 8 then 8
               else 16
      (bytes, al)
    TyHalf -> (2, 2)
    TyBFloat -> (2, 2)
    TyFloat -> (4, 4)
    TyDouble -> (8, 8)
    TyFP128 -> (16, 16)
    TyPtr -> (tgt.pointer-bytes, tgt.pointer-align)
    TyArray(n, elem) ->
      val (es, ea) = size-align-go(tgt, defs, elem)
      (n * align-up(es, ea), ea)
    TyVector(n, elem, _) ->
      val (es, _) = size-align-go(tgt, defs, elem)
      val total = n * es
      val al = if total <= 1 then 1 elif total <= 2 then 2 elif total <= 4 then 4 elif total <= 8 then 8 else 16
      (total, al)
    TyStruct(fs, packed) ->
      if packed then
        (fs.map(fn(f) size-align-go(tgt, defs, f).fst).sum, 1)
      else
        val sas = fs.map(fn(f) size-align-go(tgt, defs, f))
        val al = sas.map(snd).foldl(1, max)
        val end = sas.foldl(0, fn(off, (s, a)) align-up(off, a) + s)
        (align-up(end, al), al)
    TyNamedStruct(n) ->
      match defs.find(fn(d) d.name == n)
        Just(d) -> match d.body
          Just(b) -> size-align-go(tgt, defs, b)
          Nothing -> (0, 1)
        Nothing -> (0, 1)
    _ -> (0, 1)

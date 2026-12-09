/*---------------------------------------------------------------------------
  Copyright 2026, Koka-Community Authors

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Effectful builder for LLVM IR modules and functions.
module llvm/builder

import std/core/undiv
import std/num/int64
import std/num/float64
import llvm/target
import llvm/ir

//---------------------------------------------------------------------------
// Module builder effect
//---------------------------------------------------------------------------

pub effect ll-mod
  fun mod-target(): target
  fun add-named-type(nt: ll-named-type): ()
  fun add-global(g: ll-global): ()
  fun add-fn(f: ll-fn): ()
  fun mod-fresh-id(pre: string): string

struct mod-state
  target: target
  named-types: list<ll-named-type>
  globals: list<ll-global>
  functions: list<ll-fn>
  next-id: int

pub fun build-module(name: string, tgt: target = host-target(), source-filename: string = "", action: () -> <ll-mod|e> ()): e ll-module
  var st := ModState(tgt, [], [], [], 0)
  with handler
    fun mod-target() st.target
    fun add-named-type(nt)
      val cur = st.named-types
      st := st(named-types = Cons(nt, cur))
    fun add-global(g)
      val cur = st.globals
      st := st(globals = Cons(g, cur))
    fun add-fn(f)
      val cur = st.functions
      st := st(functions = Cons(f, cur))
    fun mod-fresh-id(pre)
      val i = st.next-id
      st := st(next-id = i + 1)
      pre ++ "." ++ i.show
  action()
  LlModule(name, if source-filename.is-empty then name else source-filename, tgt, st.named-types.reverse, st.globals.reverse, st.functions.reverse)

pub fun define-struct(name: string, fields: list<ll-type>, packed: bool = False): ll-mod ll-type
  add-named-type(LlNamedType(name, Just(TyStruct(fields, packed))))
  TyNamedStruct(name)

pub fun declare-opaque-struct(name: string): ll-mod ll-type
  add-named-type(LlNamedType(name, Nothing))
  TyNamedStruct(name)

pub fun define-global(
  name: string,
  ty: ll-type,
  init: maybe<ll-const> = Nothing,
  is-constant: bool = False,
  linkage: linkage = External,
  visibility: visibility = VisDefault,
  unnamed-addr: unnamed-addr = UnnamedNone,
  align: int = 0
): ll-mod ll-val
  add-global(LlGlobal(name, ty, init, is-constant, linkage, visibility, DllDefault, False, unnamed-addr, align))
  ValGlobal(name, ty-ptr)

pub fun define-cstring(content: string, name: string = ""): ll-mod (ll-val, ll-type)
  val actual = if name.is-empty then mod-fresh-id(".str") else name
  val c = CBytes(content.bytes, True)
  val ty = c.const-type
  add-global(LlGlobal(actual, ty, Just(c), is-constant = True, linkage = Private, unnamed-addr = UnnamedAddr, align = 1))
  (ValGlobal(actual, ty-ptr), ty)

pub fun declare-fn(
  name: string,
  ret-ty: ll-type,
  params: list<(ll-type, list<attr>)>,
  ret-attrs: list<attr> = [],
  varargs: bool = False,
  cc: calling-conv = Ccc,
  attrs: list<attr> = []
): ll-mod ll-val
  val ll-ps = params.map-indexed(fn(i, (t, pas)) LlParam(i, "", t, pas))
  add-fn(LlFn(name, ret-ty, ret-attrs, ll-ps, varargs, External, VisDefault, DllDefault, False, UnnamedNone, cc, attrs))
  ValGlobal(name, ty-ptr)

//---------------------------------------------------------------------------
// Function builder effect
//---------------------------------------------------------------------------

pub effect ll-fn-build
  fun fn-target(): target
  fun fresh-local(name: string, ty: ll-type): ll-val
  fun new-block(name: string = ""): int
  fun current-block(): int
  fun switch-block(bb: int): ()
  fun emit-instr(instr: ll-instr): ()
  fun terminate(term: ll-term): ()
  fun block-terminated(bb: int): bool
  // Add incoming edges to a `phi` created earlier: a loop header's `phi` names values defined later in the loop.
  fun add-phi-incoming(phi: ll-val, incoming: list<(ll-val, int)>): ()

struct block-buf
  id: int
  name: string
  instrs-rev: list<ll-instr>
  term: maybe<ll-term>

struct fn-state
  next-local: int
  next-block: int
  cur-block: int
  blocks: list<block-buf>

pub fun define-fn(
  name: string,
  ret-ty: ll-type,
  params: list<(string, ll-type, list<attr>)>,
  ret-attrs: list<attr> = [],
  varargs: bool = False,
  linkage: linkage = External,
  visibility: visibility = VisDefault,
  cc: calling-conv = Ccc,
  attrs: list<attr> = [],
  dso-local: bool = False,
  action: (list<ll-val>) -> <ll-fn-build,ll-mod|e> ()
): <ll-mod|e> ll-val
  val ll-ps = params.map-indexed(fn(i, (pn, pt, pas)) LlParam(i, pn, pt, pas))
  val param-vals = ll-ps.map(fn(p) ValLocal(p.ll-param/id, p.ll-param/name, p.ty))
  val entry = BlockBuf(0, "entry", [], Nothing)
  var st := FnState(ll-ps.length, 1, 0, [entry])
  fun update-block(bid: int, f: block-buf -> block-buf): _ ()
    val bs = st.blocks.map(fn(b) if b.block-buf/id == bid then f(b) else b)
    st := st(blocks = bs)
  with handler
    fun fn-target() mod-target()
    fun fresh-local(lname, ty)
      val id = st.next-local
      st := st(next-local = id + 1)
      ValLocal(id, lname, ty)
    fun new-block(bname: string)
      val bid = st.next-block
      val cur = st.blocks
      val actual = if bname.is-empty then "bb" ++ bid.show else bname
      st := st(next-block = bid + 1, blocks = Cons(BlockBuf(bid, actual, [], Nothing), cur))
      bid
    fun current-block() st.cur-block
    fun switch-block(bb) st := st(cur-block = bb)
    fun emit-instr(ins)
      val cur = st.cur-block
      update-block(cur, fn(b) b(instrs-rev = Cons(ins, b.instrs-rev)))
    fun terminate(t)
      val cur = st.cur-block
      update-block(cur, fn(b) b(term = Just(t)))
    fun block-terminated(bb)
      st.blocks.find(fn(b) b.block-buf/id == bb).map(fn(b) b.term.is-just).default(False)
    fun add-phi-incoming(phi, incoming)
      fun patch(ins: ll-instr): ll-instr
        match (ins, phi)
          (IPhi(res as ValLocal(rid), ty, inc), ValLocal(pid)) | rid == pid -> IPhi(res, ty, inc ++ incoming)
          _ -> ins
      st := st(blocks = st.blocks.map(fn(b) b(instrs-rev = b.instrs-rev.map(patch))))
  action(param-vals)
  val default-term = if ret-ty.is-void then TRetVoid else TUnreachable
  val final-blocks = st.blocks.reverse.map fn(b)
    LlBlock(b.block-buf/id, b.block-buf/name, b.instrs-rev.reverse, b.term.default(default-term))
  add-fn(LlFn(name, ret-ty, ret-attrs, ll-ps, varargs, linkage, visibility, DllDefault, dso-local, UnnamedNone, cc, attrs, Nothing, 0, Nothing, final-blocks))
  ValGlobal(name, ty-ptr)

//---------------------------------------------------------------------------
// Instruction helpers
//---------------------------------------------------------------------------

fun emit-bin(op: bin-op, lhs: ll-val, rhs: ll-val, name: string = "", flags: wrap-flags = WrapFlags()): ll-fn-build ll-val
  val r = fresh-local(name, lhs.val-type)
  emit-instr(IBinOp(r, op, lhs, rhs, flags))
  r

pub fun ll-add(lhs: ll-val, rhs: ll-val, name: string = "", nsw: bool = False, nuw: bool = False): ll-fn-build ll-val
  emit-bin(OpAdd, lhs, rhs, name, WrapFlags(nuw, nsw))

pub fun ll-sub(lhs: ll-val, rhs: ll-val, name: string = "", nsw: bool = False, nuw: bool = False): ll-fn-build ll-val
  emit-bin(OpSub, lhs, rhs, name, WrapFlags(nuw, nsw))

pub fun ll-mul(lhs: ll-val, rhs: ll-val, name: string = "", nsw: bool = False, nuw: bool = False): ll-fn-build ll-val
  emit-bin(OpMul, lhs, rhs, name, WrapFlags(nuw, nsw))

pub fun ll-udiv(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpUDiv, lhs, rhs, name)

pub fun ll-sdiv(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpSDiv, lhs, rhs, name)

pub fun ll-urem(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpURem, lhs, rhs, name)

pub fun ll-srem(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpSRem, lhs, rhs, name)

pub fun ll-shl(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpShl, lhs, rhs, name)

pub fun ll-lshr(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpLShr, lhs, rhs, name)

pub fun ll-ashr(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpAShr, lhs, rhs, name)

pub fun ll-and(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpAnd, lhs, rhs, name)

pub fun ll-or(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpOr, lhs, rhs, name)

pub fun ll-xor(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpXor, lhs, rhs, name)

pub fun ll-fadd(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpFAdd, lhs, rhs, name)

pub fun ll-fsub(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpFSub, lhs, rhs, name)

pub fun ll-fmul(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpFMul, lhs, rhs, name)

pub fun ll-fdiv(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpFDiv, lhs, rhs, name)

pub fun ll-frem(lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  emit-bin(OpFRem, lhs, rhs, name)

pub fun ll-fneg(x: ll-val, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, x.val-type)
  emit-instr(IFNeg(r, x))
  r

pub fun ll-cast(op: cast-op, x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, dst)
  emit-instr(ICast(r, op, x, dst))
  r

pub fun ll-trunc(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastTrunc, x, dst, name)

pub fun ll-zext(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastZExt, x, dst, name)

pub fun ll-sext(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastSExt, x, dst, name)

pub fun ll-fptrunc(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastFPTrunc, x, dst, name)

pub fun ll-fpext(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastFPExt, x, dst, name)

pub fun ll-ptrtoint(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  ll-cast(CastPtrToInt, x, dst, name)

pub fun ll-inttoptr(x: ll-val, dst: ll-type = ty-ptr, name: string = ""): ll-fn-build ll-val
  ll-cast(CastIntToPtr, x, dst, name)

pub fun ll-bitcast(x: ll-val, dst: ll-type, name: string = ""): ll-fn-build ll-val
  if x.val-type == dst then x
  else ll-cast(CastBitCast, x, dst, name)

pub fun ll-icmp(pred: icmp-pred, lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty-i1)
  emit-instr(IICmp(r, pred, lhs, rhs))
  r

pub fun ll-fcmp(pred: fcmp-pred, lhs: ll-val, rhs: ll-val, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty-i1)
  emit-instr(IFCmp(r, pred, lhs, rhs))
  r

pub fun ll-select(cond: ll-val, tval: ll-val, fval: ll-val, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, tval.val-type)
  emit-instr(ISelect(r, cond, tval, fval))
  r

pub fun ll-phi(ty: ll-type, incoming: list<(ll-val, int)>, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty)
  emit-instr(IPhi(r, ty, incoming))
  r

pub fun ll-alloca(ty: ll-type, count: maybe<ll-val> = Nothing, align: int = 0, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty-ptr)
  emit-instr(IAlloca(r, ty, count, align))
  r

pub fun ll-load(ty: ll-type, ptr: ll-val, align: int = 0, is-volatile: bool = False, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty)
  emit-instr(ILoad(r, ty, ptr, align, is-volatile))
  r

pub fun ll-store(value: ll-val, ptr: ll-val, align: int = 0, is-volatile: bool = False): ll-fn-build ()
  emit-instr(IStore(value, ptr, align, is-volatile))

pub fun ll-gep(elem-ty: ll-type, base: ll-val, indices: list<ll-val>, inbounds: bool = True, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, ty-ptr)
  emit-instr(IGep(r, elem-ty, base, indices, inbounds))
  r

pub fun ll-extract-value(agg: ll-val, indices: list<int>, elem-ty: ll-type, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, elem-ty)
  emit-instr(IExtractValue(r, agg, indices))
  r

pub fun ll-insert-value(agg: ll-val, elt: ll-val, indices: list<int>, name: string = ""): ll-fn-build ll-val
  val r = fresh-local(name, agg.val-type)
  emit-instr(IInsertValue(r, agg, elt, indices))
  r

pub fun ll-call(
  ret-ty: ll-type,
  callee: ll-val,
  args: list<(ll-val, list<attr>)>,
  param-tys: list<ll-type> = [],
  varargs: bool = False,
  cc: calling-conv = Ccc,
  ret-attrs: list<attr> = [],
  fn-attrs: list<attr> = [],
  tail: tail-kind = TailNone,
  name: string = ""
): ll-fn-build maybe<ll-val>
  val ptys = if param-tys.is-nil then args.map(fn((v, _)) v.val-type) else param-tys
  val fty = TyFn(ret-ty, ptys, varargs)
  val res = if ret-ty.is-void then Nothing else Just(fresh-local(name, ret-ty))
  emit-instr(ICall(res, cc, ret-attrs, fty, callee, args, fn-attrs, tail))
  res

pub fun ll-ret-void(): ll-fn-build ()
  terminate(TRetVoid)

pub fun ll-ret(v: ll-val): ll-fn-build ()
  terminate(TRet(v))

pub fun ll-br(target-block: int): ll-fn-build ()
  terminate(TBr(target-block))

pub fun ll-cond-br(cond: ll-val, true-block: int, false-block: int): ll-fn-build ()
  terminate(TCondBr(cond, true-block, false-block))

pub fun ll-switch(value: ll-val, default-block: int, cases: list<(ll-const, int)>): ll-fn-build ()
  terminate(TSwitch(value, default-block, cases))

pub fun ll-unreachable(): ll-fn-build ()
  terminate(TUnreachable)

//---------------------------------------------------------------------------
// Constant helpers
//---------------------------------------------------------------------------

pub fun ci1(b: bool): ll-val
  ValConst(CInt(1, if b then 1.int64 else 0.int64))

pub fun ci8(n: int): ll-val
  ValConst(CInt(8, n.int64))

pub fun ci16(n: int): ll-val
  ValConst(CInt(16, n.int64))

pub fun ci32(n: int): ll-val
  ValConst(CInt(32, n.int64))

pub fun int64/ci64(n: int64): ll-val
  ValConst(CInt(64, n))

pub fun int/ci64(n: int): ll-val
  ValConst(CInt(64, n.int64))

pub fun cf32(f: float64): ll-val
  ValConst(CFloat(f))

pub fun cf64(f: float64): ll-val
  ValConst(CDouble(f))

pub fun cnull(t: ll-type = ty-ptr): ll-val
  ValConst(CNull(t))

pub fun cundef(t: ll-type): ll-val
  ValConst(CUndef(t))

pub fun czero(t: ll-type): ll-val
  ValConst(CZeroInit(t))

/*---------------------------------------------------------------------------
  Copyright 2026, Koka-Community Authors

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Textual LLVM IR (`.ll`) printer for debugging and verification.
module llvm/printer

import std/core/undiv
import std/num/int64
import std/num/float64
import llvm/target
import llvm/ir

fun quote-name(pre: string, s: string): string
  fun ok-char(c: char): bool
    c.is-alpha-num || c == '_' || c == '.' || c == '$' || c == '-'
  if !s.is-empty && !s.head-char.map(is-digit).default(False) && s.list.all(ok-char) then
    pre ++ s
  else
    pre ++ "\"" ++ escape-llvm-str(s) ++ "\""

fun escape-llvm-str(s: string): string
  s.list.map(fn(c)
    val n = c.int
    if n >= 0x20 && n <= 0x7e && c != '"' && c != '\\' then c.string
    else "\\" ++ n.show-hex(2, use-capitals = True, pre = "")
  ).join

fun escape-bytes(bs: bytes, null-term: bool): string
  val escaped = bs.list.map(fn(b)
    if b >= 0x20 && b <= 0x7e && b != '"'.int && b != '\\'.int then b.char.string
    else "\\" ++ b.show-hex(2, use-capitals = True, pre = "")
  ).join
  "c\"" ++ escaped ++ (if null-term then "\\00" else "") ++ "\""

pub fun pp-type(t: ll-type): string
  with pretend-no-div
  pp-type-go(t)

fun pp-type-go(t: ll-type): div string
  match t
    TyVoid -> "void"
    TyInt(bits) -> "i" ++ bits.show
    TyHalf -> "half"
    TyBFloat -> "bfloat"
    TyFloat -> "float"
    TyDouble -> "double"
    TyFP128 -> "fp128"
    TyPtr(0) -> "ptr"
    TyPtr(aspace) -> "ptr addrspace(" ++ aspace.show ++ ")"
    TyArray(n, e) -> "[" ++ n.show ++ " x " ++ pp-type-go(e) ++ "]"
    TyVector(n, e, scalable) -> "<" ++ (if scalable then "vscale x " else "") ++ n.show ++ " x " ++ pp-type-go(e) ++ ">"
    TyStruct(fs, packed) ->
      val inner = "{ " ++ fs.map(pp-type-go).join(", ") ++ " }"
      if packed then "<" ++ inner ++ ">" else inner
    TyNamedStruct(n) -> quote-name("%", n)
    TyFn(ret, ps, va) ->
      val pstrs = ps.map(pp-type-go) ++ (if va then ["..."] else [])
      pp-type-go(ret) ++ " (" ++ pstrs.join(", ") ++ ")"
    TyLabel -> "label"
    TyMetadata -> "metadata"
    TyToken -> "token"

pub fun pp-attr(a: attr): string
  match a
    AttrZeroExt -> "zeroext"
    AttrSignExt -> "signext"
    AttrInReg -> "inreg"
    AttrSRet(t) -> "sret(" ++ pp-type(t) ++ ")"
    AttrByVal(t) -> "byval(" ++ pp-type(t) ++ ")"
    AttrByRef(t) -> "byref(" ++ pp-type(t) ++ ")"
    AttrPreallocated(t) -> "preallocated(" ++ pp-type(t) ++ ")"
    AttrInAlloca(t) -> "inalloca(" ++ pp-type(t) ++ ")"
    AttrStructRet(t) -> "sret(" ++ pp-type(t) ++ ")"
    AttrNoAlias -> "noalias"
    AttrNoCapture -> "nocapture"
    AttrCapturesNone -> "captures(none)"
    AttrNonNull -> "nonnull"
    AttrNoUndef -> "noundef"
    AttrReadOnly -> "readonly"
    AttrReadNone -> "readnone"
    AttrWriteOnly -> "writeonly"
    AttrWritable -> "writable"
    AttrDeadOnUnwind -> "dead_on_unwind"
    AttrImmArg -> "immarg"
    AttrReturned -> "returned"
    AttrAlign(n) -> "align " ++ n.show
    AttrDereferenceable(n) -> "dereferenceable(" ++ n.show ++ ")"
    AttrDereferenceableOrNull(n) -> "dereferenceable_or_null(" ++ n.show ++ ")"
    AttrNoReturn -> "noreturn"
    AttrNoUnwind -> "nounwind"
    AttrWillReturn -> "willreturn"
    AttrAlwaysInline -> "alwaysinline"
    AttrNoInline -> "noinline"
    AttrOptNone -> "optnone"
    AttrOptSize -> "optsize"
    AttrMinSize -> "minsize"
    AttrCold -> "cold"
    AttrHot -> "hot"
    AttrNoRedZone -> "noredzone"
    AttrNoImplicitFloat -> "noimplicitfloat"
    AttrUwTable(sync) -> if sync then "uwtable(sync)" else "uwtable"
    AttrString(k, v) -> if v.is-empty then "\"" ++ escape-llvm-str(k) ++ "\"" else "\"" ++ escape-llvm-str(k) ++ "\"=\"" ++ escape-llvm-str(v) ++ "\""

fun pp-attrs(xs: list<attr>): string
  if xs.is-nil then "" else " " ++ xs.map(pp-attr).join(" ")

fun pp-linkage(l: linkage): string
  match l
    External -> ""
    AvailableExternally -> "available_externally "
    LinkOnceAny -> "linkonce "
    LinkOnceODR -> "linkonce_odr "
    WeakAny -> "weak "
    WeakODR -> "weak_odr "
    Appending -> "appending "
    Internal -> "internal "
    Private -> "private "
    ExternalWeak -> "extern_weak "
    Common -> "common "

fun pp-visibility(v: visibility): string
  match v
    VisDefault -> ""
    VisHidden -> "hidden "
    VisProtected -> "protected "

fun pp-dll(d: dll-storage): string
  match d
    DllDefault -> ""
    DllImport -> "dllimport "
    DllExport -> "dllexport "

fun pp-unnamed(u: unnamed-addr): string
  match u
    UnnamedNone -> ""
    LocalUnnamedAddr -> "local_unnamed_addr "
    UnnamedAddr -> "unnamed_addr "

fun pp-cc(cc: calling-conv): string
  match cc
    Ccc -> ""
    Fastcc -> "fastcc "
    Coldcc -> "coldcc "
    Swiftcc -> "swiftcc "
    Win64cc -> "win64cc "
    SysV64cc -> "x86_64_sysvcc "
    PreserveMostcc -> "preserve_mostcc "
    PreserveAllcc -> "preserve_allcc "
    Tailcc -> "tailcc "
    Customcc(id) -> "cc " ++ id.show ++ " "

fun pp-cast(op: cast-op): string
  match op
    CastTrunc -> "trunc"
    CastZExt -> "zext"
    CastSExt -> "sext"
    CastFPTrunc -> "fptrunc"
    CastFPExt -> "fpext"
    CastFPToUI -> "fptoui"
    CastFPToSI -> "fptosi"
    CastUIToFP -> "uitofp"
    CastSIToFP -> "sitofp"
    CastPtrToInt -> "ptrtoint"
    CastIntToPtr -> "inttoptr"
    CastBitCast -> "bitcast"

fun pp-const-val(c: ll-const): string
  with pretend-no-div
  pp-const-go(c)

fun pp-float-bits(f: float64, is-double: bool): string
  val d = if is-double then f else f.float32.float64
  val bits = d.float64-to-bits
  "0x" ++ bits.uint.show-hex(16, use-capitals = True, pre = "")

fun pp-const-go(c: ll-const): div string
  match c
    CInt(1, v) -> if v == 0.int64 then "false" else "true"
    CInt(_, v) -> v.show
    CBigInt(_, words) ->
      val total = words.map-indexed(fn(i, w) w.uint * 2.pow(64 * i)).sum
      total.show
    CFloat(f) -> pp-float-bits(f, False)
    CDouble(f) -> pp-float-bits(f, True)
    CNull -> "null"
    CUndef -> "undef"
    CPoison -> "poison"
    CZeroInit -> "zeroinitializer"
    CArray(et, elems) -> "[" ++ elems.map(fn(e) pp-type(et) ++ " " ++ pp-const-go(e)).join(", ") ++ "]"
    CVector(et, elems) -> "<" ++ elems.map(fn(e) pp-type(et) ++ " " ++ pp-const-go(e)).join(", ") ++ ">"
    CStruct(ty, fields) ->
      val body = "{ " ++ fields.map(fn(f) pp-type(f.const-type) ++ " " ++ pp-const-go(f)).join(", ") ++ " }"
      match ty
        TyStruct(_, True) -> "<" ++ body ++ ">"
        _ -> body
    CBytes(bs, z) -> escape-bytes(bs, z)
    CGlobalRef(n, _) -> quote-name("@", n)
    CCast(op, src, dst) -> pp-cast(op) ++ " (" ++ pp-type(src.const-type) ++ " " ++ pp-const-go(src) ++ " to " ++ pp-type(dst) ++ ")"
    CGep(ib, et, base, idxs) ->
      val ib-s = if ib then " inbounds" else ""
      "getelementptr" ++ ib-s ++ " (" ++ pp-type(et) ++ ", " ++ pp-type(base.const-type) ++ " " ++ pp-const-go(base) ++ ", "
        ++ idxs.map(fn(i) pp-type(i.const-type) ++ " " ++ pp-const-go(i)).join(", ") ++ ")"

fun local-ref(id: int, name: string): string
  if name.is-empty then "%v" ++ id.show
  else quote-name("%", name ++ "." ++ id.show)

fun pp-val(v: ll-val): string
  match v
    ValConst(c) -> pp-const-val(c)
    ValLocal(id, n, _) -> local-ref(id, n)
    ValGlobal(n, _) -> quote-name("@", n)

fun pp-typed-val(v: ll-val): string
  pp-type(v.val-type) ++ " " ++ pp-val(v)

fun block-label(blocks: list<ll-block>, bid: int): string
  match blocks.find(fn(b) b.ll-block/id == bid)
    Just(b) -> b.name
    Nothing -> "bb" ++ bid.show

fun pp-binop(op: bin-op): string
  match op
    OpAdd -> "add"
    OpSub -> "sub"
    OpMul -> "mul"
    OpUDiv -> "udiv"
    OpSDiv -> "sdiv"
    OpURem -> "urem"
    OpSRem -> "srem"
    OpShl -> "shl"
    OpLShr -> "lshr"
    OpAShr -> "ashr"
    OpAnd -> "and"
    OpOr -> "or"
    OpXor -> "xor"
    OpFAdd -> "fadd"
    OpFSub -> "fsub"
    OpFMul -> "fmul"
    OpFDiv -> "fdiv"
    OpFRem -> "frem"

fun pp-icmp(p: icmp-pred): string
  match p
    ICmpEq -> "eq"
    ICmpNe -> "ne"
    ICmpUGt -> "ugt"
    ICmpUGe -> "uge"
    ICmpULt -> "ult"
    ICmpULe -> "ule"
    ICmpSGt -> "sgt"
    ICmpSGe -> "sge"
    ICmpSLt -> "slt"
    ICmpSLe -> "sle"

fun pp-fcmp(p: fcmp-pred): string
  match p
    FCmpFalse -> "false"
    FCmpOEq -> "oeq"
    FCmpOGt -> "ogt"
    FCmpOGe -> "oge"
    FCmpOLt -> "olt"
    FCmpOLe -> "ole"
    FCmpONe -> "one"
    FCmpOrd -> "ord"
    FCmpUno -> "uno"
    FCmpUEq -> "ueq"
    FCmpUGt -> "ugt"
    FCmpUGe -> "uge"
    FCmpULt -> "ult"
    FCmpULe -> "ule"
    FCmpUNe -> "une"
    FCmpTrue -> "true"

fun pp-instr(blocks: list<ll-block>, ins: ll-instr): string
  match ins
    IBinOp(res, op, lhs, rhs, flags) ->
      val nuw = if flags.nuw then " nuw" else ""
      val nsw = if flags.nsw then " nsw" else ""
      pp-val(res) ++ " = " ++ pp-binop(op) ++ nuw ++ nsw ++ " " ++ pp-typed-val(lhs) ++ ", " ++ pp-val(rhs)
    IFNeg(res, op) ->
      pp-val(res) ++ " = fneg " ++ pp-typed-val(op)
    ICast(res, op, src, dst) ->
      pp-val(res) ++ " = " ++ pp-cast(op) ++ " " ++ pp-typed-val(src) ++ " to " ++ pp-type(dst)
    IICmp(res, pred, lhs, rhs) ->
      pp-val(res) ++ " = icmp " ++ pp-icmp(pred) ++ " " ++ pp-typed-val(lhs) ++ ", " ++ pp-val(rhs)
    IFCmp(res, pred, lhs, rhs) ->
      pp-val(res) ++ " = fcmp " ++ pp-fcmp(pred) ++ " " ++ pp-typed-val(lhs) ++ ", " ++ pp-val(rhs)
    ISelect(res, cond, tv, fv) ->
      pp-val(res) ++ " = select " ++ pp-typed-val(cond) ++ ", " ++ pp-typed-val(tv) ++ ", " ++ pp-typed-val(fv)
    IPhi(res, ty, incoming) ->
      val pairs = incoming.map(fn((v, bid)) "[ " ++ pp-val(v) ++ ", " ++ quote-name("%", block-label(blocks, bid)) ++ " ]").join(", ")
      pp-val(res) ++ " = phi " ++ pp-type(ty) ++ " " ++ pairs
    IAlloca(res, ty, cnt, align) ->
      val cnt-s = match cnt { Just(c) -> ", " ++ pp-typed-val(c); Nothing -> "" }
      val al-s = if align > 0 then ", align " ++ align.show else ""
      pp-val(res) ++ " = alloca " ++ pp-type(ty) ++ cnt-s ++ al-s
    ILoad(res, ty, p, align, vol) ->
      val vol-s = if vol then "volatile " else ""
      val al-s = if align > 0 then ", align " ++ align.show else ""
      pp-val(res) ++ " = load " ++ vol-s ++ pp-type(ty) ++ ", " ++ pp-typed-val(p) ++ al-s
    IStore(v, p, align, vol) ->
      val vol-s = if vol then "volatile " else ""
      val al-s = if align > 0 then ", align " ++ align.show else ""
      "store " ++ vol-s ++ pp-typed-val(v) ++ ", " ++ pp-typed-val(p) ++ al-s
    IGep(res, et, base, idxs, ib) ->
      val ib-s = if ib then " inbounds" else ""
      val idx-s = idxs.map(fn(i) ", " ++ pp-typed-val(i)).join
      pp-val(res) ++ " = getelementptr" ++ ib-s ++ " " ++ pp-type(et) ++ ", " ++ pp-typed-val(base) ++ idx-s
    IExtractValue(res, agg, idxs) ->
      pp-val(res) ++ " = extractvalue " ++ pp-typed-val(agg) ++ ", " ++ idxs.map(show).join(", ")
    IInsertValue(res, agg, elt, idxs) ->
      pp-val(res) ++ " = insertvalue " ++ pp-typed-val(agg) ++ ", " ++ pp-typed-val(elt) ++ ", " ++ idxs.map(show).join(", ")
    IExtractElement(res, vec, idx) ->
      pp-val(res) ++ " = extractelement " ++ pp-typed-val(vec) ++ ", " ++ pp-typed-val(idx)
    IInsertElement(res, vec, elt, idx) ->
      pp-val(res) ++ " = insertelement " ++ pp-typed-val(vec) ++ ", " ++ pp-typed-val(elt) ++ ", " ++ pp-typed-val(idx)
    ICall(res, cc, rattrs, fty, callee, args, fattrs, tail) ->
      val tail-s = match tail { TailNone -> ""; Tail -> "tail "; MustTail -> "musttail "; NoTail -> "notail " }
      val assign = match res { Just(r) -> pp-val(r) ++ " = "; Nothing -> "" }
      val (rty, varargs) = match fty { TyFn(r, _, va) -> (r, va); _ -> (TyVoid, False) }
      val fty-s = if varargs then pp-type(fty) ++ " " else pp-type(rty) ++ " "
      val arg-s = args.map(fn((v, pas)) pp-type(v.val-type) ++ pp-attrs(pas) ++ " " ++ pp-val(v)).join(", ")
      assign ++ tail-s ++ "call " ++ pp-cc(cc) ++ (if rattrs.is-nil then "" else rattrs.map(pp-attr).join(" ") ++ " ")
        ++ fty-s ++ pp-val(callee) ++ "(" ++ arg-s ++ ")" ++ pp-attrs(fattrs)
    IFreeze(res, op) ->
      pp-val(res) ++ " = freeze " ++ pp-typed-val(op)

fun pp-term(blocks: list<ll-block>, t: ll-term): string
  match t
    TRetVoid -> "ret void"
    TRet(v) -> "ret " ++ pp-typed-val(v)
    TBr(bid) -> "br label " ++ quote-name("%", block-label(blocks, bid))
    TCondBr(c, tb, fb) -> "br " ++ pp-typed-val(c) ++ ", label " ++ quote-name("%", block-label(blocks, tb)) ++ ", label " ++ quote-name("%", block-label(blocks, fb))
    TSwitch(v, defb, cases) ->
      val cs = cases.map(fn((c, bid)) pp-type(c.const-type) ++ " " ++ pp-const-val(c) ++ ", label " ++ quote-name("%", block-label(blocks, bid))).join(" ")
      "switch " ++ pp-typed-val(v) ++ ", label " ++ quote-name("%", block-label(blocks, defb)) ++ " [ " ++ cs ++ " ]"
    TUnreachable -> "unreachable"

fun pp-named-type(nt: ll-named-type): string
  val body = match nt.body
    Just(t) -> pp-type(t)
    Nothing -> "opaque"
  quote-name("%", nt.name) ++ " = type " ++ body

fun pp-global(g: ll-global): string
  val dso = if g.dso-local then "dso_local " else ""
  val tl = if g.thread-local then "thread_local " else ""
  val kind = if g.is-constant then "constant " else "global "
  val init = match g.init
    Just(c) -> pp-type(g.ty) ++ " " ++ pp-const-val(c)
    Nothing -> pp-type(g.ty)
  val al = if g.align > 0 then ", align " ++ g.align.show else ""
  val sec = match g.section { Just(s) -> ", section \"" ++ escape-llvm-str(s) ++ "\""; Nothing -> "" }
  quote-name("@", g.name) ++ " = " ++ pp-linkage(g.linkage) ++ pp-visibility(g.visibility) ++ pp-dll(g.dll-storage)
    ++ dso ++ tl ++ pp-unnamed(g.unnamed-addr) ++ kind ++ init ++ sec ++ al

fun pp-fn(f: ll-fn): string
  val decl = f.is-declaration
  val kw = if decl then "declare " else "define "
  val dso = if f.dso-local then "dso_local " else ""
  val rattrs = if f.ret-attrs.is-nil then "" else f.ret-attrs.map(pp-attr).join(" ") ++ " "
  val pstrs = f.params.map fn(p)
    val pname = if decl then "" else " " ++ local-ref(p.ll-param/id, p.name)
    pp-type(p.ty) ++ pp-attrs(p.attrs) ++ pname
  val all-ps = pstrs ++ (if f.varargs then ["..."] else [])
  val sec = match f.section { Just(s) -> " section \"" ++ escape-llvm-str(s) ++ "\""; Nothing -> "" }
  val al = if f.align > 0 then " align " ++ f.align.show else ""
  val gc-s = match f.gc { Just(g) -> " gc \"" ++ escape-llvm-str(g) ++ "\""; Nothing -> "" }
  val hdr = kw ++ pp-linkage(f.linkage) ++ pp-visibility(f.visibility) ++ pp-dll(f.dll-storage) ++ dso
    ++ pp-cc(f.calling-conv) ++ rattrs ++ pp-type(f.ret-ty) ++ " " ++ quote-name("@", f.name)
    ++ "(" ++ all-ps.join(", ") ++ ")" ++ pp-unnamed(f.unnamed-addr) ++ pp-attrs(f.attrs) ++ sec ++ al ++ gc-s
  if decl then hdr
  else
    val bbs = f.blocks.map fn(b)
      val body = b.instrs.map(fn(i) "  " ++ pp-instr(f.blocks, i)) ++ ["  " ++ pp-term(f.blocks, b.term)]
      b.name ++ ":\n" ++ body.join("\n")
    hdr ++ " {\n" ++ bbs.join("\n") ++ "\n}"

pub fun print-ir(m: ll-module): string
  val hdr = [
    "; ModuleID = '" ++ m.name ++ "'",
    "source_filename = \"" ++ escape-llvm-str(m.source-filename) ++ "\"",
    "target datalayout = \"" ++ m.target.data-layout ++ "\"",
    "target triple = \"" ++ m.target.triple ++ "\""
  ]
  val sections = [
    hdr,
    m.named-types.map(pp-named-type),
    m.globals.map(pp-global),
    m.functions.map(pp-fn)
  ].filter(fn(xs) !xs.is-nil)
  sections.map(fn(xs) xs.join("\n")).join("\n\n") ++ "\n"

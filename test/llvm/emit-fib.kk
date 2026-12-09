// Builds a module with a recursive `fib`, a counting loop with a `phi`, and calls to `printf`, and prints it as LLVM assembly.
// Check: `clang -x ir <output> -o fib && ./fib` prints `fib(0) = 0` through `fib(10) = 55`.
module test/llvm/emit-fib

import std/num/int64
import llvm/ir
import llvm/builder
import llvm/printer

fun fib-module(): ll-module
  build-module("fib", action = fn()
    val printf = declare-fn("printf", ty-i32, [(ty-ptr, [])], varargs = True)
    val (fmt, _) = define-cstring("fib(%d) = %lld\n")
    val fib = define-fn("fib", ty-i64, [("n", ty-i64, [])], action = fn(ps: list<ll-val>)
      val n = ps.head.default(ci64(0))
      val small = ll-icmp(ICmpSLt, n, ci64(2), name = "small")
      val bb-base = new-block("base")
      val bb-rec = new-block("rec")
      ll-cond-br(small, bb-base, bb-rec)
      switch-block(bb-base)
      ll-ret(n)
      switch-block(bb-rec)
      val n1 = ll-sub(n, ci64(1), name = "n1")
      val n2 = ll-sub(n, ci64(2), name = "n2")
      val f1 = ll-call(ty-i64, ValGlobal("fib", ty-ptr), [(n1, [])]).default(ci64(0))
      val f2 = ll-call(ty-i64, ValGlobal("fib", ty-ptr), [(n2, [])]).default(ci64(0))
      ll-ret(ll-add(f1, f2, name = "sum"))
    )
    define-fn("main", ty-i32, [], action = fn(_)
      val entry = current-block()
      val bb-loop = new-block("loop")
      val bb-done = new-block("done")
      ll-br(bb-loop)
      switch-block(bb-loop)
      val i = ll-phi(ty-i32, [(ci32(0), entry)], name = "i")
      val i64 = ll-sext(i, ty-i64, name = "i64")
      val r = ll-call(ty-i64, fib, [(i64, [])]).default(ci64(0))
      ll-call(ty-i32, printf, [(fmt, []), (i, []), (r, [])], param-tys = [ty-ptr], varargs = True).ignore
      val next = ll-add(i, ci32(1), name = "next")
      val more = ll-icmp(ICmpSLe, next, ci32(10), name = "more")
      ll-cond-br(more, bb-loop, bb-done)
      add-phi-incoming(i, [(next, bb-loop)])
      switch-block(bb-done)
      ll-ret(ci32(0))
    ).ignore
  )

fun main()
  print(print-ir(fib-module()))

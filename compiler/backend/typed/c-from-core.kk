//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// C generation through the typed backend: Core to lowered typed IR to C.
module compiler/backend/typed/c-from-core

import compiler/common/name
import compiler/common/syntax
import compiler/kind/newtypes
import compiler/core/core
import compiler/lidar/syntax
import compiler/lidar/pretty
import compiler/backend/typed/typed
import compiler/backend/typed/elab/foreign
import compiler/backend/typed/cgen/cgen

// The printed lowered IR, the diagnostics, and the C header and source, unless validation or C
// generation failed. Warnings (such as FIP diagnostics) are advisory, like the frontend's FIP
// warnings; errors invalidate the lowering boundary.
pub fun typed-c-from-core(build-type: build-type, source-dir: string, enable-reuse: bool, check-all: bool, nt: newtypes, import-cores: list<core>, core: core): <div,exn> (string, list<string>, either<string,(string,string)>)
  val (tprog, errors, warnings) = typed-from-core(enable-reuse, check-all, nt, foreign-of(build-type, source-dir, core), import-cores, 1000000, core)
  val diagnostics = (errors ++ warnings).map(fn((phase, msg)) "typed " ++ phase ++ ": " ++ msg)
  val result = if errors.is-cons then Left("typed backend validation failed; C generation stopped")
               else
                 // An inline import (whose inlined code the module calls) need not be in the closure                 // of `imports`, which follows the source imports, but its header is needed all the same.
                 val closure = import-cores.map(fn(c) c.coreName)
                 val extra = core.imports.map(fn(i) i.importName).filter(fn(n) !closure.any(fn(m) m == n))
                 val (hdr, csrc, errs) = cgen-module(Cenv(core.coreName, closure ++ extra), tprog)
                 if errs.is-cons then Left("typed C generation failed: " ++ errs.join("\n")) else Right((hdr, csrc))
  (tprog.ppr ++ "\n", diagnostics, result)

pub fun typed-c-main(main-name: string, stack-size: int, prog-name: name, entry-name: name): string
  cgen-main(main-name, stack-size, prog-name, entry-name)

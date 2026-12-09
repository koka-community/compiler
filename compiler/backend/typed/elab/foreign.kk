//---------------------------------------------------------------------------
// Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
//
// This is free software; you can redistribute it and/or modify it under the
// terms of the Apache License, Version 2.0. A copy of the License can be
// found in the LICENSE file at the root of this distribution.
//---------------------------------------------------------------------------

// The C code of a module's `extern include` and `extern import` declarations, as the C backend
// includes it (`backend/c/from-core`).
module compiler/backend/typed/elab/foreign

import compiler/common/file
import compiler/common/syntax
import compiler/core/core
import compiler/lidar/syntax

pub fun foreign-of(build-type: build-type, source-dir: string, core: core): foreign
  val exts = core.externals
  fun inline(key: string, ext: external): list<string>
    match external-import-lookup(build-type, key, ext)
      Just(content) -> [content.trim-left]
      Nothing -> []
  fun include(ext: external): list<string>
    match external-import-lookup(build-type, "include", ext)
      Just(p) | p.starts-with("<").is-just -> ["#include " ++ p]
      Just(p) | source-dir.is-empty -> ["#include \"" ++ p ++ "\""]
      Just(p) -> ["#include \"" ++ source-dir.normalize-with('/') ++ "/" ++ p ++ "\""]
      Nothing -> []
  Foreign(exts.flatmap(fn(x) inline("header-include-inline", x)),
          exts.flatmap(fn(x) inline("header-end-include-inline", x)),
          exts.flatmap(include) ++ exts.flatmap(fn(x) inline("include-inline", x)))

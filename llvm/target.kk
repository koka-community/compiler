/*---------------------------------------------------------------------------
  Copyright 2026, Koka-Community Authors

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Target triples, data layouts, and ABI properties for supported platforms.
module llvm/target

pub type arch
  ArchX86_64
  ArchAArch64
  ArchWasm32

pub type os
  OsDarwin
  OsLinux
  OsWindows
  OsWasi
  OsUnknown

pub type env
  EnvGnu
  EnvMusl
  EnvMsvc
  EnvNone

pub struct target
  arch: arch
  os: os
  env: env
  triple: string
  data-layout: string
  pointer-bytes: int
  pointer-align: int
  little-endian: bool = True

pub fun arch/(==)(a: arch, b: arch): bool
  match (a, b)
    (ArchX86_64, ArchX86_64) -> True
    (ArchAArch64, ArchAArch64) -> True
    (ArchWasm32, ArchWasm32) -> True
    _ -> False

pub fun os/(==)(a: os, b: os): bool
  match (a, b)
    (OsDarwin, OsDarwin) -> True
    (OsLinux, OsLinux) -> True
    (OsWindows, OsWindows) -> True
    (OsWasi, OsWasi) -> True
    (OsUnknown, OsUnknown) -> True
    _ -> False

pub fun env/(==)(a: env, b: env): bool
  match (a, b)
    (EnvGnu, EnvGnu) -> True
    (EnvMusl, EnvMusl) -> True
    (EnvMsvc, EnvMsvc) -> True
    (EnvNone, EnvNone) -> True
    _ -> False

pub fun target-arm64-darwin(): target
  Target(
    arch = ArchAArch64,
    os = OsDarwin,
    env = EnvNone,
    triple = "arm64-apple-macosx15.0.0",
    data-layout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32",
    pointer-bytes = 8,
    pointer-align = 8
  )

pub fun target-x86_64-darwin(): target
  Target(
    arch = ArchX86_64,
    os = OsDarwin,
    env = EnvNone,
    triple = "x86_64-apple-macosx15.0.0",
    data-layout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    pointer-bytes = 8,
    pointer-align = 8
  )

pub fun target-x86_64-linux(): target
  Target(
    arch = ArchX86_64,
    os = OsLinux,
    env = EnvGnu,
    triple = "x86_64-unknown-linux-gnu",
    data-layout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    pointer-bytes = 8,
    pointer-align = 8
  )

pub fun target-aarch64-linux(): target
  Target(
    arch = ArchAArch64,
    os = OsLinux,
    env = EnvGnu,
    triple = "aarch64-unknown-linux-gnu",
    data-layout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32",
    pointer-bytes = 8,
    pointer-align = 8
  )

pub fun target-x86_64-windows(): target
  Target(
    arch = ArchX86_64,
    os = OsWindows,
    env = EnvMsvc,
    triple = "x86_64-pc-windows-msvc",
    data-layout = "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    pointer-bytes = 8,
    pointer-align = 8
  )

pub fun target-wasm32-wasi(): target
  Target(
    arch = ArchWasm32,
    os = OsWasi,
    env = EnvNone,
    triple = "wasm32-unknown-wasi",
    data-layout = "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20",
    pointer-bytes = 4,
    pointer-align = 4
  )

pub fun target-wasm32(): target
  Target(
    arch = ArchWasm32,
    os = OsUnknown,
    env = EnvNone,
    triple = "wasm32-unknown-unknown",
    data-layout = "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20",
    pointer-bytes = 4,
    pointer-align = 4
  )

extern prim-host-os(): string
  c inline "kk_os_name(kk_context())"
  js inline "\"unknown\""

extern prim-host-arch(): string
  c inline "kk_cpu_arch(kk_context())"
  js inline "\"unknown\""

pub fun host-target(): target
  val os-name = prim-host-os()
  val cpu = prim-host-arch()
  match (os-name, cpu)
    ("macos", "arm64") -> target-arm64-darwin()
    ("macos", "x64") -> target-x86_64-darwin()
    ("linux", "arm64") -> target-aarch64-linux()
    ("linux", "x64") -> target-x86_64-linux()
    ("windows", "x64") -> target-x86_64-windows()
    ("wasi", _) -> target-wasm32-wasi()
    _ -> target-x86_64-linux()

pub fun pointer-bits(t: target): int
  t.pointer-bytes * 8

pub fun is-darwin(t: target): bool
  t.os == OsDarwin

pub fun is-windows(t: target): bool
  t.os == OsWindows

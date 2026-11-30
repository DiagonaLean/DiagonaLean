/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import Lean.Replay

/-! # Replaying the library through the kernel

Run by CI, after the library is built, as `lake env lean --run scripts/CheckKernel.lean [ROOT]`,
where `ROOT` is the repository root and defaults to the current directory. It replays every
declaration of the modules `DiagonaLean` and `DiagonaLean.*`, those of `ROOT/DiagonaLean.lean` and
the `.lean` files under `ROOT/DiagonaLean/`, through Lean's kernel,
from the built `.olean` files, as the toolchain's `leanchecker` (formerly `lean4checker`) does for
one module, so a declaration added without the kernel, by `debug.skipKernelTC` or by a metaprogram
that edits the environment, is reported. The replay checks types and proofs, not compiled code.

`leanchecker` replays each module on top of its own imports, and the one of Lean v4.36.0 crashes
with a segmentation fault when one process replays several modules (`leanchecker DiagonaLean`);
one process per module loads Mathlib once per module, which took more than ten minutes with eight
processes on a laptop. This script loads the modules that the library imports from other packages
once, with all their parts, as `leanchecker` does, and replays the declarations of all library
modules on top of them, in about fifteen seconds. The replay adds each declaration after the ones
it uses, so the order of the modules does not matter. The `.olean` files are found on the search
path (`LEAN_PATH`, which `lake env` sets). The fixture `scripts/kernel-fixture`, a theorem added
with `debug.skipKernelTC`, must be rejected (`scripts/check-kernel-fixture.sh`).
-/

open Lean

/-- The modules of the library under the root `root`: `DiagonaLean` and the modules of the
`.lean` files under `root/DiagonaLean/`. -/
def libraryModules (root : System.FilePath) : IO (Array Name) := do
  let paths ← (root / "DiagonaLean").walkDir
  let mods := paths.filterMap fun p =>
    if p.extension == some "lean" then
      let rel := (p.withExtension "").toString.drop (root.toString.length + 1)
      some ((rel.toString.splitOn "/").foldl (fun n c => n.str c) .anonymous)
    else none
  return mods.push `DiagonaLean

/-- The data files of the module `m`: its `.olean` and, if they exist, its server and private
parts, from the most public to the most private. -/
def dataFiles (m : Name) : IO (Array System.FilePath) := do
  let file ← findOLean m
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName file
    if ← f.pathExists then files := files.push f
  return files

/-- Replays the declarations of every library module under the root given as the first argument
on top of the modules they import from other packages, and returns `1` if the kernel rejects one.
Reading `.olean` files is `unsafe`; the script is outside the library, which the metaprogram check
covers. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods ← libraryModules (args.headD ".")
  let library : NameSet := mods.foldl (·.insert ·) {}
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let parts ← readModuleDataParts (← dataFiles m)
    let some (main, _) := parts[0]? | throw <| IO.userError s!"no data for {m}"
    imports := imports ++ main.imports.filter (!library.contains ·.module)
    let some (priv, _) := parts.back? | throw <| IO.userError s!"no data for {m}"
    for n in priv.constNames, ci in priv.constants do
      constants := constants.insert n ci
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  try
    discard <| env.toKernelEnv.replay constants
  catch e =>
    IO.eprintln s!"check_kernel: the kernel rejects a declaration of the library: {e}"
    return 1
  IO.println s!"check_kernel: {constants.size} declarations of {mods.size} modules replayed"
  return 0

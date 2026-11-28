/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import Lean

/-! # Checking that every headline result is pinned

Run by CI as `lake env lean --run scripts/CheckHeadlines.lean [FILE]`, where `FILE` defaults to
`scripts/HeadlineTest.lean`.

`scripts/HeadlineTest.lean` states the headline results with their exact statements, so that a
change that weakens one fails CI (CONTRIBUTING.md, convention 12). That only protects the results
it lists, so this check fails when a headline result of the library is missing from `FILE`. A
headline result is a theorem of the library that is

* tagged `@[undecHardness]` (a `¬ ComputablePred P` that `undec from` uses; `halt_results` tags
  the ones it states), or
* named `haltHard` or `not_machineDecidable`, as `halt_results` names the other two theorems it
  states, outside `Foundations` and `Synthetic`, whose theorems of these names are general lemmas.

A result counts as pinned when its full name occurs in `FILE`, as in `@DiagonaLean.MPCP.haltHard`.
-/

open Lean Meta

/-- The namespaces whose theorems named like headline results are general lemmas. -/
def generalNamespaces : List Name :=
  [`DiagonaLean.Foundations, `DiagonaLean.Synthetic]

/-- The last name components that `halt_results` gives the untagged theorems it states. -/
def headlineSuffixes : List String :=
  ["haltHard", "not_machineDecidable"]

/-- Whether `c` can continue a Lean identifier, so that a name followed by `c` is a longer name. -/
def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'

/-- Whether the full name `n` occurs in `text` as a whole identifier. -/
def mentions (text : String) (n : Name) : Bool :=
  match text.splitOn n.toString with
  | _ :: rest => rest.any fun after => !(after.toList.headD ' ' |> isIdentChar)
  | [] => false

/-- Whether `n` is a theorem of the library named like an untagged `halt_results` theorem. -/
def isNamedHeadline (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci matches .thmInfo _ && !n.isInternalDetail && n.getRoot == `DiagonaLean &&
    headlineSuffixes.any (n.getString! == ·) &&
    !generalNamespaces.any (·.isPrefixOf n) && (env.getModuleIdxFor? n).isSome

/-- The headline results of the library, sorted by name. -/
def headlines : MetaM (Array Name) := do
  let env ← getEnv
  let tagged ← labelled `undecHardness
  let named := env.constants.toList.filterMap fun (n, ci) =>
    if isNamedHeadline env n ci then some n else none
  let all := (tagged ++ named.toArray).foldl (fun acc n => if acc.contains n then acc else
    acc.push n) #[]
  return all.qsort (·.toString < ·.toString)

/-- The headline results missing from `text`. -/
def unpinned (text : String) : MetaM (Array Name × Nat) := do
  let all ← headlines
  return (all.filter (!mentions text ·), all.size)

/-- Checks the file given as the first argument, prints every headline result missing from it, and
returns `1` if there is one. -/
unsafe def main (args : List String) : IO UInt32 := do
  let file : System.FilePath := args.headD "scripts/HeadlineTest.lean"
  let text ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `DiagonaLean }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<CheckHeadlines>", fileMap := default }
  let ((missing, total), _) ← (unpinned text).run' {} |>.toIO ctx { env }
  for n in missing do
    IO.println s!"{n} is not pinned in {file}"
  if missing.isEmpty then
    IO.println s!"check_headlines: all {total} headline results are pinned in {file}"
    return 0
  IO.println s!"check_headlines: {missing.size} of {total} headline results are not pinned in \
    {file}; add an `example` with the exact statement"
  return 1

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
* named `haltHard`, `not_machineDecidable` or `not_computablePred`, as `halt_results` names the
  theorems it states (the last is also the name of the untagged results stated by hand, as in
  `LangEq` and `Rice`), outside `Foundations` and `Synthetic`, whose theorems of these names are
  general lemmas, or
* listed in `extraHeadlines`.

A result counts as pinned when its full name occurs in `FILE`, as in `@DiagonaLean.MPCP.haltHard`.
-/

open Lean Meta

/-- The namespaces whose theorems named like headline results are general lemmas. -/
def generalNamespaces : List Name :=
  [`DiagonaLean.Foundations, `DiagonaLean.Synthetic]

/-- The last name components of headline results: those `halt_results` gives the theorems it
states, which hand-written results of the same kind use as well. -/
def headlineSuffixes : List String :=
  ["haltHard", "not_machineDecidable", "not_computablePred"]

/-- The headline results that neither carry the tag nor have a name in `headlineSuffixes`. -/
def extraHeadlines : List Name :=
  [`DiagonaLean.UTMHalt.Reduction.not_exists_haltDeciderFor_of_isWeaklyUniversal]

/-- Whether `c` can continue a Lean identifier, so that a name followed by `c` is a longer name. -/
def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'

/-- Whether the full name `n` occurs in `text` as a whole identifier: the characters around it
cannot continue an identifier. -/
def mentions (text : String) (n : Name) : Bool :=
  let parts := text.splitOn n.toString
  (parts.zip parts.tail).any fun (before, after) =>
    !(before.toList.getLast?.getD ' ' |> isIdentChar) && !(after.toList.headD ' ' |> isIdentChar)

/-- Whether `n` is a theorem of the library named like an untagged `halt_results` theorem. -/
def isNamedHeadline (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci matches .thmInfo _ && !n.isInternalDetail && n.getRoot == `DiagonaLean &&
    headlineSuffixes.any (n.getString! == ·) &&
    !generalNamespaces.any (·.isPrefixOf n) && (env.getModuleIdxFor? n).isSome

/-- The headline results of the library, sorted by name. -/
def headlines : MetaM (Array Name) := do
  let env ← getEnv
  let tagged := (← labelled `undecHardness) ++ extraHeadlines.toArray
  let named := env.constants.toList.filterMap fun (n, ci) =>
    if isNamedHeadline env n ci then some n else none
  let all := (tagged ++ named.toArray).foldl (fun acc n => if acc.contains n then acc else
    acc.push n) #[]
  return all.qsort (·.toString < ·.toString)

/-- The headline results missing from `text`, with the names of `extraHeadlines` that are not
declarations (so a renamed result is not skipped silently), and the number of headline results. -/
def unpinned (text : String) : MetaM (Array Name × Nat) := do
  let env ← getEnv
  let all ← headlines
  let unknown := extraHeadlines.toArray.filter (!env.contains ·)
  return (unknown ++ (all.filter fun n => env.contains n && !mentions text n), all.size)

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

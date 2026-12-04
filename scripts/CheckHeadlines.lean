/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean.Synthetic.MetaprogramCheck

/-! # Checking that every headline result is pinned

Run by CI as `lake env lean --run scripts/CheckHeadlines.lean [FILE]`, where `FILE` defaults to
`test/HeadlineTest.lean`.

`test/HeadlineTest.lean` states the headline results with their exact statements, so that a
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

A result counts as pinned when an `example` of `FILE` is proved by exactly that theorem, written
with its full name, as in `example : … := @DiagonaLean.MPCP.haltHard`. `FILE` is parsed by Lean's
parser in the environment of the library (`MetaprogramCheck.parseFile`), so a mention in a
comment, in a `#check`, or inside a longer proof does not count.
-/

open Lean Meta DiagonaLean.Synthetic.MetaprogramCheck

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

/-- The theorem that the `example` command `ex` is proved by, if its value is a bare constant: `n`
for `example : T := @n` and for `example : T := n`. -/
def pinnedName? (ex : Syntax) : Option Name :=
  let val := ex[2]
  if !val.isOfKind ``Parser.Command.declValSimple then none
  else
    let t := val[1]
    if t.isIdent then some t.getId
    else if t.isOfKind ``Parser.Term.explicit && t[1].isIdent then some t[1].getId
    else none

/-- The theorems that the `example` commands in `stx`, at any depth, are proved by, as
`pinnedName?` reads them. -/
partial def pinnedNames (stx : Syntax) : Array Name :=
  match stx with
  | .node _ k args =>
    let here := if k == ``Parser.Command.example then (pinnedName? stx).toArray else #[]
    args.foldl (fun acc a => acc ++ pinnedNames a) here
  | _ => #[]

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

/-- The headline results not in `pins`, with the names of `extraHeadlines` that are not
declarations (so a renamed result is not skipped silently), and the number of headline results. -/
def unpinned (pins : Array Name) : MetaM (Array Name × Nat) := do
  let env ← getEnv
  let all ← headlines
  let unknown := extraHeadlines.toArray.filter (!env.contains ·)
  return (unknown ++ (all.filter fun n => env.contains n && !pins.contains n), all.size)

/-- Checks the file given as the first argument, prints every error from parsing it and every
headline result it does not pin, and returns `1` if there is one. -/
unsafe def main (args : List String) : IO UInt32 := do
  let file : System.FilePath := args.headD "test/HeadlineTest.lean"
  let text ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `DiagonaLean }] {} (loadExts := true)
  let (cmds, msgs) ← parseFile env file.toString text
  let mut parseErrors := 0
  for msg in msgs.toList do
    if msg.severity == .error then
      IO.println s!"{file}:{msg.pos.line}: does not parse: {(← msg.data.toString).trimAscii}"
      parseErrors := parseErrors + 1
  let pins := cmds.foldl (fun acc cmd => acc ++ pinnedNames cmd) #[]
  let ctx : Core.Context := { fileName := "<CheckHeadlines>", fileMap := default }
  let ((missing, total), _) ← (unpinned pins).run' {} |>.toIO ctx { env }
  for n in missing do
    IO.println s!"{n} is not pinned in {file}"
  if missing.isEmpty && parseErrors == 0 then
    IO.println s!"check_headlines: all {total} headline results are pinned in {file}"
    return 0
  IO.println s!"check_headlines: {missing.size} of {total} headline results are not pinned in \
    {file}; add an `example` with the exact statement, proved by the theorem"
  return 1

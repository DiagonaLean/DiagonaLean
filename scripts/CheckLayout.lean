/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import Lean

/-! # Checking the layout of the library's files

Run by CI as `lake env lean --run scripts/CheckLayout.lean [ROOT]`, where `ROOT` is the repository
root and defaults to the current directory. It checks the conventions of CONTRIBUTING.md that are
about files rather than declarations:

* every module under `ROOT/DiagonaLean/` is imported by `ROOT/DiagonaLean.lean`, since the other
  checks only see modules that the root imports (`notImportedAllowed` lists the exceptions);
* every file of `ROOT/test/` is a root of the test library, and every file of `ROOT/examples/` a
  root of the examples library, in `ROOT/lakefile.toml`, so that `lake test` and `lake build`
  elaborate them;
* every Lean file of the library, `scripts/`, `examples/` and `test/` starts with the license
  header;
* every such file has a module docstring whose first line is a Markdown title (`# Title`);
* every problem folder has `Basic.lean`, `Undecidable.lean` and `README.md`, and, except `Halt`, a
  `Reductions/` folder holding `README.md` and files `Y_to_X.lean` with `X` starting with the
  folder's name. Every folder directly under `DiagonaLean/` is a problem folder, except those in
  `notProblemFolders` and the containers in `containerFolders`, whose subfolders are problem folders
  except those in `sharedFolders`.

The source files are read, not the built modules, so the check needs no build and also runs on the
fixture `scripts/layout-fixture`, which it must reject.
-/

open Lean System

/-- The modules under `DiagonaLean/` that `DiagonaLean.lean` does not import, on purpose. -/
def notImportedAllowed : List Name :=
  -- an example of `#eval` on reductions, which contains none and uses commands the root forbids
  [`DiagonaLean.Synthetic.EvalExample]

/-- The problem folders without `Undecidable.lean`, on purpose. -/
def noUndecidableAllowed : List String :=
  -- only a synthetic reduction so far (`SynthHardness.lean`); no proved result to state
  ["DiagonaLean/TeamGame"]

/-- The top-level folders that are not problem folders and are not searched for them. -/
def notProblemFolders : List String :=
  ["Aliases", "Degrees", "Foundations", "Synthetic"]

/-- The top-level folders that hold one problem folder per subfolder (problems from one larger
result). -/
def containerFolders : List String :=
  ["KAComm"]

/-- The subfolders of containers that hold code shared by their problems, not a problem. -/
def sharedFolders : List String :=
  ["DiagonaLean/KAComm/KleeneAlgebra"]

/-- The first lines every Lean file starts with; a line `Authors: ...` and the comment's end
follow. -/
def headerLines : List String :=
  ["/-", "Released under Apache 2.0 license as described in the file LICENSE."]

/-- The module name of a file, given its path relative to the root, such as
`DiagonaLean/Halt/Basic.lean` for `DiagonaLean.Halt.Basic`. -/
def moduleOf (rel : FilePath) : Name :=
  (rel.withExtension "").components.foldl Name.str .anonymous

/-- `path` with the directory `root` removed from its front. -/
def relativeTo (root path : FilePath) : FilePath :=
  ⟨(path.toString.drop (root.toString.length + 1)).toString⟩

/-- The `.lean` files directly in `dir`, or none if `dir` does not exist. -/
def leanFilesIn (dir : FilePath) : IO (Array FilePath) := do
  unless ← dir.isDir do return #[]
  let entries ← dir.readDir
  return (entries.map (·.path)).filter (·.extension == some "lean")

/-- The `.lean` files whose header and module docstring are checked: the library, the root module,
and the files directly in `scripts/`, `examples/` and `test/` (the fixtures are left out). -/
def checkedFiles (root : FilePath) : IO (Array FilePath) := do
  let lib ← (root / "DiagonaLean").walkDir
  let mut files := lib.filter (·.extension == some "lean")
  if ← (root / "DiagonaLean.lean").pathExists then
    files := files.push (root / "DiagonaLean.lean")
  for dir in ["scripts", "examples", "test"] do
    files := files ++ (← leanFilesIn (root / dir))
  return files.qsort (·.toString < ·.toString)

/-- The modules imported by the file at `path`. Fails if the header does not parse. -/
def importsOf (path : FilePath) : IO (Array Name) := do
  let (imports, _, log) ← Elab.parseImports (← IO.FS.readFile path) path.toString
  if log.hasErrors then
    throw <| IO.userError s!"{path}: the header does not parse"
  return imports.map (·.module)

/-- The modules under `DiagonaLean/` that the root module does not import. -/
def notImported (root : FilePath) : IO (Array String) := do
  let rootFile := root / "DiagonaLean.lean"
  unless ← rootFile.pathExists do return #["DiagonaLean.lean is missing"]
  let imported ← importsOf rootFile
  let lib ← (root / "DiagonaLean").walkDir
  let mods := (lib.filter (·.extension == some "lean")).map (moduleOf <| relativeTo root ·)
  let missing := mods.filter fun m => !imported.contains m && !notImportedAllowed.contains m
  return (missing.qsort (·.toString < ·.toString)).map fun m =>
    s!"{m} is not imported by DiagonaLean.lean"

/-- The quoted strings of `line` before any `#` comment. -/
def quotedStrings (line : String) : List String :=
  let code := (line.splitOn "#").headD ""
  ((code.splitOn "\"").zipIdx.filterMap fun (part, i) => if i % 2 == 1 then some part else none)

/-- The entries of the `roots` array of the library `lib` in the lakefile text `text`: the quoted
strings, outside comments, from the line `roots = [` after `name = "lib"` to the closing `]`. -/
def libRoots (lib text : String) : List String :=
  let lines := (text.splitOn "\n").dropWhile (·.trimAscii.toString != s!"name = \"{lib}\"")
  let fromRoots := lines.dropWhile (!·.trimAscii.toString.startsWith "roots")
  let body := fromRoots.take ((fromRoots.findIdx? (·.contains ']')).getD 0 + 1)
  body.flatMap quotedStrings

/-- The files of `dir` that building the library `lib` would skip: files of `dir` that are not
roots of `lib` in `lakefile.toml`, and `.lean` files in subfolders of `dir`, which the flat list
of roots cannot name. `cmd` is the command that builds `lib`, for the message. -/
def filesNotBuilt (root : FilePath) (dir lib cmd : String) : IO (Array String) := do
  let libDir := root / dir
  unless ← libDir.isDir do return #[]
  let all := (← libDir.walkDir).filter (·.extension == some "lean")
  let nested := all.filter (·.parent != some libDir)
  let roots := libRoots lib (← IO.FS.readFile (root / "lakefile.toml"))
  let missing := all.filter fun t =>
    t.parent == some libDir && !roots.contains (t.fileStem.getD "")
  let msgs := (missing.qsort (·.toString < ·.toString)).map fun t =>
    s!"{relativeTo root t} is not a root of {lib} in lakefile.toml, so `{cmd}` skips it"
  return msgs ++ (nested.qsort (·.toString < ·.toString)).map fun t =>
    s!"{relativeTo root t}: files go directly in {dir}/, as the roots of {lib} name them"

/-- Whether the lines of a file start with the license header. -/
def hasHeader (lines : List String) : Bool :=
  lines.take 2 == headerLines &&
    (lines.getD 2 "").startsWith "Authors: " && lines.getD 3 "" == "-/"

/-- Whether the first module docstring of a file starts with a Markdown title `# Title`, on the
line of the docstring's opening or on the next line. -/
def hasTitledModuleDoc (lines : List String) : Bool :=
  match lines.dropWhile (!·.startsWith "/-!") with
  | first :: rest =>
    let afterOpen := (first.drop 3).trimAscii.toString
    if afterOpen.isEmpty then (rest.headD "").startsWith "# " else afterOpen.startsWith "# "
  | [] => false

/-- The header and module docstring errors of the file at `path`. -/
def fileErrors (root path : FilePath) : IO (Array String) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let rel := relativeTo root path
  let mut errors := #[]
  unless hasHeader lines do
    errors := errors.push s!"{rel}: does not start with the license header"
  unless hasTitledModuleDoc lines do
    errors := errors.push s!"{rel}: has no module docstring starting with a title `/-! # ...`"
  return errors

/-- Whether `name` is `Y_to_X.lean` with `X` starting with `problem`. -/
def isReductionFile (problem name : String) : Bool :=
  match name.splitOn "_to_" with
  | [src, tgt] => !src.isEmpty && tgt.startsWith problem && tgt.endsWith ".lean"
  | _ => false

/-- The layout errors of the problem folder `dir`, given relative to the root as `rel`. -/
def problemErrors (dir : FilePath) (rel : String) : IO (Array String) := do
  let problem := (FilePath.mk rel).fileName.getD rel
  let mut errors := #[]
  unless ← (dir / "Basic.lean").pathExists do
    errors := errors.push s!"{rel}: has no Basic.lean"
  unless (← (dir / "Undecidable.lean").pathExists) || noUndecidableAllowed.contains rel do
    errors := errors.push s!"{rel}: has no Undecidable.lean"
  unless ← (dir / "README.md").pathExists do
    errors := errors.push s!"{rel}: has no README.md"
  if rel == "DiagonaLean/Halt" then return errors
  let red := dir / "Reductions"
  unless ← red.isDir do
    return errors.push s!"{rel}: has no Reductions/ folder"
  unless ← (red / "README.md").pathExists do
    errors := errors.push s!"{rel}/Reductions: has no README.md"
  let names := ((← red.readDir).map (·.fileName)).qsort (· < ·)
  for name in names do
    unless name == "README.md" || isReductionFile problem name do
      errors := errors.push
        s!"{rel}/Reductions/{name}: not a reduction file `Y_to_{problem}....lean`"
  return errors

/-- The problem folders: the folders directly under `DiagonaLean/` other than those in
`notProblemFolders` and `containerFolders`, and the subfolders of the containers other than those
in `sharedFolders`. -/
def problemFolders (root : FilePath) : IO (Array FilePath) := do
  let lib := root / "DiagonaLean"
  unless ← lib.isDir do return #[]
  let mut found := #[]
  for top in ← lib.readDir do
    unless ← top.path.isDir do continue
    if notProblemFolders.contains top.fileName then continue
    unless containerFolders.contains top.fileName do
      found := found.push top.path
      continue
    for sub in ← top.path.readDir do
      if (← sub.path.isDir) && !sharedFolders.contains (relativeTo root sub.path).toString then
        found := found.push sub.path
  return found.qsort (·.toString < ·.toString)

/-- Checks the repository at the root given as the first argument, prints every error, and returns
`1` if there is one. -/
def main (args : List String) : IO UInt32 := do
  let root : FilePath := args.headD "."
  let mut errors ← notImported root
  errors := errors ++ (← filesNotBuilt root "test" "DiagonaLeanTest" "lake test")
  errors := errors ++ (← filesNotBuilt root "examples" "DiagonaLeanExamples" "lake build")
  let files ← checkedFiles root
  for path in files do
    errors := errors ++ (← fileErrors root path)
  let problems ← problemFolders root
  for dir in problems do
    errors := errors ++ (← problemErrors dir (relativeTo root dir).toString)
  for e in errors do
    IO.println e
  if errors.isEmpty then
    IO.println s!"check_layout: {files.size} files and {problems.size} problem folders checked"
    return 0
  IO.println s!"check_layout: {errors.size} errors; see CONTRIBUTING.md, Layout"
  return 1

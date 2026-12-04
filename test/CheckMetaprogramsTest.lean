/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean
import DiagonaLean.Synthetic.MetaprogramCheck

/-! # Tests for the metaprogram check

Run by `lake test`, or alone by `lake env lean test/CheckMetaprogramsTest.lean`. Each test runs
`violationsInSource` on a small source text, as the file `T.lean` unless stated, and compares its
report lines with `#guard_msgs`. The sources are only parsed, never elaborated, so the forbidden
commands in them do not run.
-/

open Lean Elab Command DiagonaLean.Synthetic.MetaprogramCheck

/-- Logs the report lines for the source `src`, checked as the file `rel`, or `clean` if there are
none. -/
def report (src : String) (rel : String := "T.lean") : CommandElabM Unit := do
  let lines ← violationsInSource (← getEnv) rel src
  logInfo (if lines.isEmpty then "clean" else "\n".intercalate lines.toList)

/-! ### Comments, strings and character literals never count -/

/-- info: clean -/
#guard_msgs in
#eval report "-- run_cmd\n/- addDecl /- nested unsafe -/ still a comment -/\n\
  /-- A docstring that mentions `#eval` and `modifyEnv`. -/\ntheorem t : True := trivial"

/-- info: clean -/
#guard_msgs in
#eval report "def s := \"run_cmd addDecl unsafe debug.skipKernelTC\""

-- An opening comment token inside a string does not open a comment that hides the next line.
/-- info: T.lean:2: `run_cmd` runs code at elaboration time -/
#guard_msgs in
#eval report "def s := \"/-\"\nrun_cmd pure ()\n-- -/"

-- A character literal `'\"'` does not start a string.
/-- info: T.lean:3: `run_cmd` runs code at elaboration time -/
#guard_msgs in
#eval report "def c := '\"'\ndef s := \"/-\"\nrun_cmd pure ()\n-- -/"

/-! ### Identifiers are matched exactly, by component -/

/-- info:
T.lean:1: `addDecl` adds a declaration from a metaprogram
T.lean:2: `declMapExt` changes an environment extension
T.lean:2: `addEntry` changes an environment extension
T.lean:3: `addDecl` adds a declaration from a metaprogram
T.lean:4: `addDecl'` adds a declaration from a metaprogram
T.lean:5: `evalConst` runs code at elaboration time -/
#guard_msgs in
#eval report "def a := Lean.addDecl\ndef b := IR.declMapExt.addEntry\ndef c := «addDecl»\n\
  def d := x.addDecl'\ndef e := evalConst"

-- The functions that add declarations, apply attributes or run code, found in the review of
-- 2026-11-30, and the prefixes `addDecl`, `compileDecl`, `evalConst` and `evalExpr`.
/-- info:
T.lean:1: `mkAuxTheorem` adds a declaration from a metaprogram
T.lean:2: `mkAuxDefinition` adds a declaration from a metaprogram
T.lean:3: `addDecls` adds a declaration from a metaprogram
T.lean:4: `addDeclCore` adds a declaration from a metaprogram
T.lean:5: `applyAttributes` changes the environment from a metaprogram
T.lean:6: `setParam` changes the environment from a metaprogram
T.lean:7: `evalTerm` runs code at elaboration time
T.lean:8: `evalExprCore` runs code at elaboration time
T.lean:9: `compileDeclsNew` adds a declaration from a metaprogram -/
#guard_msgs in
#eval report "def a := Lean.Meta.mkAuxTheorem
def b := mkAuxDefinition
def c := addDecls
  def d := Lean.addDeclCore
def e := Term.applyAttributes
def f := ParametricAttribute.setParam
  def g := Term.evalTerm
def h := evalExprCore
def i := compileDeclsNew"

-- `eval` and `compile` alone are not forbidden prefixes: `Code.eval` and `compiled` are names.
/-- info: clean -/
#guard_msgs in
#eval report "def a := Code.eval
def compiled := 1
def b := evalTactic"

/-! ### Name literals are read as the names they denote

Found in the review of 2026-11-30: an `elab` tactic could switch off the kernel with a name literal,
``withOptions (·.setBool `debug.skipKernelTC true) …``, which was not reported. -/

/-- info:
T.lean:1: `debug.` sets a debug option, such as `debug.skipKernelTC`
T.lean:2: `addDecl` adds a declaration from a metaprogram
T.lean:3: `modifyEnv` changes the environment from a metaprogram -/
#guard_msgs in
#eval report "def o (x : Lean.Options) := x.setBool `debug.skipKernelTC true
  def n := `Lean.addDecl
def m := ``modifyEnv"

-- A name literal that breaks no rule is clean.
/-- info: clean -/
#guard_msgs in
#eval report "def n := `Nat.succ
def d := `debug"

-- A longer identifier, or one that runs into a non-ASCII letter, is a different name.
/-- info: clean -/
#guard_msgs in
#eval report "def myaddDecl := 1\ndef τaddDecl := 2\ndef debug := 3\ndef x := debug"

/-! ### Each rule -/

/-- info:
T.lean:1: `#eval` runs code at elaboration time
T.lean:2: `run_elab` runs code at elaboration time
T.lean:3: `initialize` runs code when the module is loaded
T.lean:4: `debug.` sets a debug option, such as `debug.skipKernelTC`
T.lean:5: `unsafe` is `unsafe` code
T.lean:6: `implemented_by` replaces compiled code
T.lean:7: `CommandElab` defines a command, which can change the environment
T.lean:8: `modifyEnv` changes the environment from a metaprogram -/
#guard_msgs in
#eval report "#eval 1\nrun_elab pure ()\ninitialize foo : Nat ← pure 1\n\
  set_option debug.skipKernelTC true in theorem t : True := trivial\nunsafe def u := 1\n\
  @[implemented_by u] def v := 1\ndef w : CommandElab := fun _ => pure ()\ndef m := modifyEnv"

-- Commands that expand to `initialize` count as `initialize`.
/-- info:
T.lean:1: `register_label_attr` runs code when the module is loaded
T.lean:2: `register_option` runs code when the module is loaded -/
#guard_msgs in
#eval report "register_label_attr foo\nregister_option bar : Bool := { defValue := false }"

-- A new command is reported at its `:`, also when `command` is on the next line.
/-- info:
T.lean:1: `: command` defines a command, which can change the environment
T.lean:2: `: command` defines a command, which can change the environment -/
#guard_msgs in
#eval report "elab \"foo\" : command => pure ()\nelab \"bar\" :\n  command => pure ()"

-- A new tactic is not a command, and a tactic macro is not an elaborator.
/-- info: clean -/
#guard_msgs in
#eval report "macro \"foo\" : tactic => `(tactic| rfl)"

/-! ### Parsing follows the file's scopes -/

-- Scoped notation parses after `open scoped`.
/-- info: clean -/
#guard_msgs in
#eval report "open scoped Computability\ndef x (L : Language Bool) : Language Bool := L∗"

-- Without the `open`, the file does not parse, and that is reported.
/-- info: T.lean:1: does not parse: expected token -/
#guard_msgs in
#eval report "def x (L : Language Bool) : Language Bool := L∗"

-- An `import` after the header is reported, with the parse error on the module name after it, and
-- the rest of the file is still checked.
/-- info:
T.lean:2: does not parse: `import` after the header
T.lean:2: does not parse: unexpected identifier; expected command
T.lean:3: `run_cmd` runs code at elaboration time -/
#guard_msgs in
#eval report "def a := 1\nimport Lean\nrun_cmd pure ()"

/-! ### The allowlist -/

/-- info: clean -/
#guard_msgs in
#eval report "unsafe def a := 1" (rel := "DiagonaLean/Synthetic/ReductionCheck.lean")

-- The allowlist is per rule: the same file may not use `run_cmd`.
/-- info: DiagonaLean/Synthetic/ReductionCheck.lean:1: `run_cmd` runs code at elaboration time -/
#guard_msgs in
#eval report "run_cmd pure ()" (rel := "DiagonaLean/Synthetic/ReductionCheck.lean")

/-! ### Commands are allowed per declaration -/

-- The named command of an allowlisted file and its helper are allowed.
/-- info: clean -/
#guard_msgs in
#eval report "def readArgs : CommandElabM Unit := pure ()\n\
  elab (name := derivePrimrec) \"derive_primrec\" : command => pure ()"
  (rel := "DiagonaLean/Foundations/Computability/DerivePrimrec.lean")

-- A second command in the same file is reported, named or not.
/-- info:
DiagonaLean/Foundations/Computability/DerivePrimrec.lean:2: `: command` defines a command, which can change the environment
DiagonaLean/Foundations/Computability/DerivePrimrec.lean:3: `: command` defines a command, which can change the environment -/
#guard_msgs in
#eval report "elab (name := derivePrimrec) \"derive_primrec\" : command => pure ()\n\
  elab (name := evil) \"evil\" s:str : command => pure ()\nelab \"evil2\" : command => pure ()"
  (rel := "DiagonaLean/Foundations/Computability/DerivePrimrec.lean")

-- Reusing an allowed name, here in another namespace, is reported.
/-- info: DiagonaLean/Foundations/Computability/DerivePrimrec.lean:3: `: command` defines a command, which can change the environment -/
#guard_msgs in
#eval report "elab (name := derivePrimrec) \"a\" : command => pure ()\nnamespace X\n\
  elab (name := derivePrimrec) \"b\" : command => pure ()\nend X"
  (rel := "DiagonaLean/Foundations/Computability/DerivePrimrec.lean")

-- An allowed declaration may define a command, but the other rules still apply inside it.
/-- info: DiagonaLean/Foundations/Computability/DerivePrimrec.lean:1: `modifyEnv` changes the environment from a metaprogram -/
#guard_msgs in
#eval report "elab (name := derivePrimrec) \"a\" : command => modifyEnv id"
  (rel := "DiagonaLean/Foundations/Computability/DerivePrimrec.lean")

-- A declaration allowed in one file is not allowed in another.
/-- info: T.lean:1: `: command` defines a command, which can change the environment -/
#guard_msgs in
#eval report "elab (name := derivePrimrec) \"a\" : command => pure ()"

/-! ### Tactic elaborators are allowed per syntax kind

Found in the review of 2026-11-30: `elab`, `elab_rules` and `@[tactic]` were accepted in any file,
although a tactic elaborator runs arbitrary code. -/

-- Outside the allowlist, each kind of tactic elaborator is reported: a named and an unnamed
-- `elab`, `elab_rules : tactic`, `elab_rules` with tactic patterns and no category, and
-- `@[tactic k]`, also through the `attribute` command.
/-- info:
T.lean:1: `elab foo` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
T.lean:2: `elab` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
T.lean:3: `elab_rules tacticRfl` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
T.lean:4: `elab_rules tacticTrivial` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
T.lean:5: `@[tactic] skip` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
T.lean:6: `@[tactic] done` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances` -/
#guard_msgs in
#eval report "elab (name := foo) \"foo\" : tactic => pure ()
elab \"bar\" : tactic => pure ()
  elab_rules : tactic | `(tactic| rfl) => pure ()
elab_rules | `(tactic| trivial) => pure ()
  @[tactic Lean.Parser.Tactic.skip] def s : Lean.Elab.Tactic.Tactic := fun _ => pure ()
  attribute [tactic Lean.Parser.Tactic.done] s"

-- The allowed kinds of an allowlisted file are clean, each pattern of a rules command included.
/-- info: clean -/
#guard_msgs in
#eval report "elab (name := tacticUpgrade_) \"upgrade \" s:term:max : tactic => pure ()"
  (rel := "DiagonaLean/Foundations/Computability/Upgrade.lean")

/-- info: clean -/
#guard_msgs in
#eval report "open DiagonaLean.Synthetic.Notation
elab_rules : tactic
  | `(tactic| undec from $h) => pure ()
  | `(tactic| undec from $h via?) => pure ()"
  (rel := "DiagonaLean/Synthetic/Tactics/UndecFrom.lean")

-- A second elaborator for an allowed kind, an unnamed `elab` and a new kind are reported in an
-- allowlisted file.
/-- info:
DiagonaLean/Foundations/Computability/Upgrade.lean:2: `elab tacticUpgrade_` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
DiagonaLean/Foundations/Computability/Upgrade.lean:3: `elab` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances`
DiagonaLean/Foundations/Computability/Upgrade.lean:4: `elab_rules tacticRfl` defines a tactic elaborator, which runs arbitrary code; review it, name it, and list its syntax kind in `tacticAllowances` -/
#guard_msgs in
#eval report "elab (name := tacticUpgrade_) \"upgrade \" s:term:max : tactic => pure ()
  elab (name := tacticUpgrade_) \"upgrade2 \" : tactic => pure ()
  elab \"upgrade3 \" : tactic => pure ()
elab_rules : tactic | `(tactic| rfl) => pure ()"
  (rel := "DiagonaLean/Foundations/Computability/Upgrade.lean")

/-! ### Rules for existing command or term syntax (the `expander` rule)

A `macro_rules` on `#check_reductions local` silenced the check, and one on `¬` made a theorem
that reads `¬ ComputablePred P` state `True ∨ ComputablePred P`; neither was reported before
2026-11-26. Rules on tactic syntax stay allowed: the kernel checks every proof. -/

/-- info:
T.lean:1: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:2: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:3: `elab_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "macro_rules | `(#check_reductions local) => `(#print \"x\")\n\
  macro_rules | `(¬ $p) => `(True ∨ $p)\n\
  elab_rules : term | `(¬ $p) => pure (Lean.mkConst ``True)"

-- Wrapped in `open … in` or `set_option … in`, `local`, or as the second pattern of an alternative.
/-- info:
T.lean:1: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:2: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:3: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:4: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "open Lean in macro_rules | `(¬ $p) => `(True ∨ $p)\n\
  set_option hygiene false in macro_rules | `(¬ $p) => `(True ∨ $p)\n\
  local macro_rules | `(¬ $p) => `(True ∨ $p)\n\
  macro_rules | `(tactic| rfl), `(¬ $p) => `(tactic| rfl)"

-- A bare variable as the pattern matches any syntax of the `kind`.
/-- info: T.lean:1: `macro_rules` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "macro_rules (kind := Lean.Parser.Command.check) | stx => pure stx"

-- The `macro` and `term_elab` attributes, also through the `attribute` command.
/-- info:
T.lean:1: `@[macro]` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:2: `term_elab` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:3: `@[macro]` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "@[macro Lean.Parser.Term.paren] def m : Lean.Macro := fun _ => Lean.Macro.throwUnsupported\n\
  @[term_elab Lean.Parser.Term.paren] def m2 : Lean.Elab.Term.TermElab := fun _ _ => throwError \"x\"\n\
  attribute [macro Lean.Parser.Term.paren] m"

-- New term syntax with a priority wins over existing syntax with the same tokens.
/-- info:
T.lean:1: `priority` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority
T.lean:2: `priority` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "macro (priority := high) \"¬\" p:term:40 : term => `(True ∨ $p)\n\
  notation (priority := high) \"¬\" p:40 => True ∨ p"

-- The category is read from the command's own position, not from a `:` in its body (review of
-- 2026-11-30: `abbrev tactic := Prop` used in the body made a term macro count as a tactic).
/-- info: T.lean:2: `priority` changes what existing command or term syntax means, which can silence a check or change what a statement says; only tactic syntax may get new rules or a priority -/
#guard_msgs in
#eval report "abbrev tactic := Prop
  macro (priority := high) \"¬\" p:term:40 : term => `((True ∨ $p : tactic))"

-- Rules and priorities on tactic syntax, and new term syntax without a priority, are allowed.
/-- info: clean -/
#guard_msgs in
#eval report "macro_rules | `(tactic| rfl) => `(tactic| exact rfl)\n\
  syntax (priority := high) \"my_tac\" : tactic\n\
  notation:50 a \" ≈≈ \" b => a = b"

/-! ### Library proofs name their route -/

-- The search tactics are reported; a route given with `via` is not.
/-- info:
T.lean:2: `undec from` searches the reduction graph, so the route depends on the imports; name the route with `reduce_from h via r₁, via r₂, …`, which `undec?` suggests
T.lean:3: `undec?` searches the reduction graph, so the route depends on the imports; name the route with `reduce_from h via r₁, via r₂, …`, which `undec?` suggests
T.lean:4: `reduction_path` searches the reduction graph, so the route depends on the imports; name the route with `reduce_from h via r₁, via r₂, …`, which `undec?` suggests -/
#guard_msgs in
#eval report "open DiagonaLean.Synthetic.Notation\n\
  example : True := by undec from P\n\
  example : True := by undec?\n\
  example : True := by reduction_path"

/-- info: clean -/
#guard_msgs in
#eval report "open DiagonaLean.Synthetic.Notation\n\
  example : True := by undec from h via r₁, r₂\n\
  example : True := by reduce_from h via r₁, via r₂"

/-! ### Code run without a keyword of its own, found in the review of 2026-12-04 -/

-- `run_tac` and `run_conv` run tactic code written in place.
/-- info:
T.lean:1: `run_tac` runs code at elaboration time
T.lean:2: `run_conv` runs code at elaboration time -/
#guard_msgs in
#eval report "example : True := by run_tac pure ()\n\
  example : 1 = 1 := by conv => run_conv pure ()"

-- An elaborator outside the tactic category runs while statements are elaborated.
/-- info: T.lean:1: `elab` defines an elaborator outside the tactic category, which runs arbitrary code while a statement is elaborated; only tactic elaborators may be added -/
#guard_msgs in
#eval report "elab \"foo\" : term => return Lean.mkConst ``True"

-- `@[init]` and `@[builtin_init]` run code when the module is loaded, as `initialize` does; a
-- variable named `init` is not one.
/-- info:
T.lean:1: `@[init]` runs code when the module is loaded
T.lean:2: `@[builtin_init]` runs code when the module is loaded -/
#guard_msgs in
#eval report "@[init act] opaque a : Unit\n@[builtin_init act] opaque b : Unit\n\
  def f (init : Nat) (l : List Nat) := l.foldl (· + ·) init"

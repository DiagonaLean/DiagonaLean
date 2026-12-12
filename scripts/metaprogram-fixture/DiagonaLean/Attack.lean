import DiagonaLean.Synthetic.HaltReduction

/-! Fixture for `scripts/CheckMetaprograms.lean`, run by CI, which must reject it. Not built.

A classical reduction that `#check_reductions` accepts: `run_cmd` adds it with `addDecl`, which
the kernel checks, and copies the compiled code of an honest stub to it, so it is safe, not
`noncomputable` and compiled. `lean4checker` accepts it too. And a theorem the kernel never checks.
Mentions in comments, such as run_cmd, addDecl or unsafe here, must not be reported. -/

open DiagonaLean.Machines.Halt DiagonaLean.Machines.Halt.Encoding DiagonaLean.Synthetic.Definitions
  DiagonaLean.Synthetic.Notation Lean Elab Command

theorem classicalFn :
    ∃ f : EncodableTM Bool × List Bool → ℕ, HaltProblem ⪯_s[f] fun n => Even n := by
  classical
  exact ⟨fun p => if HaltProblem p then 0 else 1, fun p => by
    by_cases h : HaltProblem p <;> simp [h, Nat.not_even_one]⟩

/-- The code that runs in place of the reduction. -/
def stubFn : EncodableTM Bool × List Bool → ℕ := fun _ => 0

run_cmd do
  let ty ← liftTermElabM do
    instantiateMVars
      (← Term.elabTermAndSynthesize (← `(SynthHaltReduction fun n : ℕ => Even n)) none)
  let val ← liftTermElabM do
    instantiateMVars
      (← Term.elabTermAndSynthesize (← `(⟨classicalFn.choose, classicalFn.choose_spec⟩)) ty)
  liftCoreM <| addDecl <| .defnDecl
    { name := `injected, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
  let some d := IR.findEnvDecl (← getEnv) ``stubFn | throwError "no IR"
  let d' : IR.Decl := match d with
    | .fdecl _ xs t b i => .fdecl `injected xs t b i
    | e => e
  modifyEnv (IR.declMapExt.addEntry · d')

set_option debug.skipKernelTC true in
theorem unchecked : False := sorry

/-- A tactic that switches off the kernel for the proof it elaborates, through a name literal. -/
elab "unchecked_tac" : tactic =>
  withOptions (·.setBool `debug.skipKernelTC true) (Tactic.evalTactic (← `(tactic| sorry)))

/-- A proof that runs tactic code written in place, with no reviewed elaborator. -/
theorem viaRunTac : True := by
  run_tac Tactic.evalTactic (← `(tactic| trivial))

/-- A term elaborator: whatever it returns is what a statement that uses `fooTerm` says. -/
elab "fooTerm" : term => return mkConst ``True

/-- Code that runs when the module is loaded, through the attribute `initialize` expands to. -/
def loadHook : IO Unit := pure ()

@[init loadHook] opaque hooked : Unit

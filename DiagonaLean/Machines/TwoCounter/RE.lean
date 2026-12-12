/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Machines.TwoCounter.Primcodable
public import DiagonaLean.Machines.TwoCounter.Basic
public import DiagonaLean.Foundations.Computability.Reaches
public import DiagonaLean.Foundations.Computability.DerivePrimrec
public import DiagonaLean.Foundations.Computability.PrimrecRec

@[expose] public section

/-! # Halting of two-counter machines is recursively enumerable

One step of a two-counter machine is primitive recursive in the program and the configuration
(`execute_prim`, `step_prim`), and so is the test that the address is outside the program. So
whether the machine halts is recursively enumerable (`TwoCounter.rePred`): search for the number of
steps (`REPred.of_reaches`). With `TwoCounter.haltHard` it is as hard as the halting problem and no
harder.

## Main statements

* `TwoCounter.rePred`: halting of two-counter machines is recursively enumerable.
-/

namespace DiagonaLean.Machines.TwoCounter

open Foundations.Computability

/-- Executing an instruction is primitive recursive in the configuration and the instruction. -/
@[fun_prop] theorem execute_prim : Primrec fun x : Config × Instruction => execute x.1 x.2 :=
  (by primrec_rec : Primrec₂ execute)

derive_primrec step

/-- **Halting of two-counter machines is recursively enumerable**: search for the number of
steps. -/
theorem rePred : REPred DecisionProblem := by
  have h := REPred.of_reaches (step := step) (start := fun _ => Config.initial)
    (stop := fun p t => p.length ≤ t.address) (by fun_prop) (.const _) (by fun_prop)
  have e : DecisionProblem = fun p => ∃ t, Config.initial ↠[p] t ∧ p.length ≤ t.address :=
    funext fun p => propext <| exists_congr fun t => and_congr_right' (halted_iff p t)
  exact e ▸ h

end DiagonaLean.Machines.TwoCounter

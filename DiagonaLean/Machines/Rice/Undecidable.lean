/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kshitij Salunke, Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Computability.Halting
public import DiagonaLean.Machines.Rice.Reductions.Halt_to_Rice
public import DiagonaLean.Machines.Rice.Reductions.HaltK_to_Rice
public import DiagonaLean.Foundations.Computability.Undecidable

@[expose] public section

/-! # Rice's theorem

If `C` is non-trivial (`IsNontrivial`), then `RiceProblem C` is undecidable
(`Rice.not_computablePred`, from Mathlib's `ComputablePred.rice`). So no machine decides it, under
any computable encoding of programs (`Rice.not_machineDecidable`, through
`not_machineDecidable_of_not_computablePred`). The synthetic results are in `SynthHardness.lean`.

`RiceProblem C` is also halting-hard when some program computes a function in `C` and the
nowhere-defined function is not in `C` (`Rice.haltHard`), and its complement is halting-hard when
the nowhere-defined function is in `C` and some program computes a function that is not
(`Rice.Compl.haltHard`), both through `Reductions/HaltK_to_Rice.lean`. One statement cannot cover
both cases (see `SynthHardness.lean`).

## References

* [H. G. Rice, *Classes of recursively enumerable sets and their decision problems*][Rice1953]
-/

namespace DiagonaLean.Machines.Rice.Reduction

open Nat.Partrec DiagonaLean.Synthetic.Definitions
  DiagonaLean.Foundations.Computability

/-- **Rice's theorem.** If `C` is non-trivial, then `RiceProblem C` is undecidable: it is not a
computable predicate. -/
theorem _root_.DiagonaLean.Machines.Rice.not_computablePred {C : Set (ℕ →. ℕ)}
    (h : IsNontrivial C) : Undecidable (RiceProblem C) := fun hc => by
  obtain ⟨⟨c, hc₁⟩, d, hd⟩ := h
  exact hd (ComputablePred.rice C hc (Code.exists_code.2 ⟨c, rfl⟩) (Code.exists_code.2 ⟨d, rfl⟩)
    hc₁)

/-- **No machine decides Rice's problem.** If `C` is non-trivial, no `SingleTapeTM Bool` decides
`RiceProblem C` under a computable encoding `enc` of programs, such as `encUnary`. -/
theorem _root_.DiagonaLean.Machines.Rice.not_machineDecidable {C : Set (ℕ →. ℕ)}
    (h : IsNontrivial C) {enc : Code → List Bool} (henc : Computable enc) :
    ¬ MachineDecidable enc (RiceProblem C) :=
  not_machineDecidable_of_not_computablePred henc (DiagonaLean.Machines.Rice.not_computablePred h)

/-- **Rice's problem is halting-hard** when some program computes a function in `C` and the
nowhere-defined function is not in `C`. -/
theorem _root_.DiagonaLean.Machines.Rice.haltHard {C : Set (ℕ →. ℕ)} (hne : ∃ c : Code, c.eval ∈ C)
    (hbot : (fun _ => Part.none : ℕ →. ℕ) ∉ C) : HaltHard (RiceProblem C) :=
  haltHard_iff_manyOneReducible_haltK.2 (haltK_manyOneReducible_rice hne hbot)

/-- **The complement of Rice's problem is halting-hard** when some program computes a function not
in `C` and the nowhere-defined function is in `C`. -/
theorem _root_.DiagonaLean.Machines.Rice.Compl.haltHard {C : Set (ℕ →. ℕ)}
    (hne : ∃ c : Code, c.eval ∉ C) (hbot : (fun _ => Part.none : ℕ →. ℕ) ∈ C) :
    HaltHard fun c => ¬ RiceProblem C c :=
  Rice.haltHard (C := Cᶜ) hne fun h => h hbot

end DiagonaLean.Machines.Rice.Reduction

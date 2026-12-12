/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.KATermEq.Reductions.Halt_to_KATermEq
public import DiagonaLean.Foundations.KleeneAlgebra.Separation
public import DiagonaLean.Foundations.KleeneAlgebra.RExpPrimcodable
public import DiagonaLean.Foundations.KleeneAlgebra.CanonRace
public import DiagonaLean.Foundations.Computability.ReduceFrom

@[expose] public section

/-! # From the halting problem on canonical machines to equality on `K Σ̈`

The reduction from canonical machines, `canonReduction B C`
  (`Foundations/KleeneAlgebra/CanonRace.lean`),
reduces `HaltCanon` to provable equality in Kleene algebra with commutativity over `ℕ`
(`haltCanon_reducesto_spec`), for each choice of the interpreter constants `B` and the race program
`C`. The halting reduction `KATermEq.fromHaltWith` built from it is in `Undecidable.lean`.

## Main statements

* `haltCanon_reducesto_spec`.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 19
* [R. M. Smullyan, *Undecidability and recursive inseparability*][Smullyan1958]
-/

namespace DiagonaLean.KleeneAlgebra.KATermEq

open DiagonaLean.Foundations.KleeneAlgebra Nat.Partrec DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions

/-- `canonReduction B C` reduces `HaltCanon` to provable equality in Kleene algebra with
commutativity over `ℕ`. -/
theorem haltCanon_reducesto_spec {B : Base} {C : Code} (hB : B.Good) (hC : RaceProg true B C) :
    HaltCanon ⪯_s[canonReduction B C] KATermEqProblem := fun x => by
  have h := haltCanon_iff_rel hB hC x
  simp only [Foundations.KleeneAlgebra.Rel] at h
  exact h

end DiagonaLean.KleeneAlgebra.KATermEq

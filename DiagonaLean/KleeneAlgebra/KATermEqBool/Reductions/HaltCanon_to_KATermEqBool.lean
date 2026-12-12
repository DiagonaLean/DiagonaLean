/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.KATermEqBool.Reductions.Halt_to_KATermEqBool
public import DiagonaLean.Machines.Halt.Inseparable
public import DiagonaLean.Foundations.KleeneAlgebra.BoolCode
public import DiagonaLean.Foundations.KleeneAlgebra.CanonRace
public import DiagonaLean.Foundations.Computability.ReduceFrom

@[expose] public section

/-! # From the halting problem on canonical machines to equality on `K Σ̈` over `{0, 1}`

The reduction from canonical machines, `canonReductionB B C`
(`Foundations/KleeneAlgebra/CanonRace.lean`), reduces `HaltCanon` to provable equality in Kleene
  algebra
with commutativity over `{0, 1}` (`haltCanon_reducesto_spec`), for each choice of the interpreter
constants `B` and the race program `C`. The halting reduction `KATermEqBool.fromHaltWith`
built from it is in `Undecidable.lean`.

## Main statements

* `haltCanon_reducesto_spec`.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 19
* [R. M. Smullyan, *Undecidability and recursive inseparability*][Smullyan1958]
-/

namespace DiagonaLean.KleeneAlgebra.KATermEqBool

open DiagonaLean.Foundations.KleeneAlgebra Nat.Partrec DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions

/-- `canonReductionB B C` reduces `HaltCanon` to provable equality in Kleene algebra with
commutativity over `{0, 1}`. -/
theorem haltCanon_reducesto_spec {B : Base} {C : Code} (hB : B.Good) (hC : RaceProgB true B C) :
    HaltCanon ⪯_s[canonReductionB B C] KATermEqBoolProblem := fun x =>
  (haltCanon_iff_qb hB hC x).trans (by
    change _ ↔ RExp.KAEquiv DComm (canonReductionB B C x).1 (canonReductionB B C x).2
    simpa [QB, Foundations.KleeneAlgebra.Rel, canonReductionB] using kaEquiv_iff_map)

end DiagonaLean.KleeneAlgebra.KATermEqBool

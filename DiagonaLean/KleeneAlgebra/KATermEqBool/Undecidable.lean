/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.KATermEqBool.Reductions.Halt_to_KATermEqBool
public import DiagonaLean.Machines.Halt.Inseparable
public import DiagonaLean.Foundations.KleeneAlgebra.BoolCode
public import DiagonaLean.KleeneAlgebra.KATermEqBool.Reductions.HaltCanon_to_KATermEqBool
public import DiagonaLean.Foundations.Computability.HaltResults
public import DiagonaLean.Foundations.Computability.ReduceFrom

@[expose] public section

/-! # Undecidability of equality on `K Σ̈` over `{0, 1}`

The reduction from canonical machines, `canonReductionB B C`
  (`Foundations/KleeneAlgebra/CanonRace.lean`,
correct by `haltCanon_reducesto_spec` in `Reductions/HaltCanon_to_KATermEqBool.lean`), is proved
computable, so `KATermEqBool.fromHaltWith B C …` is a proved halting reduction to provable
equality in Kleene algebra with commutativity over `{0, 1}`, for each choice of the interpreter
constants `B` and the race program `C`. These exist only classically, so halting-hardness, a
proposition, obtains them in its proof (`KATermEqBool.haltHard`); the problem is undecidable
(`KATermEqBool.not_computablePred`) and no machine decides it under any computable encoding
(`KATermEqBool.not_machineDecidable`).

Independently, no Turing machine decides it under the encoding `encBool` of a pair of expressions as
the binary digits of its code (`not_machineDecidable_kaTermEqBool`), or under any encoding that a
machine computes from `encBool` (`not_machineDecidable_kaTermEqBool_of_conv`). The synthetic result
is in `SynthHardness.lean`.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorems 18 and 19
* [R. M. Smullyan, *Undecidability and recursive inseparability*][Smullyan1958]
-/

namespace DiagonaLean.KleeneAlgebra.KATermEqBool.Reduction

open DiagonaLean.Foundations.KleeneAlgebra Cslib.Turing Nat.Partrec
  DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions DiagonaLean.Machines.Halt.Undecidable

/-- **No Turing machine decides provable equality in Kleene algebra over `{0, 1}`.** -/
theorem not_machineDecidable_kaTermEqBool : ¬ MachineDecidable encBool KATermEqBoolProblem :=
  not_machineDecidable_of_family (ka := true) instCodeB instCodeB_prim
    (fun K l => sbI (rInst K l)) enc_bool iff_bool_ka (fun _ _ h => pos_bool_ka h)
    (fun _ _ h => neg_bool_ka h)

/-- **No Turing machine decides provable equality in Kleene algebra over `{0, 1}`, under any
encoding** that a machine computes from `encBool`. -/
theorem not_machineDecidable_kaTermEqBool_of_conv {enc : InstB → List Bool}
    {R : SingleTapeTM Bool} (hR : ComputesReduction R encBool enc id) :
    ¬ MachineDecidable enc KATermEqBoolProblem :=
  DiagonaLean.Machines.Halt.Inseparable.not_machineDecidable_of_conv
    not_machineDecidable_kaTermEqBool hR

end DiagonaLean.KleeneAlgebra.KATermEqBool.Reduction

namespace DiagonaLean.KleeneAlgebra.KATermEqBool

open DiagonaLean.Foundations.KleeneAlgebra Nat.Partrec DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions

/-- **A proved halting reduction**, given the interpreter constants `B` and the race program `C`. -/
def fromHaltWith (B : Base) (C : Code) (hB : B.Good) (hC : RaceProgB true B C) :
    HaltReduction KATermEqBoolProblem :=
  ⟨canonReductionB B C, (canonReductionB_prim B C).to_comp, haltCanon_reducesto_spec hB hC⟩

-- Halting-hardness and its consequences: the interpreter constants and the race program exist
-- (`exists_base`, `exists_raceProgB`), so the proof obtains them, and only the existence of a
-- reduction is stated.
halt_results KATermEqBoolProblem from
  exists_base.elim fun B hB => (exists_raceProgB true B).elim fun C hC =>
    ⟨fromHaltWith B C hB hC⟩

end DiagonaLean.KleeneAlgebra.KATermEqBool

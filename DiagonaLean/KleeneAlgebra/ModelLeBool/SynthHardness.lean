/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.ModelLeBool.Reductions.Halt_to_ModelLeBool

@[expose] public section

/-! # The failure of inclusion in `L Σ̈` over `{0, 1}` is synthetically halting-hard

The failure of inclusion of languages over `{0, 1}` is synthetically halting-hard
(`ModelLeBool.synthComplFromHalt`), through the reduction of
`Reductions/Halt_to_ModelLeBool.lean`. The undecidability results are in `Undecidable.lean`.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 18
-/

namespace DiagonaLean.KleeneAlgebra.ModelLeBool.Reduction

open DiagonaLean.Foundations.KleeneAlgebra DiagonaLean.Machines.Halt
  DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Synthetic.Definitions

/-- **The failure of inclusion of languages over `{0, 1}` is synthetically halting-hard.**
`HaltProblem` many-one reduces to the failure of inclusion in the language model over `{0, 1}`. -/
def _root_.DiagonaLean.KleeneAlgebra.ModelLeBool.synthComplFromHalt :
    HaltProblem ⪯_s Complement ModelLeBoolProblem :=
  ⟨haltRedB, halt_reducesto_not_modelLeBool_spec⟩

end DiagonaLean.KleeneAlgebra.ModelLeBool.Reduction

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.LangEqBool.Basic
public import DiagonaLean.Foundations.KleeneAlgebra.Race
public import DiagonaLean.Foundations.KleeneAlgebra.Separation

@[expose] public section

/-! # `HaltProblem ⪯_s` the failure of equality on `L Σ̈` over `{0, 1}`

`haltEqRedB` sends `(M, w)` to the equality of `haltEqRed` with each letter `n` replaced by the word
`1ⁿ0`. An injective substitution preserves and reflects language equality (`pl_sb_eq_iff`), so the
reduction lands in the complement of equality over `{0, 1}`.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 18
-/

namespace DiagonaLean.KleeneAlgebra.LangEqBool.Reduction

open DiagonaLean.Foundations.KleeneAlgebra DiagonaLean.Machines.Halt
  DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Synthetic.Definitions

/-- The equality of `haltEqRed p`, with each letter `n` replaced by the word `1ⁿ0`. -/
def haltEqRedB (p : EncodableTM Bool × List Bool) : InstB := sbI (haltEqRed p)

/-- `haltEqRedB` reduces `HaltProblem` to the failure of language equality over `{0, 1}`. -/
theorem halt_reducesto_not_langEqBool_spec :
    HaltProblem ⪯_s[haltEqRedB] Complement LangEqBoolProblem :=
  fun p => (halt_iff_not_modelLe p).trans (not_congr
    ((modelLe_iff_langEq _).trans (pl_sb_eq_iff cd_injective).symm))

end DiagonaLean.KleeneAlgebra.LangEqBool.Reduction

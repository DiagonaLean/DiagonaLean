/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.Foundations.KleeneAlgebra.Inequality

@[expose] public section

/-! # Equality on `L Σ̈` over `{0, 1}`

An instance (`InstB`) is a pair of expressions over the doubled alphabet `Bool ⊕ Bool`, in which
every left letter commutes with every right letter (`DComm`). `DecisionProblem` asks whether the two
sides have the same language in the model `TD.pl`, that is, whether they are equal in `L Σ̈` for
`Σ = {0, 1}`. `LangEqBoolProblem` names it.

To audit the definition, read `decisionProblem_mk`: the problem on a pair `(e, f)` in its curried
form.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 18, Section 3
-/

namespace DiagonaLean.KleeneAlgebra.LangEqBool

open DiagonaLean.Foundations.KleeneAlgebra

/-! ### The problem on instances, for the reductions and the computability statements -/

/-- **The problem on a pair `(e, f)` of expressions**, for the reductions and the computability
statements: equality of the languages of `e` and `f`. Read it curried, `decisionProblem_mk`. -/
def DecisionProblem : InstB → Prop
  | (e, f) => TD.pl (FreePreKA.mk e : TD Bool) = TD.pl (FreePreKA.mk f)

/-- Equality on `L Σ̈` over `Σ = {0, 1}`. -/
abbrev LangEqBoolProblem : InstB → Prop := DecisionProblem

/-- The problem on a pair `(e, f)` of expressions is the curried problem. -/
@[simp] theorem decisionProblem_mk (e f : RExp (Bool ⊕ Bool)) :
    DecisionProblem (e, f) ↔ TD.pl (FreePreKA.mk e : TD Bool) = TD.pl (FreePreKA.mk f) := Iff.rfl

end DiagonaLean.KleeneAlgebra.LangEqBool

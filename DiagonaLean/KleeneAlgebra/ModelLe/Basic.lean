/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.Foundations.KleeneAlgebra.Inequality

@[expose] public section

/-! # Inclusion in `L Σ̈`

An instance (`Inst`) is a pair of expressions over the doubled alphabet `ℕ ⊕ ℕ`, in which every left
letter commutes with every right letter (`DComm`). `DecisionProblem` asks whether the language of
the first side is contained in the language of the second in the model `TD.pl`, that is, whether
`e ≤ f` holds in `L Σ̈` for `Σ = ℕ`. `ModelLeProblem` names it.

To audit the definition, read `decisionProblem_mk`: the problem on a pair `(e, f)` in its curried
form.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorem 18, Section 3
-/

namespace DiagonaLean.KleeneAlgebra.ModelLe

open DiagonaLean.Foundations.KleeneAlgebra

/-! ### The problem on instances, for the reductions and the computability statements -/

/-- **The problem on a pair `(e, f)` of expressions**, for the reductions and the computability
statements: inclusion of the language of `e` in that of `f`. Read it curried, `decisionProblem_mk`.
-/
def DecisionProblem : Inst → Prop
  | (e, f) => TD.pl (FreePreKA.mk e : TD ℕ) ≤ TD.pl (FreePreKA.mk f)

/-- Inclusion in `L Σ̈` over `Σ = ℕ`. -/
abbrev ModelLeProblem : Inst → Prop := DecisionProblem

/-- The problem on a pair `(e, f)` of expressions is the curried problem. -/
@[simp] theorem decisionProblem_mk (e f : RExp (ℕ ⊕ ℕ)) :
    DecisionProblem (e, f) ↔ TD.pl (FreePreKA.mk e : TD ℕ) ≤ TD.pl (FreePreKA.mk f) := Iff.rfl

end DiagonaLean.KleeneAlgebra.ModelLe

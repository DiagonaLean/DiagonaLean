/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.KleeneAlgebra.TermEq.Basic
public import DiagonaLean.Foundations.KleeneAlgebra.Race

@[expose] public section

/-! # `HaltProblem ⪯_s` equality on `T Σ̈`

`reduction B C` sends a `HaltProblem` instance `p` to the instance (`rInst`) of the race program of
`p` over `ℕ`. By Smullyan's argument, `p` halts iff the two sides are provably equal in pre-Kleene
algebra with commutativity (`halt_iff_rel`). The constants `B` and `C` are the interpreter's table
and the race program from the recursion theorem.

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Theorems 18 and 19
-/

namespace DiagonaLean.KleeneAlgebra.TermEq.Reduction

open DiagonaLean.Foundations.KleeneAlgebra Nat.Partrec DiagonaLean.Foundations.Computability
  DiagonaLean.Machines.Halt

/-- `reduction B C` reduces `HaltProblem` to provable equality in pre-Kleene algebra with
commutativity. -/
theorem halt_reducesto_termEq_spec {B : Base} {C : Code} (hB : B.Good)
    (hC : RaceProg false B C) : HaltProblem ⪯_s[reduction B C] TermEqProblem := fun p => by
  have h := halt_iff_rel hB hC p
  simp only [Foundations.KleeneAlgebra.Rel] at h
  exact h

end DiagonaLean.KleeneAlgebra.TermEq.Reduction

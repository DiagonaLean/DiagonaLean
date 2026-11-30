/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.MatMort.SynthHardness
public import DiagonaLean.MatrixGame.Reductions.MatMort_to_MatrixGame
public import DiagonaLean.Foundations.Computability.ReduceFrom

@[expose] public section

/-! # The matrix game is synthetically halting-hard

Matrix mortality is synthetically halting-hard (`MatMort.synthFromHalt`), and
`MatrixGame.synthFromMatMort` reduces it to the matrix game, so the matrix game is synthetically
halting-hard (`MatrixGame.synthFromHalt`). The undecidability results are in
`Undecidable.lean`.

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.MatrixGame.Reduction

open DiagonaLean.Synthetic.Definitions DiagonaLean.Synthetic.Notation

/-- **The matrix game is synthetically halting-hard.** -/
@[undecReduction] def _root_.DiagonaLean.MatrixGame.synthFromHalt :
    SynthHaltReduction DecisionProblem := by
  reduce_from MatMort.synthFromHalt via synthFromMatMort

end DiagonaLean.MatrixGame.Reduction

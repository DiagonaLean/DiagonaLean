/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akhilesh Balaji, Prathamesh TVH
-/
module

public import DiagonaLean.Matrices.MatMort.Reductions.PCP_to_MatMort
public import DiagonaLean.Correspondence.PCP.SynthHardness

@[expose] public section

/-! # Matrix mortality is synthetically halting-hard

Mortality of finite sets of `3 × 3` integer matrices is synthetically halting-hard
(`MatMort.synthFromHalt`), by the reduction from PCP over `S23` of `Reductions/PCP_to_MatMort.lean`.
The undecidability results are in `Undecidable.lean`.

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.Matrices.MatMort.Reduction

open DiagonaLean.Correspondence.PCP DiagonaLean.Matrices.MatMort DiagonaLean.Synthetic.Definitions

/-- **Matrix mortality of `3 × 3` integer matrices is synthetically halting-hard.** It is reduced
from PCP over the alphabet `S23 = {2, 3}` through `matImage`. -/
@[undecReduction] def _root_.DiagonaLean.Matrices.MatMort.synthFromHalt :
    SynthHaltReduction DecisionProblem := by
  reduce_from_pcp over_letters (0 : S23) (1 : S23) with matImage
    using pcp_reducesto_matMort_spec

end DiagonaLean.Matrices.MatMort.Reduction

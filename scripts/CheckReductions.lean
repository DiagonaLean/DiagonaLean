/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean

/-! # Checking that every reduction is a compiled definition

Run by CI: fails if any reduction in the library is not computed by a compiled definition.
See `DiagonaLean.Synthetic.ReductionCheck` for the rules. -/

#check_reductions

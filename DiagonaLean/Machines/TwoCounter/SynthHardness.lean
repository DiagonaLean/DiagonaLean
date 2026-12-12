/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Machines.TwoCounter.Reductions.ListHalt_to_TwoCounter
public import DiagonaLean.Foundations.Computability.ReduceFrom

@[expose] public section

/-! # Halting of two-counter machines is synthetically halting-hard

`listToTwoCounter` (`Reductions/ListHalt_to_TwoCounter.lean`) many-one reduces halting of list
machines given by a table to halting of two-counter machines from address 0 with both counters zero
(`listHalt_reducesto_twoCounter_spec`). Halting of list machines is synthetically halting-hard
(`ListHalt.synthFromHalt`), so halting of two-counter machines is (`TwoCounter.synthFromHalt`). The
theorem is due to Minsky. The undecidability results are in `Undecidable.lean`.

## Main statements

* `TwoCounter.synthFromHalt`: the halting problem reduces to halting of two-counter machines.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967], Section 14.1
-/

namespace DiagonaLean.Machines.TwoCounter.Reduction

open DiagonaLean.Foundations.Computability DiagonaLean.Synthetic.Definitions

/-- **Halting of two-counter machines is synthetically halting-hard**: halting of list machines
is (`ListHalt.synthFromHalt`), and `listToTwoCounter` reduces it to halting of two-counter
machines. -/
@[undecReduction] def _root_.DiagonaLean.Machines.TwoCounter.synthFromHalt :
    SynthHaltReduction DecisionProblem := by
  synth_reduce_from ListHalt.synthFromHalt with (listToTwoCounter none)
    using (listHalt_reducesto_twoCounter_spec none)

end DiagonaLean.Machines.TwoCounter.Reduction

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Machines.TwoCounter.Reductions.ListHalt_to_TwoCounter
public import DiagonaLean.Foundations.Computability.HaltResults

@[expose] public section

/-! # Undecidability of halting for two-counter machines

`listToTwoCounter` (`Reductions/ListHalt_to_TwoCounter.lean`) reduces halting of list machines
given by a table to halting of two-counter machines from address 0 with both counters zero
(`listHalt_reducesto_twoCounter_spec`), and it is primitive recursive (`listToTwoCounter_prim`).
Halting of list machines is halting-hard (`ListHalt.fromHalt`), so halting of two-counter machines
is (`TwoCounter.fromHalt`). The theorem is due to Minsky. The synthetic result is in
`SynthHardness.lean`.

## Main statements

* `TwoCounter.fromHalt`: halting of two-counter machines is halting-hard.
* By `halt_results`: `TwoCounter.haltHard`, `TwoCounter.not_computablePred`,
  `TwoCounter.not_machineDecidable`. Halting of two-counter machines is halting-hard and
  undecidable, and no Turing machine decides it under any computable encoding of programs.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967], Section 14.1
-/

namespace DiagonaLean.Machines.TwoCounter

open DiagonaLean.Machines.TwoCounter.Reduction DiagonaLean.Foundations.Computability

/-- **Halting of two-counter machines from zero counters is halting-hard**: halting of list
machines is (`ListHalt.fromHalt`), and `listToTwoCounter` reduces it to halting of two-counter
machines and is primitive recursive. -/
def fromHalt : HaltReduction DecisionProblem := by
  hard_reduce_from ListHalt.fromHalt with (listToTwoCounter none)
    using (listHalt_reducesto_twoCounter_spec none)

halt_results DecisionProblem from fromHalt

end DiagonaLean.Machines.TwoCounter

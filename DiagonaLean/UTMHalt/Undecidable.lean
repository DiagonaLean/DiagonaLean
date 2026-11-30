/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aristotle (Harmonic), Akhilesh Balaji
-/
module

public import DiagonaLean.UTMHalt.Reductions.Halt_to_UTMHalt
public import DiagonaLean.UTMHalt.UniversalTuringMachine.Existence

@[expose] public section

/-! # Undecidability of the UTM halting problem

No Turing machine decides the halting problem of a weakly universal machine
(`not_exists_haltDeciderFor_of_isWeaklyUniversal`). A weakly universal machine exists
(`exists_isWeaklyUniversal`), so some machine has an undecidable halting problem
(`exists_not_exists_haltDeciderFor`). The statement is about machines: the machine is obtained
classically, so there is no many-one reduction to `UTMHaltProblem`.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
-/

namespace DiagonaLean.UTMHalt.Reduction

open Cslib.Turing SingleTapeTM DiagonaLean.Halt DiagonaLean.Halt.Encoding
  DiagonaLean.UTMHalt.UniversalTuringMachine DiagonaLean.Halt.Undecidable

/-- **The halting problem of a single weakly universal machine is undecidable.** -/
theorem not_exists_haltDeciderFor_of_isWeaklyUniversal (hU : IsWeaklyUniversal U) :
    ¬ ∃ D : SingleTapeTM Bool, IsHaltDeciderFor U D := by
  rintro ⟨D, hD⟩
  exact halt_undecidable
    ⟨D, isHaltDecider_of_isHaltDeciderFor hU hD⟩

/-- **Some weakly universal machine has an undecidable halting problem.** -/
theorem exists_not_exists_haltDeciderFor :
    ∃ U : SingleTapeTM Bool,
      IsWeaklyUniversal U ∧ ¬ ∃ D : SingleTapeTM Bool, IsHaltDeciderFor U D :=
  let ⟨U, hU⟩ := exists_isWeaklyUniversal
  ⟨U, hU, not_exists_haltDeciderFor_of_isWeaklyUniversal hU⟩

end DiagonaLean.UTMHalt.Reduction

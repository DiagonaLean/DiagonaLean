/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Synthetic.Tactics.UndecFrom
public import DiagonaLean.Correspondence.MPCP.Reductions.Halt_to_MPCP
public import DiagonaLean.Correspondence.MPCP.AlphabetLift
public import DiagonaLean.Foundations.Codes.Tactic

@[expose] public section

/-! # MPCP is synthetically halting-hard

`MPCP.synthFromHalt`, through `haltToMpcpNorm` (`Reductions/Halt_to_MPCP.lean`), many-one reduces
the halting problem to MPCP over the fixed alphabet `Alpha ℕ Sym2`, so MPCP is synthetically
halting-hard there. MPCP is a functor on codes (`AlphabetLift.lean`), so it is synthetically
halting-hard over every alphabet with two distinct letters (`MPCP.synthFromHaltOver`), for instance
over `Bool` (`MPCP.synthFromHaltBool`). The undecidability results, from a halting reduction proved
computable, are in `Undecidable.lean`.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
* [Y. Forster, E. Heiter, G. Smolka,
  *Verification of PCP-Related Computational Reductions in Coq*][ForsterHeiterSmolka2018]
-/

namespace DiagonaLean.Correspondence.MPCP.Reduction

open Cslib.Turing SingleTapeTM DiagonaLean.Correspondence.PCP DiagonaLean.Correspondence.MPCP
  DiagonaLean.Machines.Halt
  DiagonaLean.Machines.Halt.Encoding DiagonaLean.Foundations.Computability.Normalize
  DiagonaLean.Synthetic.Definitions

/-- **MPCP is synthetically halting-hard over the fixed alphabet `Alpha ℕ Sym2`.** The halting
problem many-one reduces to MPCP over the fixed alphabet `Alpha ℕ Sym2`, through `haltToMpcpNorm`.
-/
def _root_.DiagonaLean.Correspondence.MPCP.synthFromHalt :
    HaltProblem ⪯_s (@MPCP.DecisionProblem (Alpha ℕ Sym2)) :=
  ⟨haltToMpcpNorm, halt_reducesto_mpcp_spec⟩

end DiagonaLean.Correspondence.MPCP.Reduction

namespace DiagonaLean.Correspondence.MPCP.Reduction

open DiagonaLean.Correspondence.PCP DiagonaLean.Synthetic.Definitions

variable {α : Type}

/-- **MPCP is synthetically halting-hard over any alphabet `α` with two distinct letters `b0`,
`b1`.** -/
def _root_.DiagonaLean.Correspondence.MPCP.synthFromHaltOver (b0 b1 : α) (hne : b0 ≠ b1) :
    SynthHaltReduction (@MPCP.DecisionProblem α) := by
  code_lift mpcpFunctor from MPCP.synthFromHalt

/-- **MPCP over `Bool` is synthetically halting-hard.** -/
@[undecReduction] def _root_.DiagonaLean.Correspondence.MPCP.synthFromHaltBool :
    SynthHaltReduction MPCProblem :=
  MPCP.synthFromHaltOver false true Bool.false_ne_true

end DiagonaLean.Correspondence.MPCP.Reduction

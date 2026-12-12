/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Cslib.Foundations.Data.BiTape
public import DiagonaLean.Machines.Halt.Basic
public import DiagonaLean.Foundations.Computability.Normalize.Properties

@[expose] public section

/-! # Normalisation of Turing machines

Reductions that encode configurations as strings, such as the reductions from the halting problem
to MPCP (`Correspondence/MPCP/Reductions/Halt_to_MPCP.lean`) and to string rewriting
(`Rewriting/SemiThue/Reductions/Halt_to_SemiThue.lean`), assume that the machine never writes a
blank (`NoBlankWrites`) and never moves left at the left end of its tape (`NoLeftBoundary`),
both in `Conditions.lean`.

`normalize_tm` removes both assumptions: every machine over the alphabet `Bool` can be
replaced, together with its input, by a machine over the alphabet `Bool × Bool` satisfying
both conditions and halting exactly when the original machine halts.

The witnesses are the construction `normTM` (see `Normalize.Machine`) together with the
encoded input `encInput`: the tape of `normTM tm` carries a marker in its leftmost cell and the
bi-infinite tape of `tm` folded onto the cells to the right of the marker, with a blank written
by `tm` represented by a dedicated non-blank symbol.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
-/

open Cslib.Turing SingleTapeTM

namespace DiagonaLean.Foundations.Computability.Normalize

open DiagonaLean.Machines.Halt

/-- Every Turing machine `tm` over `Bool` and input `w` can be normalised: there are a
machine `tm'` over `Bool × Bool` and an input `w'` such that `tm'` never writes a blank,
never moves left at the left end of its tape on input `w'`, and halts on `w'` exactly when
`tm` halts on `w`. -/
theorem normalize_tm (tm : SingleTapeTM Bool) (w : List Bool) :
    ∃ (tm' : SingleTapeTM (Bool × Bool)) (w' : List (Bool × Bool)),
      NoBlankWrites tm' ∧ NoLeftBoundary tm' w' ∧ (Halts tm w ↔ Halts tm' w') :=
  ⟨normTM tm, encInput w, normTM_noBlankWrites tm, normTM_noLeftBoundary tm w,
    halts_normTM_iff tm w⟩

/-- The normalised machine of `M`, with its states `M.State × Ctrl` encoded by `M.stateEncodable`
and the `Encodable` instance of `Ctrl`, both computable. The reductions from the halting problem
through MPCP, PCP and string rewriting use it. -/
abbrev normEnc (M : DiagonaLean.Machines.Halt.Encoding.EncodableTM Bool) :
    DiagonaLean.Machines.Halt.Encoding.EncodableTM Sym2 :=
  letI := M.stateEncodable
  ⟨normTM M.toSingleTapeTM, (inferInstance : Encodable (M.State × Ctrl))⟩

end DiagonaLean.Foundations.Computability.Normalize

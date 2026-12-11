/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Backward
public import DiagonaLean.Correspondence.MPCP.AlphabetLift
public import DiagonaLean.Foundations.Computability.Normalize.Normalize

@[expose] public section

/-! # Halt ⪯_s MPCP

Reduction from the halting problem to MPCP following the Hopcroft–Ullman construction. Solutions to
`DecisionProblem (startTile tm w) (haltTiles tm)` encode halting computation histories of `tm` on
`w`. The main result is `halt_iff_mpcp`, subject to `NoBlankWrites` and `NoLeftBoundary`.

The reduction `haltToMpcpNorm` first normalizes the machine and its input with
`Foundations.Computability.Normalize`, so that both conditions hold, then renames states to their
codes (`Alpha.map`), over the fixed alphabet `Alpha ℕ Sym2` (`halt_reducesto_mpcp_spec`). The
packaged reduction `MPCP.synthFromHalt` is in `SynthHardness.lean`.

The tiles are defined in `HaltToMPCP/Tiles.lean`, the direction from halting to a solution
(`mHasSolution_if_halt`) is proved in `HaltToMPCP/Forward.lean`, and the converse
(`halt_if_mHasSolution`) in `HaltToMPCP/Backward.lean`.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
* [Y. Forster, E. Heiter, G. Smolka,
  *Verification of PCP-Related Computational Reductions in Coq*][ForsterHeiterSmolka2018]
-/

namespace DiagonaLean.Correspondence.MPCP.Reduction

open Cslib.Turing SingleTapeTM DiagonaLean.Correspondence.PCP DiagonaLean.Correspondence.MPCP
  DiagonaLean.Machines.Halt
  DiagonaLean.Foundations.Computability
  DiagonaLean.Machines.Halt.Encoding DiagonaLean.Foundations.Computability.Normalize
  DiagonaLean.Synthetic.Definitions

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Under `NoBlankWrites tm.toSingleTapeTM` and `NoLeftBoundary tm.toSingleTapeTM w`,
`tm.toSingleTapeTM` halts on `w` iff the MPCP instance `(startTile tm w, haltTiles tm)` has a
solution. -/
theorem halt_iff_mpcp (tm : EncodableTM Symbol)
    (h_nbw : NoBlankWrites tm.toSingleTapeTM) (w : List Symbol)
    (h_nlb : NoLeftBoundary tm.toSingleTapeTM w) [Encodable Symbol] :
    Halts tm.toSingleTapeTM w ↔
      MPCP.Solvable (startTile tm.toSingleTapeTM w) (haltTiles tm) :=
    by
    apply Iff.intro
    · intro h
      apply mHasSolution_if_halt
      · exact h_nbw
      · exact h_nlb
      · exact h
    · intro hd
      apply halt_if_mHasSolution
      · exact h_nbw
      · exact h_nlb
      · exact hd

/-- **The reduction.** The function witnessing `HaltProblem ⪯_s MPCP`: it normalizes the machine
and input to satisfy `NoBlankWrites` and `NoLeftBoundary`, builds the MPCP instance of
`halt_iff_mpcp`, and renames states by `tm.stateEncodable` composed with the `Encodable` instance
for the normalizer's control states. -/
def haltToMpcpNorm (p : EncodableTM Bool × List Bool) :
    Tile (Alpha ℕ Sym2) × Stack (Alpha ℕ Sym2) :=
  let tm := normEnc p.1
  letI := tm.stateEncodable
  (Tile.map (Alpha.map Encodable.encode) (startTile tm.toSingleTapeTM (encInput p.2)),
    (haltTiles tm).map (Tile.map (Alpha.map Encodable.encode)))

/-- `haltToMpcpNorm` witnesses that the halting problem many-one reduces to MPCP over the fixed
alphabet `Alpha ℕ Sym2`. -/
theorem halt_reducesto_mpcp_spec :
    HaltProblem ⪯_s[haltToMpcpNorm]
      (@MPCP.DecisionProblem (Alpha ℕ Sym2)) := by
  rintro ⟨tm, w⟩
  change Halts tm.toSingleTapeTM w ↔ _
  let normTMEnc := normEnc tm
  let _ := normTMEnc.stateEncodable
  rw [halts_normTM_iff tm.toSingleTapeTM w,
    halt_iff_mpcp normTMEnc (normTM_noBlankWrites tm.toSingleTapeTM) (encInput w)
      (normTM_noLeftBoundary tm.toSingleTapeTM w)]
  exact mpcp_map_iff _ (Alpha.map_injective Encodable.encode_injective) _ _

end DiagonaLean.Correspondence.MPCP.Reduction

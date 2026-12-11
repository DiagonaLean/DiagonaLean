/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.TeamGame.Coding
public import DiagonaLean.Games.TeamGame.Finite
public import DiagonaLean.Games.TeamGame.Winning
public import DiagonaLean.Games.TeamGame.Basic
public import DiagonaLean.Foundations.Computability.Normalize.Normalize
public import DiagonaLean.Synthetic.HaltReduction
public import DiagonaLean.Synthetic.Tactics.ReductionPath

@[expose] public section

/-! # Halting reduces to team games

A single-tape machine that never writes a blank and never moves left at the left end of its tape
halts on `w` iff its list machine halts from the initial configuration
(`Foundations.Computability.ListMachine.halts_iff`). The reduction `haltToTeamGame v` normalises
the machine and its input (`Foundations.Computability.Normalize`), takes the game of variant `v` of
the normalised list machine, and codes its positions and actions as natural numbers (`codeGame`).
The target of the reachability variant is the passed check; the bad positions of the safety
variant are the failed check and the halting head. Every position has a successor for every two
actions (`succs_ne_nil`), so the game is total (`total_codeGame`).

By `winReach_iff_halts`, the reachability variant reduces the halting problem to team reachability
games (`halt_reducesto_teamReach_spec`). By `winSafety_iff_not_halts`,
the safety variant reduces the halting problem to the complement of team safety games
(`halt_reducesto_not_teamSafety_spec`). The packaged reductions are in `SynthHardness.lean`.

## References

* [G. L. Peterson, J. H. Reif, *Multiple-person alternation*][PetersonReif1979]
* [A. Pnueli, R. Rosner, *Distributed reactive systems are hard to synthesize*][PnueliRosner1990]
* D. Berwanger, Ł. Kaiser, *Information tracking in distributed games*, talk at ACTS 2010 (slides)
-/

namespace DiagonaLean.Games.TeamGame.Reduction

open Cslib.Turing DiagonaLean.Machines.Halt DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Foundations.Computability.ListMachine DiagonaLean.Foundations.Computability.Normalize
  DiagonaLean.Synthetic.Definitions

/-- The goal of a variant: the passed check for reachability, the failed check and the halting
head for safety. -/
def goalOf {Q Γ : Type} : Variant → List (Pos Q Γ)
  | .reach => [.ok]
  | .safety => [.err, .hlt]

/-- `teamMachine p` is the normalised machine of `p.1`. -/
abbrev teamMachine (p : EncodableTM Bool × List Bool) : SingleTapeTM Sym2 :=
  (normEnc p.1).toSingleTapeTM

/-- `teamCells p` lists the cells of the initial configuration of `teamMachine p` on the
normalised input of `p.2`. -/
def teamCells (p : EncodableTM Bool × List Bool) :
    List (Cell (teamMachine p).State (Option Sym2)) :=
  cells (cfgOf (teamMachine p) (teamMachine p).q₀ (BiTape.mk₁ (encInput p.2)))

/-- `teamSuccs var p` is the successor function of the game of variant `var` of the list machine
of `teamMachine p`, from the cells `teamCells p`. -/
def teamSuccs (var : Variant) (p : EncodableTM Bool × List Bool) :
    Pos (teamMachine p).State (Option Sym2) → Move (teamMachine p).State (Option Sym2) →
      Move (teamMachine p).State (Option Sym2) → List (Pos (teamMachine p).State (Option Sym2)) :=
  letI := (normEnc p.1).stateEncodable
  letI : DecidableEq (normEnc p.1).State := Encodable.decidableEqOfEncodable _
  succs (tmAct (teamMachine p)) none (teamCells p) var

/-- **The reduction.** For a variant, a machine and an input: the game of that variant of the
normalised list machine from the initial configuration, with positions and actions coded as
natural numbers. -/
def haltToTeamGame (var : Variant) (p : EncodableTM Bool × List Bool) : Game ℕ ℕ ℕ :=
  letI := (normEnc p.1).stateEncodable
  letI := (normEnc p.1).stateFintype
  codeGame Encodable.encode Encodable.encode .start (teamSuccs var p) observe
    (allPos (enumAll (teamMachine p).State) (enumAll (Option Sym2)) (teamCells p).length)
    (allMoves (enumAll (teamMachine p).State) (enumAll (Option Sym2))) (goalOf var)

/-- The reachability variant of `haltToTeamGame`. -/
def haltToTeamReach : EncodableTM Bool × List Bool → Game ℕ ℕ ℕ := haltToTeamGame .reach

/-- The safety variant of `haltToTeamGame`. -/
def haltToTeamSafety : EncodableTM Bool × List Bool → Game ℕ ℕ ℕ := haltToTeamGame .safety

/-- `haltToTeamReach` witnesses the reduction from the halting problem to team reachability
games. -/
theorem halt_reducesto_teamReach_spec : HaltProblem ⪯_s[haltToTeamReach] DecisionProblem := by
  rintro ⟨M, w⟩
  change Halts M.toSingleTapeTM w ↔ _
  let := (normEnc M).stateEncodable
  let := (normEnc M).stateFintype
  let : DecidableEq (normEnc M).State := Encodable.decidableEqOfEncodable _
  have hqs : ∀ q : (normEnc M).State, q ∈ enumAll (normEnc M).State := mem_enumAll
  have hcs : ∀ c : Option Sym2, c ∈ enumAll (Option Sym2) := mem_enumAll
  rw [halts_normTM_iff, halts_iff (normTM_noBlankWrites _) (normTM_noLeftBoundary _ _),
    ← winReach_iff_halts]
  simp only [haltToTeamReach, haltToTeamGame, teamCells, teamSuccs]
  rw [decisionProblem_iff, and_iff_right (total_codeGame ((mem_allPos hqs hcs Pos.start).2 trivial)
      (fun p hp a₀ _ a₁ _ => succs_closed hqs hcs _ _ _ _ p hp a₀ a₁)
      fun p _ a₀ _ a₁ _ => succs_ne_nil _ _ _ _ p a₀ a₁),
    teamWinsReach_codeGame_iff Encodable.encode_injective Encodable.encode_injective
      ((mem_allPos hqs hcs Pos.start).2 trivial)
      (fun p hp a₀ _ a₁ _ => succs_closed hqs hcs _ _ _ _ p hp a₀ a₁) (mem_allMoves hqs hcs _)]
  simp only [goalOf, List.mem_singleton, mem_allMoves hqs hcs, and_self, implies_true, true_and]
  rfl

/-- `haltToTeamSafety` witnesses the reduction from the halting problem to the complement of team
safety games. -/
theorem halt_reducesto_not_teamSafety_spec :
    HaltProblem ⪯_s[haltToTeamSafety] Complement DecisionProblemSafety := by
  rintro ⟨M, w⟩
  change Halts M.toSingleTapeTM w ↔ _
  let := (normEnc M).stateEncodable
  let := (normEnc M).stateFintype
  let : DecidableEq (normEnc M).State := Encodable.decidableEqOfEncodable _
  have hqs : ∀ q : (normEnc M).State, q ∈ enumAll (normEnc M).State := mem_enumAll
  have hcs : ∀ c : Option Sym2, c ∈ enumAll (Option Sym2) := mem_enumAll
  rw [halts_normTM_iff, halts_iff (normTM_noBlankWrites _) (normTM_noLeftBoundary _ _),
    ← not_iff_not, ← winSafety_iff_not_halts]
  simp only [haltToTeamSafety, haltToTeamGame, teamCells, teamSuccs,
    Synthetic.Definitions.Complement, not_not]
  rw [decisionProblemSafety_iff,
    and_iff_right (total_codeGame ((mem_allPos hqs hcs Pos.start).2 trivial)
      (fun p hp a₀ _ a₁ _ => succs_closed hqs hcs _ _ _ _ p hp a₀ a₁)
      fun p _ a₀ _ a₁ _ => succs_ne_nil _ _ _ _ p a₀ a₁),
    teamWinsSafety_codeGame_iff Encodable.encode_injective Encodable.encode_injective
      ((mem_allPos hqs hcs Pos.start).2 trivial)
      (fun p hp a₀ _ a₁ _ => succs_closed hqs hcs _ _ _ _ p hp a₀ a₁) (mem_allMoves hqs hcs _)]
  simp only [goalOf, List.mem_cons, List.not_mem_nil, or_false, not_or, mem_allMoves hqs hcs,
    and_self, implies_true, true_and]
  rfl

/-- Team reachability games are displayed as "Team reachability game". -/
instance : Synthetic.ReductionChain.ProblemName (@DecisionProblem ℕ ℕ ℕ _ _) :=
  ⟨"Team reachability game"⟩

end DiagonaLean.Games.TeamGame.Reduction

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.TeamGame.Primrec
public import DiagonaLean.TeamGame.Reductions.Halt_to_TeamGame

@[expose] public section

/-! # Halting of list machines reduces to team games, computably

An instance of `ListHalt` is a program `p` of a list machine on numeric states, a start state `q₀`
and a tape. `listToTeamGame var (p, q₀, tape)` is the game of variant `var` of the machine of `p`
from its start configuration (`Construction.lean`), on numeric states: its positions are those
whose Init counter is at most the length of the initial row and whose cells have states in
`ListHalt.states p q₀`, its actions output such cells, and positions and actions are coded by
their `Primcodable` instances (`posCode`, `moveCode`).

The states of the machine of `p` are in `ListHalt.states p q₀` (`actIn_act`), so the listed
positions are closed under successors and the winning strategies of `Winning.lean` choose listed
actions (`winReachIn_iff_halts`, `winSafetyIn_iff_not_halts`). Every position has a successor for
every two actions (`succs_ne_nil`), so the coded game is total (`total_codeGame`). Hence the
reachability variant reduces halting of list machines to team reachability games
(`listHalt_reducesto_teamReach_spec`), and the safety variant reduces it to the complement of team
safety games (`listHalt_reducesto_not_teamSafety_spec`). The reduction is primitive recursive
(`listToTeamGame_prim`): it computes the successors through `succsP`, which reads the rules of the
program instead of a transition function (`succsP_eq`).

## Main statements

* `listHalt_reducesto_teamReach_spec`, `listHalt_reducesto_not_teamSafety_spec`: correctness.
* `listToTeamGame_prim`: the reduction is primitive recursive.

## References

* [G. L. Peterson, J. H. Reif, *Multiple-person alternation*][PetersonReif1979]
* D. Berwanger, Ł. Kaiser, *Information tracking in distributed games*, talk at ACTS 2010 (slides)
-/

namespace DiagonaLean.TeamGame.Reduction

open DiagonaLean.Foundations.Computability DiagonaLean.Foundations.Computability.ListMachine
  DiagonaLean.Foundations.Computability.Normalize DiagonaLean.Synthetic.Definitions

/-- The code of a position on numeric states, by its `Primcodable` instance. -/
def posCode (x : Pos ℕ (Option Sym2)) : ℕ := @Encodable.encode _ Primcodable.toEncodable x

/-- The code of an action on numeric states, by its `Primcodable` instance. -/
def moveCode (a : Move ℕ (Option Sym2)) : ℕ := @Encodable.encode _ Primcodable.toEncodable a

/-- The cells of the start configuration in state `q` on `tape`. -/
def initRow (q : ℕ) (tape : List (Option Sym2)) : List (Cell ℕ (Option Sym2)) :=
  .head q (tape.headD none) :: tape.tail.map .plain

/-- **The reduction.** For a variant and an instance `(p, q₀, tape)` of `ListHalt`: the game of
that variant of the machine of `p` from state `q₀` on `tape`, on the positions and actions whose
states are those of `p` and `q₀`, coded as natural numbers. -/
def listToTeamGame (var : Variant)
    (x : ListHalt.Program (Option Sym2) × ℕ × List (Option Sym2)) : Game ℕ × ℕ :=
  (codeGame posCode moveCode .start (succsP x.1 none (initRow x.2.1 x.2.2) var) observe
    (allPos (ListHalt.states x.1 x.2.1) ListHalt.cells (initRow x.2.1 x.2.2).length)
    (allMoves (ListHalt.states x.1 x.2.1) ListHalt.cells) (goalOf var), 0)

/-! ### Correctness -/

/-- `posCode` is injective. -/
theorem posCode_injective : Function.Injective posCode :=
  @Encodable.encode_injective _ Primcodable.toEncodable

/-- `moveCode` is injective. -/
theorem moveCode_injective : Function.Injective moveCode :=
  @Encodable.encode_injective _ Primcodable.toEncodable

/-- The cells of the start configuration are `initRow`. -/
theorem initRow_eq (q : ℕ) (tape : List (Option Sym2)) :
    initRow q tape = cells (ListHalt.start none q tape) := by
  simp [initRow, cells, ListHalt.start]

/-- The states that the machine of `p` enters are states of `p` and `q₀`. -/
theorem actIn_act (p : ListHalt.Program (Option Sym2)) (q₀ q : ℕ) (c : Option Sym2) :
    ActIn (ListHalt.states p q₀) (ListHalt.act p q c) := by
  unfold ListHalt.act
  cases h : ListHalt.rule? p q c with
  | none => trivial
  | some r =>
    obtain ⟨⟨k, m, q', b⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hs : q' ∈ ListHalt.states p q₀ :=
      List.mem_dedup.2 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some he,
        rfl⟩))
    cases m <;> simpa [ListHalt.toAct, ActIn] using hs

/-- The listed positions of an instance are closed under its successors for listed actions. -/
theorem succsP_closed (var : Variant) (p : ListHalt.Program (Option Sym2)) (q₀ : ℕ)
    (tape : List (Option Sym2)) :
    ∀ x ∈ allPos (ListHalt.states p q₀) ListHalt.cells (initRow q₀ tape).length,
      ∀ a₀ ∈ allMoves (ListHalt.states p q₀) ListHalt.cells,
      ∀ a₁ ∈ allMoves (ListHalt.states p q₀) ListHalt.cells,
      ∀ x' ∈ succsP p none (initRow q₀ tape) var x a₀ a₁,
        x' ∈ allPos (ListHalt.states p q₀) ListHalt.cells (initRow q₀ tape).length := by
  intro x hx a₀ ha₀ a₁ _
  rw [succsP_eq]
  exact succs_closed_of_mem mem_enumAll _ _ _ _ x hx a₀ ha₀ a₁

/-- The game of an instance is total. -/
theorem total_listToTeamGame (var : Variant) (p : ListHalt.Program (Option Sym2)) (q₀ : ℕ)
    (tape : List (Option Sym2)) : (listToTeamGame var (p, q₀, tape)).1.Total :=
  total_codeGame start_mem_allPos (succsP_closed var p q₀ tape)
    fun x _ a₀ _ a₁ _ => by rw [succsP_eq]; exact succs_ne_nil _ _ _ _ x a₀ a₁

/-- `listToTeamGame .reach` witnesses the reduction from halting of list machines to team
reachability games. -/
theorem listHalt_reducesto_teamReach_spec :
    ListHalt.DecisionProblem none ⪯_s[listToTeamGame .reach] DecisionProblem := by
  rintro ⟨p, q₀, tape⟩
  rw [ListHalt.decisionProblem_mk, ListHalt.HaltsOn,
    ← winReachIn_iff_halts (k₀ := ListHalt.start none q₀ tape) mem_enumAll (actIn_act p q₀)
      (ListHalt.mem_states_start p q₀),
    ← Prod.mk.eta (p := listToTeamGame .reach (p, q₀, tape)), decisionProblem_mk,
    and_iff_right (total_listToTeamGame .reach p q₀ tape)]
  simp only [listToTeamGame]
  rw [teamWinsReach_codeGame_iff posCode_injective moveCode_injective
    start_mem_allPos (succsP_closed .reach p q₀ tape)
    (by simp [allMoves]; rfl)]
  simp only [succsP_eq, initRow_eq, goalOf, List.mem_singleton]
  rfl

/-- `listToTeamGame .safety` witnesses the reduction from halting of list machines to the
complement of team safety games. -/
theorem listHalt_reducesto_not_teamSafety_spec :
    ListHalt.DecisionProblem none ⪯_s[listToTeamGame .safety]
      Synthetic.Definitions.Complement DecisionProblemSafety := by
  rintro ⟨p, q₀, tape⟩
  rw [ListHalt.decisionProblem_mk, ListHalt.HaltsOn, ← not_iff_not,
    ← winSafetyIn_iff_not_halts (k₀ := ListHalt.start none q₀ tape) mem_enumAll (actIn_act p q₀)
      (ListHalt.mem_states_start p q₀), Synthetic.Definitions.Complement, not_not,
    ← Prod.mk.eta (p := listToTeamGame .safety (p, q₀, tape)), decisionProblemSafety_mk,
    and_iff_right (total_listToTeamGame .safety p q₀ tape)]
  simp only [listToTeamGame]
  rw [teamWinsSafety_codeGame_iff posCode_injective moveCode_injective
    start_mem_allPos (succsP_closed .safety p q₀ tape)
    (by simp [allMoves]; rfl)]
  simp only [succsP_eq, initRow_eq, goalOf, List.mem_cons, List.not_mem_nil, or_false, not_or]
  rfl

/-! ### Primitive recursion -/

/-- `posCode` is primitive recursive. -/
@[fun_prop] theorem posCode_prim : Primrec posCode := Primrec.encode

/-- `moveCode` is primitive recursive. -/
@[fun_prop] theorem moveCode_prim : Primrec moveCode := Primrec.encode

/-- `goalOf` is primitive recursive. -/
@[fun_prop] theorem goalOf_prim : Primrec (@goalOf ℕ (Option Sym2)) := by primrec_rec

derive_primrec initRow

/-- **The reduction is primitive recursive.** -/
@[fun_prop] theorem listToTeamGame_prim :
    Primrec fun x : Variant × ListHalt.Program (Option Sym2) × ℕ × List (Option Sym2) =>
      listToTeamGame x.1 x.2 := by
  unfold listToTeamGame codeGame
  fun_prop

end DiagonaLean.TeamGame.Reduction

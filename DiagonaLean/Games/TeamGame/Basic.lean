/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! # Team games with imperfect information

Two players form a team against Nature on a finite game graph (`Game`), with positions `V`, actions
`A` and observations `O`. In each round both players choose an action from a finite list at the same
time, without seeing each other's actions, and Nature picks any successor of the current position
along an edge labelled with the pair of actions (`Edge`). Player `i` sees only its observation of
each position (`Observation`), so a strategy of a player maps the observations it has seen to an
action (`Strategy`). A play is an infinite sequence of positions from the initial one that follows
the edges chosen by the strategies (`Game.IsPlay`). In the reachability problem the team must make
every play visit a target position (`Game.TeamWinsReach`, `DecisionProblem`); in the safety problem
it must make every play avoid the bad positions (`Game.TeamWinsSafety`, `DecisionProblemSafety`).
Strategies must choose listed actions (`Game.Legal`). A position with no listed observation is
observed as `default`.

An instance of either problem is a total game (`Game.Total`): at every position of the game, every
pair of listed actions labels an edge, as in the games of Peterson and Reif. So every pair of legal
strategies has plays, and every finite play continues; the team cannot win by steering into a
position where the chosen actions have no edge. Totality is a conjunct of the problem rather than a
subtype of games, so the instances stay the games, which are `Primcodable` when `V`, `A` and `O`
are, and a game that is not total is a negative instance.

To audit the definitions, read `Game`, `Game.Total`, `Game.IsPlay`, `Game.Legal`,
`decisionProblem_iff` and `decisionProblemSafety_iff`.

## Main definitions

* `Edge`, `Observation`, `Game`, `Game.Total`: games and total games.
* `Strategy`, `Play`, `Game.IsPlay`, `Game.Legal`: strategies and plays.
* `Game.TeamWinsReach`, `Game.TeamWinsSafety`: the two winning conditions.
* `DecisionProblem`, `DecisionProblemSafety`: the problems on total games.

## References

* [G. L. Peterson, J. H. Reif, *Multiple-person alternation*][PetersonReif1979]
* [A. Pnueli, R. Rosner, *Distributed reactive systems are hard to synthesize*][PnueliRosner1990]
-/

namespace DiagonaLean.Games.TeamGame

/-! ### Games -/

/-- An edge from `src` to `dst`, which Nature may take when player 0 plays `act₀` and player 1
plays `act₁`. -/
structure Edge (V A : Type) where
  /-- The position left. -/
  src : V
  /-- The action of player 0. -/
  act₀ : A
  /-- The action of player 1. -/
  act₁ : A
  /-- The position entered. -/
  dst : V

/-- The observations of the two players at a position. -/
structure Observation (V O : Type) where
  /-- The position. -/
  pos : V
  /-- What player 0 sees there. -/
  obs₀ : O
  /-- What player 1 sees there. -/
  obs₁ : O

/-- A team game with positions `V`, actions `A` and observations `O`, given by finite lists. -/
structure Game (V A O : Type) where
  /-- The initial position. -/
  init : V
  /-- The actions of the players. -/
  acts : List A
  /-- The edges, labelled by the actions of the two players. -/
  edges : List (Edge V A)
  /-- The observations of the two players at each position. -/
  obs : List (Observation V O)
  /-- The target positions (for reachability) or the bad ones (for safety). -/
  goal : List V

/-! ### Strategies and plays -/

/-- A strategy of a player: an action after the observations it has seen, oldest first. -/
abbrev Strategy (O A : Type) := List O → A

/-- A play: the positions visited, forever. -/
abbrev Play (V : Type) := ℕ → V

variable {V A O : Type}

/-- The observations by `o` of the first `k + 1` positions of the play `f`. -/
def observations (o : V → O) (f : Play V) (k : ℕ) : List O :=
  (List.range (k + 1)).map fun j => o (f j)

namespace Game

variable (G : Game V A O)

/-- The positions of `G`: the initial one and the ends of its edges. -/
def IsPosition (v : V) : Prop := v = G.init ∨ ∃ e ∈ G.edges, v = e.src ∨ v = e.dst

/-- `G` is total: at every position, every pair of listed actions labels an edge. -/
def Total : Prop :=
  ∀ v, G.IsPosition v → ∀ a₀ ∈ G.acts, ∀ a₁ ∈ G.acts,
    ∃ e ∈ G.edges, e.src = v ∧ e.act₀ = a₀ ∧ e.act₁ = a₁

/-- The strategies `σ₀` and `σ₁` choose actions of `G`. -/
def Legal (σ₀ σ₁ : Strategy O A) : Prop := ∀ h, σ₀ h ∈ G.acts ∧ σ₁ h ∈ G.acts

variable [DecidableEq V] [Inhabited O]

/-- The observation of player 0 at `v`: the first listed one, or `default` if none is listed. -/
def observe₀ (v : V) : O := ((G.obs.find? (·.pos = v)).map (·.obs₀)).getD default

/-- The observation of player 1 at `v`: the first listed one, or `default` if none is listed. -/
def observe₁ (v : V) : O := ((G.obs.find? (·.pos = v)).map (·.obs₁)).getD default

/-- `f` is a play of `G` in which player 0 follows `σ₀` and player 1 follows `σ₁`: it starts at the
initial position, and each step follows an edge labelled by the actions the strategies choose from
the observations so far. -/
def IsPlay (σ₀ σ₁ : Strategy O A) (f : Play V) : Prop :=
  f 0 = G.init ∧ ∀ k,
    ⟨f k, σ₀ (observations G.observe₀ f k), σ₁ (observations G.observe₁ f k), f (k + 1)⟩
      ∈ G.edges

/-- **The team wins the reachability game** `G`: it has legal strategies that make every play visit
a goal position. -/
def TeamWinsReach : Prop :=
  ∃ σ₀ σ₁ : Strategy O A, G.Legal σ₀ σ₁ ∧ ∀ f, G.IsPlay σ₀ σ₁ f → ∃ k, f k ∈ G.goal

/-- **The team wins the safety game** `G`: it has legal strategies that make every play avoid the
goal positions, which are the bad ones. -/
def TeamWinsSafety : Prop :=
  ∃ σ₀ σ₁ : Strategy O A, G.Legal σ₀ σ₁ ∧ ∀ f, G.IsPlay σ₀ σ₁ f → ∀ k, f k ∉ G.goal

end Game

/-! ### The problems -/

variable [DecidableEq V] [Inhabited O]

/-- **Team reachability games**: `G` is total and the team wins the reachability game. -/
def DecisionProblem (G : Game V A O) : Prop := G.Total ∧ G.TeamWinsReach

/-- **Team safety games**: `G` is total and the team wins the safety game. -/
def DecisionProblemSafety (G : Game V A O) : Prop := G.Total ∧ G.TeamWinsSafety

/-- The reachability problem, unfolded. -/
theorem decisionProblem_iff (G : Game V A O) : DecisionProblem G ↔ G.Total ∧ G.TeamWinsReach :=
  Iff.rfl

/-- The safety problem, unfolded. -/
theorem decisionProblemSafety_iff (G : Game V A O) :
    DecisionProblemSafety G ↔ G.Total ∧ G.TeamWinsSafety := Iff.rfl

end DiagonaLean.Games.TeamGame

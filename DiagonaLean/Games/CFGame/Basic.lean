/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Computability.RegularExpressions
public import DiagonaLean.Foundations.Rewriting.SRS

@[expose] public section

/-! # Active context-free games

A context-free game over `α` is a finite list of rules `a → b :: x` (`Rules`), whose right sides are
non-empty, and a regular target language, given by a regular expression (`Game`). A letter is a
non-terminal if it is the left side of a rule. Two players, Juliet and Romeo, play on a word. In
each round Juliet picks a letter of the word, and Romeo replaces it by the right side of a rule for
it (`Round`). Juliet wins if after some round the word is in the target; if she picks a letter with
no rule, no further round is made, and she has lost unless she had already won.

Juliet picks a letter by naming the prefix of the word before it, which determines its position.
Her strategy sees the words so far (`Strategy`). A *play* of her strategy is an infinite sequence
of words that makes a round as long as one is possible (`Play`); after Juliet picks a letter with
no rule the later words are arbitrary, and are not counted. She wins from `w` if she has a strategy
every play of which reaches the target by rounds (`Wins`). The problem asks, for a game and a word
given together, whether Juliet wins from the word (`DecisionProblem`). She must move at least once:
the word itself does not count, even when it is in the target. Renaming letters injectively does not
change the winner (`wins_map_iff`, `Attractor.lean`).

To audit the definition, read `Round`, `Play`, `Wins`, `wins_def` and `decisionProblem_mk`.

## Main definitions

* `Rules`, `Game`, `History`, `Strategy`: games and Juliet's strategies.
* `Round`, `Play`, `Wins G w`: one round, the plays of a strategy, and the words from which Juliet
  wins.
* `DecisionProblem`: the problem on an instance `(G, w)`.

## References

* [A. Muscholl, T. Schwentick, L. Segoufin,
  *Active Context-Free Games*][MuschollSchwentickSegoufin2006], Section 2
-/

namespace DiagonaLean.Games.CFGame

open DiagonaLean.Foundations.Rewriting (Word)

variable {α : Type}

/-! ### Objects -/

/-- The rules of a game: a triple `(a, b, x)` is the rule `a → b :: x`, so a right side is never
empty. -/
abbrev Rules (α : Type) := List (α × α × List α)

/-- A context-free game: its rules and a regular expression for its target language. -/
@[ext]
structure Game (α : Type) where
  /-- The rewriting rules. -/
  rules : Rules α
  /-- A regular expression for the target language. -/
  target : RegularExpression α

/-- `a` is a non-terminal of the rules `R`: some rule of `R` has left side `a`. -/
def IsNonterminal (R : Rules α) (a : α) : Prop := ∃ r ∈ R, r.1 = a

/-- The words seen so far in a play, oldest first. -/
abbrev History (α : Type) := List (Word α)

/-- A strategy of Juliet: after a history, the prefix of the current word before the letter she
picks. -/
abbrev Strategy (α : Type) := History α → Word α

/-! ### Rounds and plays -/

/-- Juliet picks the letter of `w` that follows the prefix `u`; Romeo applies a rule to it, which
gives `w'`. -/
def Round (R : Rules α) (w u w' : Word α) : Prop :=
  ∃ a b x v, w = u ++ a :: v ∧ (a, b, x) ∈ R ∧ w' = u ++ (b :: x) ++ v

/-- Juliet's choice in round `n` of the words `W`: her strategy sees the words so far. -/
def choice (σ : Strategy α) (W : ℕ → Word α) (n : ℕ) : Word α := σ ((List.range (n + 1)).map W)

/-- `W` is a play from `w` in which Juliet follows `σ`: while a round is possible, one is made.
Which one is Romeo's choice. -/
def Play (R : Rules α) (σ : Strategy α) (w : Word α) (W : ℕ → Word α) : Prop :=
  W 0 = w ∧ ∀ n, (∃ w', Round R (W n) (choice σ W n) w') →
    Round R (W n) (choice σ W n) (W (n + 1))

/-! ### The problem, curried -/

/-- **Juliet wins the game `G` from the word `w`**: she has a strategy such that, however Romeo
plays, after some round the word is in the target. -/
def Wins (G : Game α) (w : Word α) : Prop :=
  ∃ σ : Strategy α, ∀ W, Play G.rules σ w W → ∃ n, 0 < n ∧
    (∀ k < n, Round G.rules (W k) (choice σ W k) (W (k + 1))) ∧ W n ∈ G.target.matches'

/-- The curried problem, unfolded. -/
theorem wins_def (G : Game α) (w : Word α) :
    Wins G w ↔ ∃ σ : Strategy α, ∀ W, Play G.rules σ w W → ∃ n, 0 < n ∧
      (∀ k < n, Round G.rules (W k) (choice σ W k) (W (k + 1))) ∧ W n ∈ G.target.matches' := Iff.rfl

/-! ### The problem on instances, for the reductions and the computability statements -/

/-- **Active context-free games on an instance `(G, w)`**: `Wins G w`. Read it curried,
`decisionProblem_mk`. -/
def DecisionProblem : Game α × Word α → Prop
  | (G, w) => Wins G w

/-- The problem on an instance `(G, w)` is the curried problem. -/
@[simp] theorem decisionProblem_mk (G : Game α) (w : List α) :
    DecisionProblem (G, w) ↔ Wins G w := Iff.rfl

/-! ### Renaming letters -/

section Map

variable {β : Type}

/-- The game with its letters renamed by `f`. -/
def Game.map (f : α → β) (G : Game α) : Game β :=
  ⟨G.rules.map fun r => (f r.1, f r.2.1, r.2.2.map f), G.target.map f⟩

end Map

end DiagonaLean.Games.CFGame

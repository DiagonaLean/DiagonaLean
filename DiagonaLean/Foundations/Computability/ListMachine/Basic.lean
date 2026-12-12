/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Logic.Relation

@[expose] public section

/-! # List machines: definitions

A list machine has a finite set of states `Q`, tape symbols `Γ` with a blank, and a transition
function `δ : Q → Γ → Act Q Γ`. A configuration is a state, the cells left of the head (nearest
first), the head cell, and the cells right of the head (nearest first) (`Cfg`). One step is written
`k ⭢[δ, bl] k'` (`next`, `Step`). The machine halts from `k` if it reaches a configuration whose
transition is `halt` (`Halts`); a machine that moves left at the left end is stuck without halting
(`not_halts_of_left_end`).

## Main definitions

* `Act`, `Cfg`, `next`, `Step`, `Halts`.
-/

namespace DiagonaLean.Foundations.Computability.ListMachine

variable {Q Γ : Type}

/-- The outcome of a transition of a list machine: halt, or write a symbol, enter a state and stay,
move right or move left. -/
inductive Act (Q Γ : Type) where
  /-- The machine halts. -/
  | halt
  /-- Write `b`, enter `q`, and stay. -/
  | stay (q : Q) (b : Γ)
  /-- Write `b`, enter `q`, and move right. -/
  | right (q : Q) (b : Γ)
  /-- Write `b`, enter `q`, and move left. -/
  | left (q : Q) (b : Γ)

/-- A configuration of a list machine: the state, the cells left of the head (nearest first), the
head cell, and the cells right of the head (nearest first). -/
structure Cfg (Q Γ : Type) where
  /-- The state. -/
  state : Q
  /-- The cells left of the head, nearest first. -/
  left : List Γ
  /-- The cell under the head. -/
  head : Γ
  /-- The cells right of the head, nearest first. -/
  right : List Γ

/-- The next configuration, or `none` when the machine halts or moves left at the left end. -/
def next (δ : Q → Γ → Act Q Γ) (bl : Γ) (k : Cfg Q Γ) : Option (Cfg Q Γ) :=
  match δ k.state k.head with
  | .halt => none
  | .stay q b => some ⟨q, k.left, b, k.right⟩
  | .right q b => some ⟨q, b :: k.left, k.right.headD bl, k.right.tail⟩
  | .left q b =>
    match k.left with
    | [] => none
    | d :: l => some ⟨q, l, d, b :: k.right⟩

/-- One step of the machine. -/
def Step (δ : Q → Γ → Act Q Γ) (bl : Γ) (k k' : Cfg Q Γ) : Prop := next δ bl k = some k'

@[inherit_doc] scoped notation:50 k:51 " ⭢[" δ ", " bl "] " k':51 => Step δ bl k k'

@[inherit_doc Step] scoped notation:50 k:51 " ↠[" δ ", " bl "] " k':51 =>
  Relation.ReflTransGen (Step δ bl) k k'

/-- The machine halts from `k`: it reaches a configuration whose transition is `halt`. -/
def Halts (δ : Q → Γ → Act Q Γ) (bl : Γ) (k : Cfg Q Γ) : Prop :=
  ∃ k', k ↠[δ, bl] k' ∧ δ k'.state k'.head = .halt

/-- **A machine that moves left at the left end is stuck there, which is not halting**: halting is
reaching a `halt` transition. -/
theorem not_halts_of_left_end {δ : Q → Γ → Act Q Γ} {bl : Γ} {k : Cfg Q Γ} {q : Q} {b : Γ}
    (hδ : δ k.state k.head = .left q b) (hl : k.left = []) : ¬ Halts δ bl k := by
  rintro ⟨k', h, hk'⟩
  have hn : next δ bl k = none := by simp [next, hδ, hl]
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨k₁, h₁, -⟩
  · simp [hδ] at hk'
  · simp [Step, hn] at h₁

end DiagonaLean.Foundations.Computability.ListMachine

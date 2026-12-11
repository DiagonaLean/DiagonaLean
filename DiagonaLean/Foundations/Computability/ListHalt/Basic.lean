/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.List.Basic
public import DiagonaLean.Foundations.Computability.ListMachine.Basic

@[expose] public section

/-! # Halting of list machines given by a table: definitions

A program of a list machine on numeric states is a finite list of rules (`Program`). A state and a
symbol with no rule halt (`act`). The problem asks whether the machine of a program halts from a
start state on a tape, with the head on its first cell and nothing left of it:
`HaltsOn bl p q tape`, curried, and `DecisionProblem bl` on instances.

## Main definitions

* `Move`, `Command`, `Rule`, `Program`, `act`, `start`: programs and their machines.
* `HaltsOn`, `DecisionProblem`: the problem.
-/

namespace DiagonaLean.Foundations.Computability.ListHalt

open DiagonaLean.Foundations.Computability.ListMachine

/-- The movement of the head in a rule. -/
inductive Move where
  /-- The head stays. -/
  | stay
  /-- The head moves left. -/
  | left
  /-- The head moves right. -/
  | right
  deriving DecidableEq

variable {Γ : Type}

/-- What a rule tells the machine to do: move the head by `move`, enter the state `next` and write
`write`. -/
structure Command (Γ : Type) where
  /-- The movement of the head. -/
  move : Move
  /-- The state entered. -/
  next : ℕ
  /-- The symbol written. -/
  write : Γ
  deriving DecidableEq

/-- A rule: in state `state` on the symbol `read`, obey `command`. -/
structure Rule (Γ : Type) where
  /-- The state in which the rule applies. -/
  state : ℕ
  /-- The symbol on which the rule applies. -/
  read : Γ
  /-- What the machine does. -/
  command : Command Γ
  deriving DecidableEq

/-- A program of a list machine on numeric states is a list of rules. -/
abbrev Program (Γ : Type) := List (Rule Γ)

/-- `toAct r` is the transition of the command `r`. -/
def toAct (r : Command Γ) : Act ℕ Γ :=
  if r.move = .stay then .stay r.next r.write
  else if r.move = .right then .right r.next r.write
  else .left r.next r.write

variable [DecidableEq Γ]

/-- `rule? p q c` is the command of the first rule of `p` for the state `q` and the symbol `c`. -/
def rule? (p : Program Γ) (q : ℕ) (c : Γ) : Option (Command Γ) :=
  (p.find? fun r => decide (r.state = q ∧ r.read = c)).map Rule.command

/-- `act p` is the transition function of the program `p`: a state and a symbol with no rule
halt. -/
def act (p : Program Γ) (q : ℕ) (c : Γ) : Act ℕ Γ := ((rule? p q c).map toAct).getD .halt

/-- `start bl q tape` is the configuration in state `q` with the head on the first cell of `tape`
and nothing left of it. The head cell of the empty tape is the blank. -/
def start (bl : Γ) (q : ℕ) (tape : List Γ) : Cfg ℕ Γ := ⟨q, [], tape.headD bl, tape.tail⟩

/-- **Does the machine of the program `p` halt from the state `q` on `tape`?** -/
def HaltsOn (bl : Γ) (p : Program Γ) (q : ℕ) (tape : List Γ) : Prop :=
  Halts (act p) bl (start bl q tape)

/-- **Halting of list machines given by a table**, on an instance `(p, q, tape)`:
`HaltsOn bl p q tape`. -/
def DecisionProblem (bl : Γ) : Program Γ × ℕ × List Γ → Prop
  | (p, q, tape) => HaltsOn bl p q tape

/-- The problem on an instance `(p, q, tape)` is the curried problem. -/
@[simp] theorem decisionProblem_mk (bl : Γ) (p : Program Γ) (q : ℕ) (tape : List Γ) :
    DecisionProblem bl (p, q, tape) ↔ HaltsOn bl p q tape := Iff.rfl

end DiagonaLean.Foundations.Computability.ListHalt

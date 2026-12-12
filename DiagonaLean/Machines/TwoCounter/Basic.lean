/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH, Claude Sonnet
-/
module

public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-! # Halting of two-counter machines

A two-counter machine is a list of instructions (`Machine`) on two counters with values in `ℕ`
(`Counter`, `Instruction`).
The addresses of the list are the states of the machine. The instruction `inc c n` increments
counter `c` and goes to address `n`. The instruction `dec c n z` goes to `z` when counter `c` is
zero, and otherwise decrements it and goes to `n`. A configuration is an address and the two
counter values (`Config`), and `step` executes the instruction at the address; one step is written
`s ⭢[p] t`, and any number of steps `s ↠[p] t`. An address outside the program has no instruction,
and the machine has halted there (`Halted`, `halted_iff`). The empty program halts at once
(`decisionProblem_nil`).

The machine `p` halts from a configuration `s` when it reaches a halted one (`HaltsFrom p s`).
The problem (`DecisionProblem`) asks whether a machine halts from address 0 with both counters
zero.

These are the deterministic two-counter Minsky machines of Niskanen, Potapov and Reichert, with
the addresses as states and address 0 as the initial state. Their machines have one sink state;
here every address outside the program is a sink.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967], Section 14.1
* [R. Niskanen, I. Potapov, J. Reichert, *On decidability and complexity of low-dimensional
  robot games*][NiskanenPotapovReichert2020], Section 2
-/

namespace DiagonaLean.Machines.TwoCounter

/-! ### Machines -/

/-- The two counters. -/
abbrev Counter := Fin 2

/-- An instruction of a two-counter machine names the addresses of its successors. -/
inductive Instruction where
  /-- `inc c n` increments counter `c` and goes to address `n`. -/
  | inc (counter : Counter) (next : ℕ)
  /-- `dec c n z` goes to address `z` when counter `c` is zero, and otherwise decrements it
  and goes to `n`. -/
  | dec (counter : Counter) (next : ℕ) (ifZero : ℕ)
  deriving DecidableEq

/-- A two-counter machine: its instructions, at the addresses `0`, `1`, …. -/
abbrev Machine := List Instruction

/-- A configuration: the address of the current instruction and the values of the counters. -/
structure Config where
  /-- The address of the current instruction. -/
  address : ℕ
  /-- The value of each counter. -/
  counters : Counter → ℕ
  deriving DecidableEq

instance : Inhabited Config := ⟨⟨0, ![0, 0]⟩⟩

/-- The initial configuration: address `0` with both counters zero. -/
abbrev Config.initial : Config := ⟨0, ![0, 0]⟩

/-! ### Steps -/

/-- The configuration after the instruction is executed in `s`. -/
def execute (s : Config) : Instruction → Config
  | .inc c next => ⟨next, Function.update s.counters c (s.counters c + 1)⟩
  | .dec c next ifZero =>
    if s.counters c = 0 then ⟨ifZero, s.counters⟩
    else ⟨next, Function.update s.counters c (s.counters c - 1)⟩

/-- The configuration after one step of `p` from `s`: the instruction at the address of `s` is
executed. There is no step when the address is outside the program. -/
def step (p : Machine) (s : Config) : Option Config := p[s.address]?.map (execute s)

/-- One step of the machine `p`. -/
def Step (p : Machine) (s t : Config) : Prop := step p s = some t

@[inherit_doc] scoped notation:50 s:51 " ⭢[" p "] " t:51 => Step p s t

@[inherit_doc Step] scoped notation:50 s:51 " ↠[" p "] " t:51 => Relation.ReflTransGen (Step p) s t

/-- The machine `p` has halted in `s`: it has no step from `s`. -/
def Halted (p : Machine) (s : Config) : Prop := step p s = none

/-! ### The problem -/

/-- The machine `p` halts from the configuration `s`: it reaches a halted configuration. -/
def HaltsFrom (p : Machine) (s : Config) : Prop := ∃ t, s ↠[p] t ∧ Halted p t

/-- **The decision problem**: does the two-counter machine `p` halt from address `0` with both
counters zero? -/
def DecisionProblem (p : Machine) : Prop := HaltsFrom p .initial

/-! ### Basic facts -/

/-- The machine has halted iff the address is outside the program. -/
theorem halted_iff (p : Machine) (s : Config) : Halted p s ↔ p.length ≤ s.address := by
  simp [Halted, step]

/-- There is no step from `s` iff its address is outside the program. -/
theorem step_eq_none_iff (p : Machine) (s : Config) : step p s = none ↔ p.length ≤ s.address :=
  halted_iff p s

/-- The empty program halts at once. -/
theorem decisionProblem_nil : DecisionProblem [] := ⟨_, .refl, rfl⟩

/-- The machine halts from `s` iff the evaluation of `step p` from `s` is defined. -/
theorem haltsFrom_iff_dom (p : Machine) (s : Config) :
    HaltsFrom p s ↔ (StateTransition.eval (step p) s).Dom := by
  rw [Part.dom_iff_mem]
  simp only [HaltsFrom, StateTransition.mem_eval]
  rfl

end DiagonaLean.Machines.TwoCounter

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/

import DiagonaLean

/-! # Tests of `derive_primrec_all`

Run by `lake test`. The command derives the instances and states and proves the lemma. -/

open DiagonaLean.Foundations.Computability

namespace AllTest
inductive Reg where | a | b deriving DecidableEq
abbrev Addr := ℕ
inductive Cmd where
  | push (n : ℕ) | add | jmp (r : Reg) (t : Addr) | name (s : String)
structure Machine where
  code : List Cmd
  pc : Addr
  stack : List ℕ
  trace : Option (List Reg)
structure Config extends Machine where
  steps : ℕ
def get (m : Machine) : Option Cmd := m.code[m.pc]?
def exec (m : Machine) : Cmd → Machine
  | .push n => { m with pc := m.pc + 1, stack := n :: m.stack }
  | .add => match m.stack with
    | x :: y :: s => { m with pc := m.pc + 1, stack := (x + y) :: s }
    | _ => m
  | .jmp .a t => { m with pc := t }
  | .jmp .b t => if m.stack.head? = some 0 then { m with pc := t } else { m with pc := m.pc + 1 }
  | .name s => { m with stack := s.length :: m.stack }
def step (c : Config) : Config := match get c.toMachine with
  | none => c
  | some i => { toMachine := exec c.toMachine i, steps := c.steps + 1 }
def run : ℕ → Config → Config | 0, c => c | n + 1, c => run n (step c)
derive_primrec_all run
example : Primrec fun x : ℕ × Config => run x.1 x.2 := run_prim
-- polymorphic, with a type parameter and a nested type
inductive Rose (α : Type) where | node (x : α) (cs : List (Rose α))
structure Zip (α : Type) where
  focus : Rose α
  up : List (α × List (Rose α))
def Rose.labels {α : Type} : Rose α → List α → List α
  | .node x cs, acc => x :: (cs.flatMap fun c => c.labels acc)
def Zip.word {α : Type} (z : Zip α) : List α := z.focus.labels [] ++ z.up.map Prod.fst
derive_primrec_all Zip.word
example {α : Type} [Primcodable α] : Primrec fun z : Zip α => z.word := Zip.word_prim
-- a type with a function as a field is not data: no instance is derived, and the statement fails
structure Bad where
  f : ℕ → ℕ
def useBad (b : Bad) : ℕ := b.f 0
/-- error: failed to synthesize instance of type class
  Primcodable Bad -/
#guard_msgs (substring := true) in
derive_primrec_all useBad
end AllTest

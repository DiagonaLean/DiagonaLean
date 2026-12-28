/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean
public import DiagonaLean.Foundations.Computability.PrimrecAuto

@[expose] public section

/-! # `primrec_auto`: primitive recursion with no lemmas stated first

`primrec_auto` proves `Primrec f`, `Primrec₂ f` and `Computable f` from the definitions that `f` is
built from. `fun_prop` and `primrec_rec` (see `Automation.lean`) need a `@[fun_prop]` lemma for each
helper of `f`; `primrec_auto` finds the helpers and proves their lemmas itself. Run this file with

    lake env lean examples/PrimrecAuto.lean

Sections 1 to 5 are functions it proves in one call. Section 6 shows what it does when it cannot
finish, and section 7 what it cannot do. Section 8 uses it in a reduction.
-/

open DiagonaLean DiagonaLean.Machines DiagonaLean.Foundations.Computability

namespace PrimrecAutoExamples

/-! ## 1. Helpers -/

/-- A helper. It has no `@[fun_prop]` lemma, here or below. -/
def sq (n : ℕ) : ℕ := n * n + 3

/-- A helper that calls a helper, under a `map`. -/
def sumSq (l : List ℕ) : ℕ := (l.map sq).sum

/-- The function we care about. -/
def score (p : ℕ × List ℕ) : ℕ := sumSq p.2 + sq p.1

-- `fun_prop` stops at the first helper without a lemma; `primrec_auto` goes through it.
example : True := by
  fail_if_success (have : Primrec score := by unfold score; fun_prop)
  trivial
example : Primrec score := by primrec_auto
example : Computable score := by primrec_auto

/-! ## 2. Pattern matching -/

/-- A `match` on two arguments, with overlapping patterns. -/
def both : Option ℕ → Option ℕ → ℕ
  | some a, some b => sq a + b
  | none, some b => b
  | _, _ => 7
example : Primrec₂ both := by primrec_auto

/-- A `match` under a binder, which also uses the outer variable `k`. -/
def fill (l : List (Option ℕ)) (k : ℕ) : List ℕ :=
  l.map fun o => match o with
    | some a => sq a + k
    | none => k
example : Primrec₂ fill := by primrec_auto

/-! ## 3. Recursion -/

/-- Structural recursion whose other argument changes. -/
def addAll : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, k => (sq x + k) :: addAll xs (k + x)
example : Primrec₂ addAll := by primrec_auto

/-- Well-founded recursion. The measure is read off `termination_by`. -/
def merge : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by l r => l.length + r.length
example : Primrec₂ merge := by primrec_auto

/-- Euclid's algorithm. -/
def euclid (a b : ℕ) : ℕ := if b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
example : Primrec₂ euclid := by primrec_auto

/-- A recursive call inside the argument of another. -/
def nest : List ℕ → ℕ → ℕ
  | [], k => k + 1
  | _ :: xs, k => nest xs (nest xs k)
example : Primrec₂ nest := by primrec_auto

mutual
/-- Mutual recursion: is `n` even? -/
def isEven : ℕ → Bool
  | 0 => true
  | n + 1 => isOdd n
/-- Is `n` odd? -/
def isOdd : ℕ → Bool
  | 0 => false
  | n + 1 => isEven n
end
example : Primrec isEven := by primrec_auto

/-! ## 4. Your own types

A type needs `derive_primcodable`, which gives its encoding and its recursion principle. -/

/-- Binary trees with labelled leaves. -/
inductive Tree where
  /-- A leaf with the label `n`. -/
  | leaf (n : ℕ)
  /-- A node with two subtrees. -/
  | node (l r : Tree)
derive_primcodable Tree

/-- The sum of the labels, each increased by its depth: the accumulator changes on the way down. -/
def Tree.depthSum : Tree → ℕ → ℕ
  | .leaf n, d => sq n + d
  | .node l r, d => l.depthSum (d + 1) + r.depthSum (d + 1)
example : Primrec₂ Tree.depthSum := by primrec_auto

/-- Trees with a list of children. -/
inductive Rose where
  /-- A node with a label and its children. -/
  | node (n : ℕ) (cs : List Rose)
derive_primcodable Rose

/-- The recursive call is mapped over the children. -/
def Rose.total : Rose → ℕ
  | .node n cs => sq n + (cs.map fun c => c.total).sum
example : Primrec Rose.total := by primrec_auto

/-! ## 5. Function arguments, loops, and lookups with a proof -/

/-- A function argument, which may depend on the input at the call. -/
def twice (f : ℕ → ℕ) (n : ℕ) : ℕ := f (f n)
example : Primrec fun p : ℕ × ℕ => twice (fun x => sq x + p.1) p.2 := by primrec_auto

/-- A `for` loop. -/
def loopSum (l : List ℕ) : ℕ := Id.run do
  let mut s := 0
  for x in l do
    s := s + sq x
  return s
example : Primrec loopSum := by primrec_auto

/-- The bound `h` is used by the lookup `l[i]`. -/
def lookup (l : List ℕ) (i : ℕ) : ℕ := if h : i < l.length then sq l[i] else 0
example : Primrec₂ lookup := by primrec_auto

/-! ## 6. When it cannot finish: the goals left

`primrec_auto` leaves what it cannot prove as goals, as small as it can, each once however often it
is used. -/

/-- A recursion that decreases only lexicographically. The tactic looks for a measure in `ℕ`, and
finds none here. -/
def lex : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, 0 => lex a 5
  | a + 1, b + 1 => lex (a + 1) b + 1
termination_by a b => (a, b)

/-- A closed form, for the goal below. -/
theorem lex_eq (a b : ℕ) : lex a b = 5 * a + b := by
  induction a, b using lex.induct <;> simp_all [lex] <;> omega

/-- A function that uses `lex` twice, among helpers that are fine. -/
def useLex (p : ℕ × List ℕ) : List ℕ := (p.2.map fun x => lex p.1 (sq x) + lex x 2) ++ [sq p.1]
example : Primrec useLex := by
  primrec_auto
  -- one goal is left, about `lex` alone: `useLex`, `sq` and the `map` are done
  guard_target =ₛ Primrec fun p : ℕ × ℕ => lex p.1 p.2
  simp only [lex_eq]
  fun_prop

/-! ## 7. What it cannot do

If it makes no progress, so that the goal left would be the goal itself, it fails with the reason.
Call it on a goal it left to see why it stopped there. -/

example : True := by
  fail_if_success (have : Primrec₂ lex := by primrec_auto)
  trivial

/-- Ackermann's function is computable but not primitive recursive, so no tactic can succeed. -/
def ack : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
example : True := by
  fail_if_success (have : Primrec₂ ack := by primrec_auto)
  trivial

/-! ## 8. In a reduction

The computability of a link is one lemma. Stating it with `@[fun_prop]` lets the reduction tactic
find it, and saves proving it again: `primrec_auto` adds no declarations, so each call proves the
helpers afresh. -/

/-- A type of programs for two-counter machines. -/
inductive Prog where
  /-- The empty program. -/
  | nil
  /-- An instruction, then the rest. -/
  | cons (i : TwoCounter.Instruction) (q : Prog)
derive_primcodable Prog

/-- The machine that a program denotes. -/
def Prog.toMachine : Prog → TwoCounter.Machine
  | .nil => []
  | .cons i q => i :: q.toMachine

/-- Does the program halt? -/
def Prog.Halts (q : Prog) : Prop := TwoCounter.DecisionProblem q.toMachine

/-- The link: a machine as a program. -/
def ofMachine : TwoCounter.Machine → Prog
  | [] => .nil
  | i :: p => .cons i (ofMachine p)

@[fun_prop] theorem ofMachine_primrec : Primrec ofMachine := by primrec_auto

theorem toMachine_ofMachine (p : TwoCounter.Machine) : (ofMachine p).toMachine = p := by
  induction p <;> simp_all [ofMachine, Prog.toMachine]

theorem twoCounter_reducesto_halts_spec : TwoCounter.DecisionProblem ⪯_s[ofMachine] Prog.Halts :=
  fun p => by simp [Prog.Halts, toMachine_ofMachine]

theorem halts_undecidable : ¬ ComputablePred Prog.Halts := by
  hard_reduce_from TwoCounter.haltHard with ofMachine using twoCounter_reducesto_halts_spec

end PrimrecAutoExamples

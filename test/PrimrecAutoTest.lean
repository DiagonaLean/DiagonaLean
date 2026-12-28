/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/

import DiagonaLean

/-! # Tests of `primrec_auto`: helpers, matches and recursion

Run by `lake test`. `primrec_auto` proves these goals in one call. -/

open DiagonaLean.Foundations.Computability

namespace AutoTest
def sq (n : ℕ) : ℕ := n * n + 3
def sumSq (l : List ℕ) : ℕ := (l.map sq).foldr (· + ·) 0
def link (p : ℕ × List ℕ) : ℕ := sumSq p.2 + sq p.1
example : Primrec link := by primrec_auto
example : Computable link := by primrec_auto

-- recursion, on the first argument, calling a helper
def addAll : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, k => (sq x + k) :: addAll xs k
example : Primrec₂ addAll := by primrec_auto

-- a match on two arguments, with overlapping patterns
def both : Option ℕ → Option ℕ → ℕ
  | some a, some b => sq a + b
  | none, some b => b
  | _, _ => 7
example : Primrec₂ both := by primrec_auto
-- under a binder
def under (l : List (Option ℕ)) (k : ℕ) : List ℕ := l.map fun o => match o with
  | some a => sq a + k
  | none => k
example : Primrec₂ under := by primrec_auto

inductive Tok (α : Type) where
  | a (x : α) | b (n m : ℕ) | c
derive_primcodable Tok
def Tok.pair {α} : Tok α → Tok α → Option α
  | .a x, .a _ => some x
  | _, .b _ _ => none
  | _, _ => none
example {α} [Primcodable α] : Primrec₂ (@Tok.pair α) := by primrec_auto

inductive Tree where
  | leaf (n : ℕ) | node (l r : Tree)
derive_primcodable Tree
def Tree.sum : Tree → ℕ → ℕ
  | .leaf n, k => sq n + k
  | .node l r, k => l.sum k + r.sum k
example : Primrec₂ Tree.sum := by primrec_auto
def Tree.left : Tree → Tree
  | .node l _ => l
  | t => t
example : Primrec Tree.left := by primrec_auto
def fib : ℕ → ℕ
  | 0 => 0 | 1 => 1 | n + 2 => sq (fib n) + fib (n + 1)
example : Primrec fib := by primrec_auto
-- function argument
def twice (f : ℕ → ℕ) (n : ℕ) : ℕ := f (f n)
example : Primrec fun p : ℕ × ℕ => twice (fun x => sq x + p.1) p.2 := by primrec_auto
def ack : ℕ → ℕ → ℕ
  | 0, n => n + 1 | m + 1, 0 => ack m 1 | m + 1, n + 1 => ack m (ack (m + 1) n)
example : True := by
  fail_if_success (have : Primrec₂ ack := by primrec_auto)
  trivial
def rose : List (ℕ × Option ℕ) → ℕ → ℕ
  | [], k => k
  | (n, none) :: l, k => sq n + rose l k
  | (_, some m) :: l, k => if h : m < l.length then (l[m]).1 + rose l k else rose l k
example : Primrec₂ rose := by primrec_auto
inductive Rose where | node (n : ℕ) (cs : List Rose)
derive_primcodable Rose
def Rose.total : Rose → ℕ
  | .node n cs => sq n + (cs.map fun c => c.total).sum
example : Primrec Rose.total := by primrec_auto
def halve (n : ℕ) : ℕ := if h : n = 0 then 0 else halve (n / 2) + 1
example : Primrec halve := by primrec_auto
def revAcc : List ℕ → List ℕ → List ℕ
  | [], acc => acc | x :: xs, acc => revAcc xs (x :: acc)
example : Primrec₂ revAcc := by primrec_auto
def isBig (n : ℕ) : Prop := 5 < n
instance : DecidablePred isBig := fun n => inferInstanceAs (Decidable (5 < n))
example : Primrec fun n : ℕ => if isBig n then 1 else 0 := by primrec_auto
def lits (b : Bool) : ℕ → Bool → ℕ
  | 0, true => 1 | 1, _ => 2 | 2, false => 3 | _, _ => if b then 1 else 0
example : Primrec fun z : Bool × ℕ × Bool => lits z.1 z.2.1 z.2.2 := by primrec_auto
example : Primrec fun z : ℕ × Option ℕ => if z.1 = (match z.2 with | some a => sq a | none => 0) then 1 else 0 := by primrec_auto
def subsetSums : List ℕ → ℕ → List ℕ
  | [], acc => [acc]
  | x :: xs, acc => subsetSums xs acc ++ subsetSums xs (acc + sq x)
theorem t1 : Primrec₂ subsetSums := by primrec_auto
def merge : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by l r => l.length + r.length
theorem t2 : Primrec₂ merge := by primrec_auto
def up (k lo hi : ℕ) : ℕ := if lo < hi then up (k + 1) (lo + 1) hi + k else 0
termination_by hi - lo
theorem t3 : Primrec fun p : ℕ × ℕ × ℕ => up p.1 p.2.1 p.2.2 := by primrec_auto
def euclid (a b : ℕ) : ℕ := if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
theorem t4 : Primrec₂ euclid := by primrec_auto
-- conditional calls next to others, and a call in a condition
def mix : List ℕ → ℕ → ℕ
  | [], k => k
  | x :: xs, k => (if x < k then mix xs (k + 1) else 0) + (if mix xs k = 0 then 1 else mix xs (k + x))
theorem t5 : Primrec₂ mix := by primrec_auto
-- polymorphic, no `Inhabited`
def splitAlt {α : Type} : List α → List α → List α → List α × List α
  | [], a, b => (a, b)
  | x :: xs, a, b => splitAlt xs b (x :: a)
theorem t6 {α : Type} [Primcodable α] :
    Primrec fun p : List α × List α × List α => splitAlt p.1 p.2.1 p.2.2 := by primrec_auto
-- a function argument that is fixed
def iterF (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => iterF f n (f a)
theorem t7 : Primrec₂ (iterF sq) := by primrec_auto
def m1 : List ℕ → ℕ → ℕ
  | [], k => k
  | x :: xs, k => if m1 xs k = 0 then 1 else m1 xs (k + x)
example : Primrec₂ m1 := by primrec_auto
def m2 : List ℕ → ℕ → ℕ
  | [], k => k
  | x :: xs, k => (if x < k then m2 xs (k + 1) else 0) + m2 xs (k + x)
example : Primrec₂ m2 := by primrec_auto
def m3 (l : List (List ℕ)) : List ℕ := l.flatMap fun xs => match xs with | [] => [] | x :: ys => ys.drop (if x = 0 then 1 else ys.length)
example : Primrec m3 := by primrec_auto
def m4 : List ℕ → ℕ → Option ℕ
  | [], k => some k
  | x :: xs, k => match m4 xs (k + x) with
    | none => m4 xs k
    | some v => if v = k then none else m4 xs (k + 1)
theorem u5 : Primrec₂ m4 := by primrec_auto
def nest : List ℕ → ℕ → ℕ
  | [], k => k + 1
  | _ :: xs, k => nest xs (nest xs k)
example : Primrec₂ nest := by primrec_auto
def coll (n : ℕ) : ℕ := if n ≤ 1 then 0 else if n % 2 = 0 then coll (n / 2) + 1 else coll (n - 1)
theorem u6 : Primrec coll := by primrec_auto
def bin (l : List ℕ) (x : ℕ) (lo hi : ℕ) : Bool :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if l.getD mid 0 = x then true else if l.getD mid 0 < x then bin l x (mid + 1) hi else bin l x lo mid
  else false
termination_by hi - lo
theorem u7 : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => bin p.1 p.2.1 p.2.2.1 p.2.2.2 := by primrec_auto
end AutoTest

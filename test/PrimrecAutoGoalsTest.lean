/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/

import DiagonaLean

/-! # Tests of `primrec_auto`: the goals it leaves, and its limits

Run by `lake test`. What it cannot prove it leaves as one small goal for each gap, or it fails with the reason. -/

open DiagonaLean.Foundations.Computability

namespace Goals

def sq (n : ℕ) : ℕ := n * n + 3

/-! ### One goal for each helper without a rule

`nest` recurses lexicographically, for which the tactic has no rule. -/

def nest : List ℕ → ℕ → ℕ
  | [], k => k + 1
  | _ :: xs, 0 => nest xs 5
  | x :: xs, k + 1 => nest (x :: xs) k + 1
termination_by l k => (l.length, k)

-- two levels down, used twice, next to helpers that are proved
def mid (l : List ℕ) (k : ℕ) : ℕ := nest l (sq k) + nest l k
def link (p : ℕ × List ℕ) : List ℕ := (p.2.map fun x => mid p.2 (sq x)) ++ [sq p.1]
example (h : Primrec fun p : List ℕ × ℕ => nest p.1 p.2) : Primrec link := by
  primrec_auto
  exact h

-- inside the step of a recursion, and inside a match
def rec2 : List (Option ℕ) → ℕ → ℕ
  | [], k => sq k
  | none :: xs, k => rec2 xs k
  | some a :: xs, k => nest [a] (rec2 xs k) + sq a
example (h : Primrec fun p : List ℕ × ℕ => nest p.1 p.2) : Primrec₂ rec2 := by
  primrec_auto
  exact h

-- inside an accumulator
def acc3 : List ℕ → ℕ → ℕ
  | [], k => nest [k] k
  | x :: xs, k => acc3 xs (nest [x] k)
example (h : Primrec fun p : List ℕ × ℕ => nest p.1 p.2) : Primrec₂ acc3 := by
  primrec_auto
  exact h

-- the goal left is a `Primrec` goal also for `Computable`
example (h : Primrec fun p : List ℕ × ℕ => nest p.1 p.2) :
    Computable fun n : ℕ => nest [n] n + sq n := by
  primrec_auto
  exact h

/-! ### No progress is an error -/

example : True := by
  fail_if_success (have : Primrec₂ nest := by primrec_auto)
  trivial

-- a recursion that changes a function argument
def cps : List ℕ → (ℕ → ℕ) → ℕ
  | [], k => k 0
  | x :: xs, k => cps xs fun r => k (r + x)
example : True := by
  fail_if_success (have : Primrec fun l => cps l id := by primrec_auto)
  trivial

/-! ### Helpers used twice at each level

There are `2 ^ 19` paths from `s20_19` to `s20_0`. Each helper is proved once, and with the whole
library imported no `fun_prop` lemma of another type slows the sums down. -/

def s20_0 (x : ℕ) : ℕ := x + 1
def s20_1 (x : ℕ) : ℕ := s20_0 x + s20_0 (x + 1)
def s20_2 (x : ℕ) : ℕ := s20_1 x + s20_1 (x + 1)
def s20_3 (x : ℕ) : ℕ := s20_2 x + s20_2 (x + 1)
def s20_4 (x : ℕ) : ℕ := s20_3 x + s20_3 (x + 1)
def s20_5 (x : ℕ) : ℕ := s20_4 x + s20_4 (x + 1)
def s20_6 (x : ℕ) : ℕ := s20_5 x + s20_5 (x + 1)
def s20_7 (x : ℕ) : ℕ := s20_6 x + s20_6 (x + 1)
def s20_8 (x : ℕ) : ℕ := s20_7 x + s20_7 (x + 1)
def s20_9 (x : ℕ) : ℕ := s20_8 x + s20_8 (x + 1)
def s20_10 (x : ℕ) : ℕ := s20_9 x + s20_9 (x + 1)
def s20_11 (x : ℕ) : ℕ := s20_10 x + s20_10 (x + 1)
def s20_12 (x : ℕ) : ℕ := s20_11 x + s20_11 (x + 1)
def s20_13 (x : ℕ) : ℕ := s20_12 x + s20_12 (x + 1)
def s20_14 (x : ℕ) : ℕ := s20_13 x + s20_13 (x + 1)
def s20_15 (x : ℕ) : ℕ := s20_14 x + s20_14 (x + 1)
def s20_16 (x : ℕ) : ℕ := s20_15 x + s20_15 (x + 1)
def s20_17 (x : ℕ) : ℕ := s20_16 x + s20_16 (x + 1)
def s20_18 (x : ℕ) : ℕ := s20_17 x + s20_17 (x + 1)
def s20_19 (x : ℕ) : ℕ := s20_18 x + s20_18 (x + 1)
set_option maxHeartbeats 100000 in
example : Primrec s20_19 := by primrec_auto

end Goals

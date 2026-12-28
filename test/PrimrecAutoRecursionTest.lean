/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/

import DiagonaLean

/-! # Tests of `primrec_auto`: recursion

Run by `lake test`. Recursion through lists and options, with accumulators, by a measure, nested and mutual. -/

open DiagonaLean.Foundations.Computability

namespace Gaps
inductive T where | leaf (n : ℕ) | node (l r : T)
derive_primcodable T
inductive R where | node (n : ℕ) (cs : List R)
derive_primcodable R
-- A nested
def nest : List ℕ → ℕ → ℕ | [], k => k + 1 | _ :: xs, k => nest xs (nest xs k)
theorem A_nested : Primrec₂ nest := by primrec_auto
-- B tree accumulator
def flat : T → List ℕ → List ℕ | .leaf n, a => n :: a | .node l r, a => flat l (n2 r a) where n2 (_ : T) (a : List ℕ) := a
def depthAcc : T → ℕ → ℕ | .leaf n, d => n + d | .node l r, d => depthAcc l (d + 1) + depthAcc r (d + 1)
theorem B_treeAcc : Primrec₂ depthAcc := by primrec_auto
-- D mutual
mutual
def ev : ℕ → Bool | 0 => true | n + 1 => od n
def od : ℕ → Bool | 0 => false | n + 1 => ev n
end
theorem D_mutual : Primrec ev := by primrec_auto
-- E calls under a binder
def under : ℕ → ℕ | 0 => 1 | n + 1 => ((List.range (n + 1)).attach.map fun i => under i.1).sum
decreasing_by have := List.mem_range.1 i.2; omega
theorem E_underBinder : Primrec under := by primrec_auto
-- F course of values through an if
def fibIf (n : ℕ) : ℕ := if n < 2 then n else fibIf (n - 1) + fibIf (n - 2)
theorem F_fibIf : Primrec fibIf := by primrec_auto
-- G rose tree with accumulator
def rs : R → ℕ → ℕ | .node n cs, k => n + k + (cs.map fun c => rs c (k + 1)).sum
termination_by r => sizeOf r
theorem G_roseAcc : Primrec₂ rs := by primrec_auto
-- H grandchildren
def gc : T → ℕ | .leaf n => n | .node (.leaf a) r => a + gc r | .node (.node a b) r => gc a + gc b + gc r
theorem H_grandchild : Primrec gc := by primrec_auto
-- J user-defined predicate by quantifier
def bd (n : ℕ) : Bool := decide (∀ m < n, m * m ≠ n)
theorem J_bounded : Primrec bd := by primrec_auto
-- K subtype / dependent argument
def hd (l : List ℕ) (h : l ≠ []) : ℕ := l.head h
def useHd (l : List ℕ) : ℕ := if h : l ≠ [] then hd l h else 0
theorem K_proofArg : Primrec useHd := by primrec_auto
-- L returns a function
def fnRes : List ℕ → (ℕ → ℕ) | [] => id | x :: xs => fun k => fnRes xs (k + x)
theorem L_fnResult : Primrec₂ fnRes := by primrec_auto
-- N Fin argument
def finSum : {n : ℕ} → (Fin n → ℕ) → ℕ := fun f => ∑ i, f i
def useFin (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, i * i
theorem N_finsetSum : Primrec useFin := by primrec_auto
-- O Id.run / for loops
def loop (l : List ℕ) : ℕ := Id.run do
  let mut s := 0
  for x in l do s := s + x
  return s
theorem O_forLoop : Primrec loop := by primrec_auto
-- P string
def strLen (s : String) : ℕ := s.length
theorem P_string : Primrec strLen := by primrec_auto
-- Q array
def arr (a : Array ℕ) : ℕ := a.size
theorem Q_array : Primrec arr := by primrec_auto
-- R halving the bigger argument by subtraction, gcd by subtraction
def gsub (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else if a < b then gsub a (b - a) else gsub (a - b) b
termination_by a + b
theorem R_gcdSub : Primrec₂ gsub := by primrec_auto
-- S mutual with different value types and parameters
mutual
def mA : List ℕ → ℕ → List ℕ | [], k => [k] | x :: xs, k => (if mB xs (k + x) then x else k) :: mA xs k
def mB : List ℕ → ℕ → Bool | [], k => k % 2 = 0 | x :: xs, k => (mA xs x).length < k
end
theorem S_mutualTypes : Primrec₂ mA := by primrec_auto
theorem S_mutualTypes' : Primrec₂ mB := by primrec_auto
-- T nested inside choices
def nc : ℕ → ℕ → ℕ | 0, a => a | n + 1, a => if nc n a < 3 then nc n (nc n a + 1) else match nc n (a + 1) with | 0 => a | b + 1 => nc n (b + nc n b)
theorem T_nestedChoice : Primrec₂ nc := by primrec_auto
def nest3 : ℕ → ℕ → ℕ | 0, a => a * a | n + 1, a => nest3 n (a + nest3 n (n * nest3 n (a + 1)))
theorem T_nest3 : Primrec₂ nest3 := by primrec_auto
-- U nested on a computed value, with a checked bound
def ng (n : ℕ) : ℕ := if h : n = 0 then 0 else if h' : ng (n - 1) < n then n - ng (ng (n - 1)) else 0
theorem U_checked : Primrec ng := by primrec_auto
-- V worklist of trees
def wl : List T → ℕ → ℕ | [], a => a | .leaf n :: ts, a => wl ts (a + n) | .node l r :: ts, a => wl (l :: r :: ts) (a + 1)
termination_by ts => (ts.map sizeOf).sum
decreasing_by all_goals simp <;> omega
theorem V_worklist : Primrec₂ wl := by primrec_auto
-- W polymorphic tree
inductive PT (α : Type) where | nil | node (x : α) (ys : List ℕ) (l r : PT α)
derive_primcodable PT
def PT.paths {α : Type} : PT α → List α → List (List α) | .nil, p => [p] | .node x _ l r, p => l.paths (x :: p) ++ r.paths (x :: p)
theorem W_polyTree {α : Type} [Primcodable α] : Primrec₂ (@PT.paths α) := by primrec_auto
-- X range loop with two variables
def loop2 (n : ℕ) : ℕ := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    (a, b) := (b, a + b + i)
  return a
theorem X_loop2 : Primrec loop2 := by primrec_auto
-- Y flatMap calls, partial functions
def sub : R → ℕ → List ℕ | .node n cs, k => (n + k) :: cs.flatMap fun c => sub c (k + 1)
termination_by r => sizeOf r
theorem Y_flatMap : Primrec₂ sub := by primrec_auto
def firstLast (l : List ℕ) : ℕ := if h : l ≠ [] then l.head h + l.getLast h else 0
theorem Z_headLast : Primrec firstLast := by primrec_auto
-- rose trees, children used directly
def R.kids : R → List R | .node _ cs => cs
theorem R_kids : Primrec R.kids := by primrec_auto
def R.prune : R → ℕ → List R | .node n cs, k => if n < k then cs else [.node k (cs.map fun c => c)]
theorem R_prune : Primrec₂ R.prune := by primrec_auto
end Gaps

namespace Lists
inductive R where | node (n : ℕ) (cs : List R)
derive_primcodable R
inductive O where | node (n : ℕ) (c : Option O)
derive_primcodable O
-- 1. foldr, foldl, any, all
def r01 : R → ℕ | .node n cs => cs.foldr (fun c acc => r01 c + acc) n
theorem r01_foldr : Primrec r01 := by primrec_auto
def r02 : R → Bool | .node n cs => n = 0 || cs.any fun c => r02 c
theorem r02_any : Primrec r02 := by primrec_auto
def r02' : R → ℕ → Bool | .node n cs, k => n < k && cs.all fun c => r02' c (k + n)
termination_by r => sizeOf r
theorem r02_all : Primrec₂ r02' := by primrec_auto
def r03 : R → ℕ → ℕ | .node n cs, k => cs.foldl (fun acc c => acc * 2 + r03 c (k + 1)) (n + k)
termination_by r => sizeOf r
theorem r03_foldl : Primrec₂ r03 := by primrec_auto
-- 2. several calls for each entry, next to others
def r04 : R → ℕ → ℕ | .node n cs, k => (cs.map fun c => r04 c k + r04 c (k + 1)).sum + n
termination_by r => sizeOf r
theorem r04_two : Primrec₂ r04 := by primrec_auto
def r05 : R → ℕ → List ℕ | .node n cs, k => (cs.map fun c => (r05 c k).length) ++ (cs.flatMap fun c => r05 c (k + n) ++ r05 c 0) ++ [n]
termination_by r => sizeOf r
theorem r05_twoLists : Primrec₂ r05 := by primrec_auto
def r06 : R → ℕ → ℕ | .node n cs, k => (cs.map fun c => if k < n then r06 c (k + 1) else 0).sum + n
termination_by r => sizeOf r
theorem r06_choiceInside : Primrec₂ r06 := by primrec_auto
def r05b : R → ℕ → ℕ | .node n cs, k => (cs.map fun c => r05b c k).sum + (if k = 0 then 0 else cs.foldr (fun c a => max a (r05b c (k - 1))) 0) + if cs.any (fun c => r05b c 1 = 2) then 1 else 0
termination_by r => sizeOf r
theorem r05_three : Primrec₂ r05b := by primrec_auto
def r05c : R → Bool | .node n cs => if cs.any (fun c => r05c c) then n ≠ 0 else cs.all fun c => r05c c
theorem r05_condition : Primrec r05c := by primrec_auto
-- 3. options
def r07 : O → ℕ → ℕ | .node n c, k => n + k + (c.attach.map fun c => r07 c.1 (k + 1)).getD 0
termination_by o => sizeOf o
decreasing_by have := DiagonaLean.Foundations.Computability.Auto.sizeOf_lt_of_eq_some c.2; simp; omega
theorem r07_optionMap : Primrec₂ r07 := by primrec_auto
def r08 : O → ℕ → ℕ | .node n c, k => match c with | none => k | some c => r08 c (k + n) + r08 c 0
theorem r08_optionMatch : Primrec₂ r08 := by primrec_auto
-- 4. a function argument that depends on the input
def iter (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => f (iter f n)
theorem r09_iter : Primrec fun p : ℕ × ℕ => iter (fun x => x + p.1) p.2 := by primrec_auto
def iterA (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ | [], a => a | x :: xs, a => iterA f xs (f x a)
def useIter (p : ℕ × ℕ × List ℕ) : List ℕ := p.2.2.map fun y => iterA (fun x a => x * p.1 + a * y) p.2.2 p.2.1
theorem r10_iterUnder : Primrec useIter := by primrec_auto
-- 5. decrease by a lemma
def qs (l : List ℕ) : List ℕ := match l with
  | [] => []
  | x :: xs => qs (xs.filter (· < x)) ++ x :: qs (xs.filter (x ≤ ·))
termination_by l.length
decreasing_by all_goals (simp only [List.length_unattach, List.length_cons]; exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp)))
theorem r11_quicksort : Primrec qs := by primrec_auto
def dd (l : List ℕ) : List ℕ := match l with | [] => [] | x :: xs => x :: dd (xs.filter (· ≠ x))
termination_by l.length
decreasing_by (simp only [List.length_unattach, List.length_cons]; exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp)))
theorem r12_dedup : Primrec dd := by primrec_auto
def er (l : List ℕ) : ℕ := match l with | [] => 0 | x :: xs => 1 + er (xs.erase (x + 1))
termination_by l.length
decreasing_by grind
theorem r13_erase : Primrec er := by primrec_auto
-- terms with lists of subterms
inductive Tm where | var (n : ℕ) | app (f : ℕ) (ts : List Tm)
def Tm.subst (s : List (ℕ × Tm)) : Tm → Tm
  | .var n => ((s.find? fun p => p.1 = n).map Prod.snd).getD (.var n)
  | .app f ts => .app f (ts.map fun t => t.subst s)
def Tm.occurs (n : ℕ) : Tm → Bool | .var m => m = n | .app _ ts => ts.any fun t => t.occurs n
def Tm.depth : Tm → ℕ | .var _ => 0 | .app _ ts => (ts.map fun t => t.depth).foldr max 0 + 1
derive_primrec_all Tm.subst
derive_primrec_all Tm.occurs
derive_primrec_all Tm.depth
example : True := by
  fail_if_success (have : Primrec fun l => cps l id := by primrec_auto)
  trivial
def hyper : ℕ → ℕ → ℕ | 0, n => n + 1 | m + 1, n => (List.replicate (n + 1) ()).foldr (fun _ acc => hyper m acc) 1
example : True := by
  fail_if_success (have : Primrec₂ hyper := by primrec_auto)
  trivial
end Lists

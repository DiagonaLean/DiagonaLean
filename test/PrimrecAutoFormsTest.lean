/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/

import DiagonaLean

/-! # Tests of `primrec_auto`: every form of `match` and term

Run by `lake test`. One theorem for each form. -/

open DiagonaLean.Foundations.Computability

namespace Forms
inductive Col where | r | g | b deriving DecidableEq
derive_primcodable Col
structure Pt where
  x : ℕ
  ys : List ℕ
derive_primcodable Pt
structure Pt3 extends Pt where
  z : Bool
derive_primcodable Pt3
-- every form of match and term, one theorem each
def f01 (c : Col) (n : ℕ) : ℕ := match c with | .r => n | .g => n + 1 | .b => 0
theorem t01_enum : Primrec₂ f01 := by primrec_auto
def f02 (c : Col) (n : ℕ) : ℕ := match c with | .r => n | _ => 0
theorem t02_enumDefault : Primrec₂ f02 := by primrec_auto
def f03 (i : Fin 3) (n : ℕ) : ℕ := match i with | 0 => n | 1 => 2 * n | 2 => 7
theorem t03_fin : Primrec₂ f03 := by primrec_auto
def f04 (k : ℕ) (i : Fin (4)) (n : ℕ) : ℕ := match i with | ⟨0, _⟩ => n | ⟨j + 1, _⟩ => j + k
theorem t04_finMk : Primrec fun p : ℕ × Fin 4 × ℕ => f04 p.1 p.2.1 p.2.2 := by primrec_auto
def f05 (c : Char) (n : ℕ) : ℕ := match c with | 'a' => n | 'b' => 1 | _ => 0
theorem t05_char : Primrec₂ f05 := by primrec_auto
def f06 (i : ℤ) (n : ℕ) : ℕ := match i with | .ofNat m => m + n | .negSucc m => m
theorem t06_int : Primrec₂ f06 := by primrec_auto
def f07 (u : Unit) (n : ℕ) : ℕ := match u with | () => n
theorem t07_unit : Primrec₂ f07 := by primrec_auto
def f09 (p : Pt) (n : ℕ) : ℕ := match p with | ⟨x, []⟩ => x | ⟨x, y :: _⟩ => x + y + n
theorem t09_struct : Primrec₂ f09 := by primrec_auto
def f10 (p : Pt3) : ℕ := if p.z then p.x else p.ys.length
theorem t10_extends : Primrec f10 := by primrec_auto
def f11 (p : Pt) (n : ℕ) : Pt := { p with x := p.x + n }
theorem t11_update : Primrec₂ f11 := by primrec_auto
def f13 (n m : ℕ) : ℕ := match decide (n < m), n with | true, k + 1 => k | _, _ => m
theorem t13_decide : Primrec₂ f13 := by primrec_auto
def f14 (n m : ℕ) : ℕ := match h : n + m with | 0 => 0 | k + 1 => k + n
theorem t14_matchEq : Primrec₂ f14 := by primrec_auto
def f15 (o : Option (ℕ × Option ℕ)) : ℕ := if let some (a, some b) := o then a + b else 0
theorem t15_ifLet : Primrec f15 := by primrec_auto
def f16 (n : ℕ) : ℕ := let (a, b) := (n + 1, n * 2); have c := a + b; c * c
theorem t16_let : Primrec f16 := by primrec_auto
def f17 (n : ℕ) : ℕ := Nat.rec 1 (fun k r => r * (k + 1)) n
theorem t17_rec : Primrec f17 := by primrec_auto
def f18 (l : List ℕ) (n : ℕ) : List ℕ := l.foldl (fun acc x => if x < n then match acc with | [] => [x] | y :: ys => (x + y) :: ys else acc) []
theorem t18_fold : Primrec₂ f18 := by primrec_auto
def f19 (n : ℕ) (b : Bool) : ℕ := if n < 3 ∧ b ∨ ¬ n = 7 then 1 else 0
theorem t19_props : Primrec₂ f19 := by primrec_auto
def f20 (l : List ℕ) : Bool := l.all fun x => l.any fun y => x < y || x == y
theorem t20_allAny : Primrec f20 := by primrec_auto
def f21 (n : ℕ) : ℕ ⊕ Col := if n = 0 then .inr .g else .inl (n - 1)
theorem t21_ctor : Primrec f21 := by primrec_auto
def f22 (x : ℕ ⊕ Col) : ℕ := x.elim id fun c => if c = .r then 0 else 1
theorem t22_sumElim : Primrec f22 := by primrec_auto
def f23 (n : ℕ) (h : 0 < n) : ℕ := n - 1
theorem t23_guard : Primrec fun n => if h : 0 < n then f23 n h else 0 := by primrec_auto
def f24 (n : ℕ) : ℕ := match n with | 100 => 1 | 1000000 => 2 | _ => 3
theorem t24_bigLit : Primrec f24 := by primrec_auto
def f25 (l : List Col) (n : ℕ) : ℕ := match l with | [.r, .g] => n | .b :: _ => 1 | _ => 2
theorem t25_listPat : Primrec₂ f25 := by primrec_auto
def f27 (n : ℕ) : ℕ := (fun p : ℕ × ℕ => p.1 + p.2) (Prod.map (· + 1) id (n, n))
theorem t27_prodMap : Primrec f27 := by primrec_auto
def f28 (n : ℕ) : ℕ := n |> Nat.succ |> Function.comp (· + 1) (· * 2)
theorem t28_comp : Primrec f28 := by primrec_auto
def f29 (n : ℕ) (hn : n ≠ 0) : ℕ := n
def f30 (b : Bool) (n : ℕ) : ℕ := bif b && n == 2 then 0 else cond b n 1
theorem t30_cond : Primrec₂ f30 := by primrec_auto
def f31 (x y : ℕ) : Ordering := compare x y
theorem t31_compare : Primrec₂ f31 := by primrec_auto
def f32 (x y : ℕ) : ℕ := match compare x y with | .lt => 0 | .eq => 1 | .gt => 2
theorem t32_matchCompare : Primrec₂ f32 := by primrec_auto
def f33 (x : ℕ) : ℕ := if x % 2 = 0 then x >>> 1 else x ^^^ 1
theorem t33_bits : Primrec f33 := by primrec_auto
def f36 (n : ℕ) : ℕ := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 2 = 0 then s := s + i else s := s * 2
  return s
theorem t36_loopIf : Primrec f36 := by primrec_auto
def f37 (n : ℕ) : ℕ := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i = 7 then break
    s := s + i
  return s
theorem t37_loopBreak : Primrec f37 := by primrec_auto
-- nested loops, string literals and exceptions
def loopNested (l : List ℕ) : ℕ := Id.run do
  let mut s := 0
  for x in l do for y in l do s := s + x * y
  return s
theorem t_loopNested : Primrec loopNested := by primrec_auto
def stringLit (s : String) : ℕ := match s with | "add" => 1 | "mul" => 2 | _ => 0
theorem t_stringLit : Primrec stringLit := by primrec_auto
def exc (n : ℕ) : Except String ℕ :=
  if n = 0 then throw "zero" else do let m ← pure (n - 1); return m + 1
theorem t_except : Primrec exc := by primrec_auto

end Forms

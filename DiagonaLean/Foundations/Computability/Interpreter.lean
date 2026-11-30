/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.RunAfterWrite

@[expose] public section

/-! # A universal interpreter for Mathlib's program codes

`exists_base` gives finite constants `B : Base` such that, for every program `c : Code` and every
`m ∈ c.eval 0`, the machine `NM B.K (tapeOf B ⟨c⟩)` outputs whether `m ≠ 0` on the empty input.

The constants are obtained classically, once. Given them, `tapeOf B` and `NM B.K` are untagged, and
`tapeOf B` is primitive recursive (`tapeOf_prim`). So the machine for a program is an ordinary
function of the program's code, even though Mathlib's compiler is `noncomputable`.

Only the forward direction is proved: nothing is said about a program that diverges.

## Main statements

* `Base`, `tapeOf`: the constants and the input tape.
* `tape_eq`, `tapeOf_prim`: the tape agrees with `exists_machine`, and is primitive recursive.
* `Base.Good`, `exists_base`: correctness of the interpreter.
-/

namespace DiagonaLean.Foundations.Computability

open Cslib.Turing Turing Nat.Partrec

/-- The finite constants of the interpreter. -/
structure Base where
  /-- The interpreter. -/
  K : UConst
  /-- The first block of the tape. -/
  e₀ : List Bool
  /-- The block for a `0` digit. -/
  e0 : List Bool
  /-- The block for a `1` digit. -/
  e1 : List Bool

/-- One step of writing the digits of a number, least significant first. -/
def bitsStep (x : ℕ × List Bool) : ℕ × List Bool :=
  if x.1 = 0 then x else (x.1 / 2, x.2 ++ [if x.1 % 2 = 1 then true else false])

/-- The binary digits of `n`, least significant first. -/
def bitsOf (n : ℕ) : List Bool := (bitsStep^[n] (n, [])).2

/-- The tape carrying the number `n`. -/
def tapeOf (B : Base) (n : ℕ) : List Bool :=
  B.e₀ ++ (bitsOf n).reverse.flatMap fun b => if b = true then B.e1 else B.e0

/-- The digit symbol of a bit. -/
def bitG (b : Bool) : PartrecToTM2.Γ' := if b = true then .bit1 else .bit0

/-- On a positive number, `trNat` is `trPosNum`. -/
theorem trNat_pos (p : PosNum) : PartrecToTM2.trNat (p : ℕ) = PartrecToTM2.trPosNum p := by
  have : (((p : ℕ) : ℕ) : Num) = Num.pos p := PosNum.of_to_nat p
  rw [PartrecToTM2.trNat, this]
  rfl

/-- For `n ≠ 0`, the digits `trNat n` are the digit of `n % 2` followed by `trNat (n / 2)`. -/
theorem trNat_step {n : ℕ} (hn : n ≠ 0) : PartrecToTM2.trNat n =
    bitG (if n % 2 = 1 then true else false) :: PartrecToTM2.trNat (n / 2) := by
  obtain ⟨p, rfl⟩ : ∃ p : PosNum, n = (p : ℕ) := by
    have hc := Num.to_of_nat n
    cases hx : (n : Num) with
    | zero =>
      rw [hx] at hc
      exact absurd hc.symm hn
    | pos p =>
      rw [hx] at hc
      exact ⟨p, hc.symm⟩
  cases p with
  | one =>
    have h1 : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
    have h2 := trNat_pos PosNum.one
    rw [h1] at h2 ⊢
    rw [h2]
    simp [PartrecToTM2.trNat_zero, bitG, PartrecToTM2.trPosNum]
  | bit0 q =>
    have h2 : ((q.bit0 : PosNum) : ℕ) = q + q := PosNum.cast_bit0 q
    have h3 : ((q : ℕ) + q) % 2 ≠ 1 := by omega
    have h4 : ((q : ℕ) + q) / 2 = q := by omega
    rw [h2, ← h2, trNat_pos, h2, h4, trNat_pos, ite_eq_right_of_eq_false _ _ (eq_false h3)]
    rfl
  | bit1 q =>
    have h2 : ((q.bit1 : PosNum) : ℕ) = q + q + 1 := PosNum.cast_bit1 q
    have h3 : ((q : ℕ) + q + 1) % 2 = 1 := by omega
    have h4 : ((q : ℕ) + q + 1) / 2 = q := by omega
    rw [h2, ← h2, trNat_pos, h2, h4, trNat_pos, ite_eq_left_of_eq_true _ _ (eq_true h3)]
    rfl

/-- If `m ≤ f`, then the bits after `f` steps of `bitsStep` from `(m, acc)`, as `bitG` symbols,
are those of `acc` followed by `trNat m`. -/
theorem bits_iter (f m : ℕ) (acc : List Bool) (hm : m ≤ f) :
    ((bitsStep^[f] (m, acc)).2).map bitG = acc.map bitG ++ PartrecToTM2.trNat m := by
  induction f generalizing m acc with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [PartrecToTM2.trNat_zero]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : m = 0
    · subst h0
      have : bitsStep (0, acc) = (0, acc) := by simp [bitsStep]
      rw [this]
      exact ih 0 acc (Nat.zero_le _)
    · have : bitsStep (m, acc) =
          (m / 2, acc ++ [if m % 2 = 1 then true else false]) := by simp [bitsStep, h0]
      rw [this, ih _ _ (by omega), trNat_step h0]
      simp

/-- The bits of `n`, as `bitG` symbols, are `trNat n`. -/
theorem bitsOf_map (n : ℕ) : (bitsOf n).map bitG = PartrecToTM2.trNat n := by
  simpa [bitsOf] using bits_iter n n [] le_rfl

/-- If `e` sends `bit0` and `bit1` to the blocks of `B`, then the tape of `n` built from `e` is
`tapeOf B n`. -/
theorem tape_eq (B : Base) (e : PartrecToTM2.Γ' → List Bool) (h0 : e .bit0 = B.e0)
    (h1 : e .bit1 = B.e1) (n : ℕ) :
    B.e₀ ++ (PartrecToTM2.trNat n).reverse.flatMap e = tapeOf B n := by
  rw [tapeOf, ← bitsOf_map, ← List.map_reverse, List.flatMap_map]
  congr 2
  funext b
  cases b <;> simp [bitG, h0, h1]

/-- `bitsStep` is primitive recursive. -/
theorem bitsStep_prim : Primrec bitsStep := by
  unfold bitsStep
  fun_prop

attribute [fun_prop] bitsStep_prim

/-- `bitsOf` is primitive recursive. -/
@[fun_prop] theorem bitsOf_prim : Primrec bitsOf := by
  unfold bitsOf; fun_prop

/-- `tapeOf B` is primitive recursive. -/
@[fun_prop] theorem tapeOf_prim (B : Base) : Primrec (tapeOf B) := by
  unfold tapeOf; fun_prop

/-- `Code.curry` applied to primitive recursive functions is primitive recursive. -/
@[fun_prop] theorem prim_curry {α : Type*} [Primcodable α] {f : α → Code} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => (f x).curry (g x) :=
  Code.primrec₂_curry.comp hf hg

/-! ### The interpreter -/

/-- The interpreter is correct. -/
def Base.Good (B : Base) : Prop :=
  ∀ (c : Code) (m : ℕ), m ∈ c.eval 0 →
    (NM B.K (tapeOf B (Encodable.encode c))).Outputs [] [decide (m ≠ 0)]

/-- Some `Base` is correct. -/
theorem exists_base : ∃ B : Base, B.Good := by
  have hg : Partrec fun n : ℕ => Code.eval (Denumerable.ofNat Code n) 0 :=
    Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)
  obtain ⟨W, e₀, e, hW, -⟩ := exists_machine _ hg
  obtain ⟨K, hK⟩ := exists_uconst W
  refine ⟨⟨K, e₀, e .bit0, e .bit1⟩, fun c m hm => ?_⟩
  have h := hW (Encodable.encode c) m (by simpa [Denumerable.ofNat_encode] using hm)
  rw [tape_eq ⟨K, e₀, e .bit0, e .bit1⟩ e rfl rfl] at h
  exact hK _ _ h

/-- The value of a digit string. -/
def valG : List Turing.PartrecToTM2.Γ' → ℕ
  | [] => 0
  | d :: t => 2 * valG t + (if d = Turing.PartrecToTM2.Γ'.bit1 then 1 else 0)

/-- `valG` inverts `trNat`. -/
theorem valG_trNat (n : ℕ) : valG (Turing.PartrecToTM2.trNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [valG, Turing.PartrecToTM2.trNat_zero]
    · rw [trNat_step h0, valG, ih (n / 2) (by omega)]
      by_cases h1 : n % 2 = 1
      · simp [bitG, h1]
        omega
      · simp [bitG, h1]
        omega

/-- `bitsOf` is injective. -/
theorem bitsOf_injective : Function.Injective bitsOf := fun a b h => by
  have := congrArg (fun l => valG (l.map bitG)) h
  simpa [bitsOf_map, valG_trNat] using this

/-- The binary digits of the pair of two numbers. -/
def bitsPair (a b : ℕ) : List Bool := bitsOf (Nat.pair a b)

/-- `bitsPair` is injective in both arguments. -/
theorem bitsPair_injective {a b c d : ℕ} (h : bitsPair a b = bitsPair c d) : a = c ∧ b = d :=
  Nat.pair_eq_pair.1 (bitsOf_injective h)

/-- `bitsPair` applied to primitive recursive functions is primitive recursive. -/
@[fun_prop] theorem prim_bitsPair {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun x => bitsPair (f x) (g x) := by
  unfold bitsPair; fun_prop

end DiagonaLean.Foundations.Computability

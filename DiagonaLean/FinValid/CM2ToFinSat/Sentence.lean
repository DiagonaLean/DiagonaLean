/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Basic
public import DiagonaLean.CM2.Basic

@[expose] public section

/-! # The sentence of a two-counter machine

`machineSentence p` is a first-order sentence that has a finite model iff the two-counter machine
`p` halts from address 0 with both counters zero. It uses the binary relation symbols `0`, `1`,
`2` and the unary relation symbols `i`:

* `x < y` (symbol `0`) is a strict linear order. Its elements serve both as times and as counter
  values: the `j`-th element from the least one stands for the number `j`.
* `A t x` and `B t x` (symbols `1` and `2`) say that at time `t` the first or second counter
  holds `x`.
* `S_i t` (unary symbol `i`) says that at time `t` the machine is at address `i`.

The axioms say that the order is a strict linear order (`orderAx`); that at the least time the
machine is at address 0 with both counters at the least element (`initAx`); and, for every
address `i` of the program, that a time at address `i` has a successor time that carries the
configuration after the instruction at `i` (`stepAx`). A time at an address outside the program
needs no successor, so in a finite model the run reaches an address outside the program.

The counters are relations, so a time may hold several values, and the axioms only say that the
values of the next time include the updated ones. This is enough: a model holds the values of the
run of the machine, possibly with others.

Each axiom is stated in Mathlib's syntax, and `realize_machineSentence` gives its meaning:
`M ⊨ machineSentence p` iff `M` satisfies `OrderAxioms`, `InitAxiom` and `StepAxiom` for every
instruction.

## Main definitions

* `machineSentence`: the sentence of a two-counter machine.
* `Lt`, `Cnt`, `St`, `IsFirst`, `IsSucc`, `Copies`, `Executes`: what the symbols and the formulas
  built from them mean in a structure.
* `OrderAxioms`, `InitAxiom`, `StepAxiom`: what the axioms mean in a structure.

## Main statements

* `realize_machineSentence`: the meaning of `machineSentence p` in a structure.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open FirstOrder Language Structure BoundedFormula DiagonaLean.CM2

/-! ### Symbols and formulas -/

/-- `relSym n i` is the relation symbol of arity `n` with index `i`. -/
def relSym (n i : ℕ) : language.Relations n := i

/-- `Fml n` is the type of formulas of `language` with no free variables and `n` bound variables.
-/
abbrev Fml (n : ℕ) := language.BoundedFormula Empty n

/-- `otherCounter c` is the counter that is not `c`. -/
def otherCounter : Counter → Counter
  | .fst => .snd
  | .snd => .fst

/-- `counterIndex c` is the index of the binary relation symbol of the counter `c`. -/
def counterIndex : Counter → ℕ
  | .fst => 1
  | .snd => 2

/-- `ltF x y` is the formula `x < y`. -/
def ltF {n : ℕ} (x y : Fin n) : Fml n := (relSym 2 0).boundedFormula₂ &x &y

/-- `cntF c t x` is the formula saying that at time `t` the counter `c` holds `x`. -/
def cntF {n : ℕ} (c : Counter) (t x : Fin n) : Fml n :=
  (relSym 2 (counterIndex c)).boundedFormula₂ &t &x

/-- `stF i t` is the formula saying that at time `t` the machine is at address `i`. -/
def stF {n : ℕ} (i : ℕ) (t : Fin n) : Fml n := (relSym 1 i).boundedFormula₁ &t

/-- `firstF x` is the formula saying that no element is below `x`. -/
def firstF {n : ℕ} (x : Fin n) : Fml n := ∀' ∼(ltF (Fin.last n) x.castSucc)

/-- `succF x y` is the formula saying that `y` is the immediate successor of `x`. -/
def succF {n : ℕ} (x y : Fin n) : Fml n :=
  ltF x y ⊓ ∀' ∼(ltF x.castSucc (Fin.last n) ⊓ ltF (Fin.last n) y.castSucc)

/-- `copyF c t t'` is the formula saying that every value of the counter `c` at time `t` is a
value of `c` at time `t'`. -/
def copyF {n : ℕ} (c : Counter) (t t' : Fin n) : Fml n :=
  ∀' (cntF c t.castSucc (Fin.last n) ⟹ cntF c t'.castSucc (Fin.last n))

/-! ### The axioms -/

/-- `trichotomyAx` says that any two elements `x` and `y` satisfy `x < y`, `x = y` or `y < x`. -/
def trichotomyAx : language.Sentence := ∀' ∀' (ltF 0 1 ⊔ ((&0 =' &1) ⊔ ltF 1 0))

/-- `orderAx` says that `<` is a strict linear order. -/
def orderAx : language.Sentence :=
  (relSym 2 0).irreflexive ⊓ ((relSym 2 0).transitive ⊓ trichotomyAx)

/-- `initAx` says that at the least time the machine is at address 0 and both counters hold the
least element. -/
def initAx : language.Sentence :=
  ∃' (firstF 0 ⊓ (stF 0 0 ⊓ (cntF .fst 0 0 ⊓ cntF .snd 0 0)))

/-- `bodyF ins` says, of a time `0` and its successor `1`, that the instruction `ins` takes the
configuration at `0` to one held at `1` (`Executes`). -/
def bodyF : Instr → Fml 2
  | .inc c n =>
    ∀' (cntF c 0 2 ⟹ ∃' (succF 2 3 ⊓ (cntF c 1 3 ⊓ (copyF (otherCounter c) 0 1 ⊓ stF n 1))))
  | .dec c n z =>
    ∀' (cntF c 0 2 ⟹
      ((firstF 2 ⟹ (cntF c 1 2 ⊓ (copyF (otherCounter c) 0 1 ⊓ stF z 1))) ⊓
        (∼(firstF 2) ⟹ ∃' (succF 3 2 ⊓ (cntF c 1 3 ⊓ (copyF (otherCounter c) 0 1 ⊓ stF n 1))))))

/-- `stepAx i ins` says that a time at address `i` has a successor time that carries the
configuration after the instruction `ins`. -/
def stepAx (i : ℕ) (ins : Instr) : language.Sentence := ∀' (stF i 0 ⟹ ∃' (succF 0 1 ⊓ bodyF ins))

/-- `stepAxioms p i` is the conjunction of the step axioms of the instructions of `p`, the first
one at address `i`. -/
def stepAxioms : List Instr → ℕ → language.Sentence
  | [], _ => ⊤
  | ins :: p, i => stepAx i ins ⊓ stepAxioms p (i + 1)

/-- **The reduction.** `machineSentence p` is the sentence of the two-counter machine `p`. It has a
finite model iff `p` halts from address 0 with both counters zero. -/
def machineSentence (p : List Instr) : language.Sentence :=
  orderAx ⊓ (initAx ⊓ stepAxioms p 0)

/-! ### The meaning of the symbols and axioms in a structure -/

variable (M : Type) [language.Structure M]

/-- `Lt M x y` says that the relation `x < y` holds in `M`. -/
def Lt (x y : M) : Prop := RelMap (relSym 2 0) ![x, y]

/-- `Cnt M c t x` says that in `M`, the counter `c` holds `x` at time `t`. -/
def Cnt (c : Counter) (t x : M) : Prop := RelMap (relSym 2 (counterIndex c)) ![t, x]

/-- `St M i t` says that in `M`, the machine is at address `i` at time `t`. -/
def St (i : ℕ) (t : M) : Prop := RelMap (relSym 1 i) ![t]

/-- `IsFirst M x` says that no element of `M` is below `x`. -/
def IsFirst (x : M) : Prop := ∀ y, ¬ Lt M y x

/-- `IsSucc M x y` says that `y` is the immediate successor of `x` in `M`. -/
def IsSucc (x y : M) : Prop := Lt M x y ∧ ∀ z, ¬ (Lt M x z ∧ Lt M z y)

/-- `Copies M c t t'` says that every value of the counter `c` at time `t` is a value at time
`t'`. -/
def Copies (c : Counter) (t t' : M) : Prop := ∀ z, Cnt M c t z → Cnt M c t' z

/-- `Executes M ins t t'` says that `ins` takes every configuration held at `t` to one held at
`t'`: for every value `x` of the counter of `ins` at `t`, the updated value is a value at `t'`, the
values of the other counter at `t` are values at `t'`, and `t'` is at the next address, which for
`dec` depends on whether `x` is first. -/
def Executes : Instr → M → M → Prop
  | .inc c n, t, t' => ∀ x, Cnt M c t x →
    ∃ y, IsSucc M x y ∧ Cnt M c t' y ∧ Copies M (otherCounter c) t t' ∧ St M n t'
  | .dec c n z, t, t' => ∀ x, Cnt M c t x →
    (IsFirst M x → Cnt M c t' x ∧ Copies M (otherCounter c) t t' ∧ St M z t') ∧
    (¬ IsFirst M x → ∃ y, IsSucc M y x ∧ Cnt M c t' y ∧ Copies M (otherCounter c) t t' ∧ St M n t')

/-- `StepAxiom M i ins` says that every time at address `i` has a successor time that carries the
configuration after the instruction `ins`. -/
def StepAxiom (i : ℕ) (ins : Instr) : Prop :=
  ∀ t, St M i t → ∃ t', IsSucc M t t' ∧ Executes M ins t t'

/-- `OrderAxioms M` says that `Lt` is a strict linear order on `M`. -/
def OrderAxioms : Prop :=
  (∀ x, ¬ Lt M x x) ∧ (∀ x y z, Lt M x y → Lt M y z → Lt M x z) ∧
    ∀ x y, Lt M x y ∨ x = y ∨ Lt M y x

/-- `InitAxiom M` says that at the least time, the machine is at address 0 and both counters hold
the least element. -/
def InitAxiom : Prop := ∃ t, IsFirst M t ∧ St M 0 t ∧ Cnt M .fst t t ∧ Cnt M .snd t t

/-! ### Realizing the formulas -/

variable {M}

section Realize

variable {n : ℕ} {v : Empty → M} {xs : Fin n → M}

/-- `ltF x y` holds iff `Lt M (xs x) (xs y)`. -/
@[simp] theorem realize_ltF (x y : Fin n) : (ltF x y).Realize v xs ↔ Lt M (xs x) (xs y) :=
  realize_rel₂

/-- `cntF c t x` holds iff `Cnt M c (xs t) (xs x)`. -/
@[simp] theorem realize_cntF (c : Counter) (t x : Fin n) :
    (cntF c t x).Realize v xs ↔ Cnt M c (xs t) (xs x) :=
  realize_rel₂

/-- `stF i t` holds iff `St M i (xs t)`. -/
@[simp] theorem realize_stF (i : ℕ) (t : Fin n) : (stF i t).Realize v xs ↔ St M i (xs t) :=
  realize_rel₁

/-- `firstF x` holds iff `IsFirst M (xs x)`. -/
@[simp] theorem realize_firstF (x : Fin n) : (firstF x).Realize v xs ↔ IsFirst M (xs x) := by
  simp only [firstF, realize_all, realize_not, realize_ltF, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-- `succF x y` holds iff `IsSucc M (xs x) (xs y)`. -/
@[simp] theorem realize_succF (x y : Fin n) :
    (succF x y).Realize v xs ↔ IsSucc M (xs x) (xs y) := by
  simp only [succF, realize_inf, realize_all, realize_not, realize_ltF, Fin.snoc_last,
    Fin.snoc_castSucc]
  rfl

/-- `copyF c t t'` holds iff `Copies M c (xs t) (xs t')`. -/
@[simp] theorem realize_copyF (c : Counter) (t t' : Fin n) :
    (copyF c t t').Realize v xs ↔ Copies M c (xs t) (xs t') := by
  simp only [copyF, realize_all, realize_imp, realize_cntF, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-- `bodyF ins` holds iff `Executes M ins (xs 0) (xs 1)`. -/
theorem realize_bodyF (ins : Instr) {xs : Fin 2 → M} :
    (bodyF ins).Realize v xs ↔ Executes M ins (xs 0) (xs 1) := by
  cases ins with
  | inc c n =>
    simp only [bodyF, Executes, realize_all, realize_imp, realize_ex, realize_inf, realize_cntF,
      realize_succF, realize_copyF, realize_stF]
    rfl
  | dec c n z =>
    simp only [bodyF, Executes, realize_all, realize_imp, realize_ex, realize_inf, realize_not,
      realize_cntF, realize_succF, realize_copyF, realize_stF, realize_firstF]
    rfl

end Realize

/-- `M ⊨ orderAx` iff `Lt` is a strict linear order on `M`. -/
theorem realize_orderAx : M ⊨ orderAx ↔ OrderAxioms M := by
  simp only [orderAx, Sentence.realize_inf, Relations.realize_irreflexive,
    Relations.realize_transitive, trichotomyAx, OrderAxioms]
  refine and_congr ⟨fun h => h.irrefl, fun h => ⟨h⟩⟩ (and_congr ⟨fun h => h.trans, fun h => ⟨h⟩⟩ ?_)
  simp only [Sentence.Realize, Formula.Realize, realize_all, realize_sup, realize_ltF,
    realize_bdEqual]
  rfl

/-- `M ⊨ initAx` iff `InitAxiom M`. -/
theorem realize_initAx : M ⊨ initAx ↔ InitAxiom M := by
  simp only [initAx, Sentence.Realize, Formula.Realize, realize_ex, realize_inf, realize_firstF,
    realize_stF, realize_cntF]
  rfl

/-- `M ⊨ stepAx i ins` iff `StepAxiom M i ins`. -/
theorem realize_stepAx (i : ℕ) (ins : Instr) : M ⊨ stepAx i ins ↔ StepAxiom M i ins := by
  simp only [stepAx, Sentence.Realize, Formula.Realize, realize_all, realize_imp, realize_ex,
    realize_inf, realize_stF, realize_succF, realize_bodyF]
  rfl

/-- `M ⊨ stepAxioms p i` iff every instruction of `p` satisfies its step axiom, the first one at
address `i`. -/
theorem realize_stepAxioms (p : List Instr) (i : ℕ) :
    M ⊨ stepAxioms p i ↔ ∀ k (h : k < p.length), StepAxiom M (i + k) p[k] := by
  induction p generalizing i with
  | nil => simp [stepAxioms]
  | cons ins p ih =>
    simp only [stepAxioms, Sentence.realize_inf, realize_stepAx, ih, List.length_cons]
    constructor
    · rintro ⟨h0, hs⟩ (_ | k) hk
      · simpa using h0
      · rw [show i + (k + 1) = i + 1 + k by omega]
        exact hs k (by simpa using hk)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
      rw [show i + 1 + k = i + (k + 1) by omega]
      exact h (k + 1) (by simpa using hk)

/-- **The meaning of `machineSentence p`.** `M ⊨ machineSentence p` iff `Lt` is a strict linear
order, the initial axiom holds, and the instruction at every address `i` of `p` satisfies its step
axiom. -/
theorem realize_machineSentence (p : List Instr) :
    M ⊨ machineSentence p ↔
      OrderAxioms M ∧ InitAxiom M ∧ ∀ i (h : i < p.length), StepAxiom M i p[i] := by
  simp only [machineSentence, Sentence.realize_inf, realize_orderAx, realize_initAx,
    realize_stepAxioms, Nat.zero_add]

end DiagonaLean.FinValid.Reduction

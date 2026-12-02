/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.CM2ToFinSat.Sentence

@[expose] public section

/-! # A halting run gives a finite model

`runAt p j` is the configuration of the two-counter machine `p` after `j` steps from address 0
with both counters zero; once the machine halts it stays where it is. The machine halts iff some
`runAt p k` is at an address outside the program (`halts_iff_runAt`).

If `runAt p k` is halted, the structure `RunModel p k` on `Fin (k + 1)` is a model of
`machineSentence p` (`runModel_realize`): the order is the order of `Fin (k + 1)`, the time `t`
is at the address of `runAt p t`, and its counters hold the values of `runAt p t`. The counters
never exceed the number of steps (`value_runAt_le`), so `k + 1` elements suffice.

## Main definitions

* `runAt`: the configuration of a machine after `j` steps.
* `RunModel`: the model of `machineSentence p` built from a halting run.

## Main statements

* `halts_iff_runAt`: a machine halts iff some `runAt p k` is halted.
* `finitelySatisfiable_of_halts`: if `p` halts, `machineSentence p` is finitely satisfiable.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.CM2

/-! ### Runs of a two-counter machine -/

/-- `runAt p j` is the configuration of `p` after `j` steps from address 0 with both counters
zero. A halted machine stays in its configuration. -/
def runAt (p : List Instr) (j : ℕ) : Config := (fun s => (step p s).getD s)^[j] ⟨0, 0, 0⟩

/-- `value s c` is the value of the counter `c` in the configuration `s`. -/
def value (s : Config) : Counter → ℕ
  | .fst => s.a
  | .snd => s.b

variable {p : List Instr}

/-- The run starts at address 0 with both counters zero. -/
theorem runAt_zero : runAt p 0 = ⟨0, 0, 0⟩ := rfl

/-- One more step of the run is one step of the machine, if there is one. -/
theorem runAt_succ (j : ℕ) : runAt p (j + 1) = (step p (runAt p j)).getD (runAt p j) :=
  Function.iterate_succ_apply' _ _ _

/-- At an address of the program, the next configuration executes the instruction there. -/
theorem runAt_succ_of_lt {j : ℕ} (h : (runAt p j).pc < p.length) :
    runAt p (j + 1) = execute (runAt p j) p[(runAt p j).pc] := by
  rw [runAt_succ, step, List.getElem?_eq_getElem h]
  rfl

/-- The machine `p` halts iff the run reaches an address outside the program. -/
theorem halts_iff_runAt :
    CM2.DecisionProblem p ↔ ∃ k, p.length ≤ (runAt p k).pc := by
  constructor
  · rintro ⟨t, h, hl⟩
    obtain ⟨j, rfl⟩ : ∃ j, runAt p j = t := by
      clear hl
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hst ih =>
        obtain ⟨j, rfl⟩ := ih
        exact ⟨j + 1, by rw [runAt_succ, hst]; rfl⟩
    exact ⟨j, hl⟩
  · rintro ⟨k, hk⟩
    have reach : ∀ j, Relation.ReflTransGen (fun x y => step p x = some y) ⟨0, 0, 0⟩
        (runAt p j) := by
      intro j
      induction j with
      | zero => exact .refl
      | succ j ih =>
        rw [runAt_succ]
        cases hs : step p (runAt p j) with
        | none => exact ih
        | some u => exact ih.tail hs
    exact ⟨runAt p k, reach k, hk⟩

/-- `inc c n` goes to `n`, increments `c` and keeps the other counter. -/
theorem execute_inc (s : Config) (c : Counter) (n : ℕ) :
    (execute s (.inc c n)).pc = n ∧ value (execute s (.inc c n)) c = value s c + 1 ∧
      value (execute s (.inc c n)) (otherCounter c) = value s (otherCounter c) := by
  cases c <;> simp [execute, value, otherCounter]

/-- `dec c n z` on a zero counter goes to `z` and keeps both counters. -/
theorem execute_dec_zero (s : Config) (c : Counter) (n z : ℕ) (h : value s c = 0) :
    (execute s (.dec c n z)).pc = z ∧ value (execute s (.dec c n z)) c = value s c ∧
      value (execute s (.dec c n z)) (otherCounter c) = value s (otherCounter c) := by
  cases c <;> simp_all [execute, value, otherCounter]

/-- `dec c n z` on a positive counter goes to `n`, decrements `c` and keeps the other counter. -/
theorem execute_dec_pos (s : Config) (c : Counter) (n z : ℕ) (h : value s c ≠ 0) :
    (execute s (.dec c n z)).pc = n ∧ value (execute s (.dec c n z)) c = value s c - 1 ∧
      value (execute s (.dec c n z)) (otherCounter c) = value s (otherCounter c) := by
  cases c <;> simp_all [execute, value, otherCounter]

/-- After `j` steps, no counter exceeds `j`. -/
theorem value_runAt_le (j : ℕ) (c : Counter) : value (runAt p j) c ≤ j := by
  induction j with
  | zero => cases c <;> rfl
  | succ j ih =>
    rw [runAt_succ]
    cases hs : step p (runAt p j) with
    | none => exact Nat.le_succ_of_le ih
    | some u =>
      simp only [step, Option.map_eq_some_iff] at hs
      obtain ⟨ins, -, rfl⟩ := hs
      cases ins <;> cases c <;> simp only [Option.getD_some, execute, value] <;>
        split_ifs <;> simp only [value] at ih ⊢ <;> omega

/-! ### The model of a halting run -/

/-- `RunModel p k` is `Fin (k + 1)`: the times `0, …, k` of the run of `p`, which serve also as
counter values. -/
def RunModel (_p : List Instr) (k : ℕ) : Type := Fin (k + 1)

variable {k : ℕ}

/-- `x.val` is the number that the element `x` of `RunModel p k` stands for. -/
def RunModel.val (x : RunModel p k) : ℕ := Fin.val (n := k + 1) x

/-- `RunModel.mk n h` is the element of `RunModel p k` that stands for `n`. -/
def RunModel.mk (n : ℕ) (h : n < k + 1) : RunModel p k := (⟨n, h⟩ : Fin (k + 1))

/-- The element `RunModel.mk n h` stands for `n`. -/
@[simp] theorem RunModel.val_mk (n : ℕ) (h : n < k + 1) : (RunModel.mk (p := p) n h).val = n :=
  rfl

/-- An element of `RunModel p k` stands for a number at most `k`. -/
theorem RunModel.val_lt (x : RunModel p k) : x.val < k + 1 := Fin.isLt (n := k + 1) x

/-- Two elements of `RunModel p k` that stand for the same number are equal. -/
theorem RunModel.ext {x y : RunModel p k} (h : x.val = y.val) : x = y := Fin.ext (n := k + 1) h

/-- `runRel p k n r xs` says whether the relation symbol of arity `n` and index `r` holds of `xs`
in `RunModel p k`. -/
def runRel (p : List Instr) (k : ℕ) : (n : ℕ) → ℕ → (Fin n → RunModel p k) → Prop
  | 1, i, xs => (runAt p (xs 0).val).pc = i
  | 2, 0, xs => (xs 0).val < (xs 1).val
  | 2, 1, xs => value (runAt p (xs 0).val) .fst = (xs 1).val
  | 2, 2, xs => value (runAt p (xs 0).val) .snd = (xs 1).val
  | _, _, _ => False

/-- `RunModel p k` interprets `<` as the order of `Fin (k + 1)`, `S_i t` as "`runAt p t` is at
address `i`", and the counters as the counters of `runAt p t`. Function symbols are constant. -/
instance : language.Structure (RunModel p k) where
  funMap _ _ := RunModel.mk 0 (Nat.succ_pos k)
  RelMap {n} r xs := runRel p k n r xs

/-- `RunModel p k` is finite. -/
instance : Finite (RunModel p k) := inferInstanceAs (Finite (Fin (k + 1)))

/-- `RunModel p k` is nonempty. -/
instance : Nonempty (RunModel p k) := inferInstanceAs (Nonempty (Fin (k + 1)))

/-- In `RunModel p k`, `<` is the order of the numbers. -/
theorem lt_runModel (x y : RunModel p k) : Lt (RunModel p k) x y ↔ x.val < y.val := Iff.rfl

/-- In `RunModel p k`, the counter `c` holds `x` at `t` iff it does in `runAt p t`. -/
theorem cnt_runModel (c : Counter) (t x : RunModel p k) :
    Cnt (RunModel p k) c t x ↔ value (runAt p t.val) c = x.val := by
  cases c <;> exact Iff.rfl

/-- In `RunModel p k`, `t` is at address `i` iff `runAt p t` is. -/
theorem st_runModel (i : ℕ) (t : RunModel p k) :
    St (RunModel p k) i t ↔ (runAt p t.val).pc = i := Iff.rfl

/-- In `RunModel p k`, the least element stands for `0`. -/
theorem isFirst_runModel (x : RunModel p k) : IsFirst (RunModel p k) x ↔ x.val = 0 := by
  simp only [IsFirst, lt_runModel]
  exact ⟨fun h => by_contra fun hx => h (RunModel.mk 0 (Nat.succ_pos k)) (by simp; omega),
    fun h y => by omega⟩

/-- In `RunModel p k`, `y` is the immediate successor of `x` iff `y` stands for `x + 1`. -/
theorem isSucc_runModel (x y : RunModel p k) :
    IsSucc (RunModel p k) x y ↔ y.val = x.val + 1 := by
  simp only [IsSucc, lt_runModel]
  refine ⟨fun ⟨h, h'⟩ => by_contra fun hne => ?_, fun h => ⟨by omega, fun z ⟨h1, h2⟩ => by omega⟩⟩
  have := y.val_lt
  exact h' (RunModel.mk (x.val + 1) (by omega)) ⟨by simp, by simp; omega⟩

/-- **A halted run is a model.** If `runAt p k` is at an address outside the program,
`RunModel p k` is a model of `machineSentence p`. -/
theorem runModel_realize (hk : p.length ≤ (runAt p k).pc) :
    RunModel p k ⊨ machineSentence p := by
  rw [realize_machineSentence]
  refine ⟨⟨fun x => ?_, fun x y z => ?_, fun x y => ?_⟩, ?_, ?_⟩
  · simp only [lt_runModel]
    omega
  · simp only [lt_runModel]
    omega
  · simp only [lt_runModel]
    rcases Nat.lt_trichotomy x.val y.val with h | h | h
    · exact .inl h
    · exact .inr (.inl (RunModel.ext h))
    · exact .inr (.inr h)
  · exact ⟨RunModel.mk 0 (Nat.succ_pos k), (isFirst_runModel _).2 rfl, rfl, rfl, rfl⟩
  · intro i hi t ht
    rw [st_runModel] at ht
    have htk : t.val < k := by
      by_contra h
      have : t.val = k := by have := t.val_lt; omega
      rw [this] at ht
      omega
    have hrun := runAt_succ_of_lt (p := p) (j := t.val) (by omega)
    simp only [ht] at hrun
    refine ⟨RunModel.mk (t.val + 1) (by omega), (isSucc_runModel _ _).2 rfl, ?_⟩
    generalize p[i] = ins at hrun
    have hbound := fun c => value_runAt_le (p := p) t.val c
    cases ins with
    | inc c n =>
      obtain ⟨hpc, hc, ho⟩ := execute_inc (runAt p t.val) c n
      intro x hx
      rw [cnt_runModel] at hx
      have := hbound c
      refine ⟨RunModel.mk (x.val + 1) (by omega), (isSucc_runModel _ _).2 rfl, ?_,
        fun z hz => ?_, ?_⟩
      · rw [cnt_runModel]
        simp only [RunModel.val_mk, hrun, hc, hx]
      · rw [cnt_runModel] at hz ⊢
        simp only [RunModel.val_mk, hrun, ho, hz]
      · rw [st_runModel]
        simp only [RunModel.val_mk, hrun, hpc]
    | dec c n z =>
      intro x hx
      rw [cnt_runModel] at hx
      refine ⟨fun hl => ?_, fun hl => ?_⟩
      · rw [isFirst_runModel] at hl
        obtain ⟨hpc, hc, ho⟩ := execute_dec_zero (runAt p t.val) c n z (by omega)
        refine ⟨?_, fun w hw => ?_, ?_⟩
        · rw [cnt_runModel]
          simp only [RunModel.val_mk, hrun, hc, hx]
        · rw [cnt_runModel] at hw ⊢
          simp only [RunModel.val_mk, hrun, ho, hw]
        · rw [st_runModel]
          simp only [RunModel.val_mk, hrun, hpc]
      · rw [isFirst_runModel] at hl
        obtain ⟨hpc, hc, ho⟩ := execute_dec_pos (runAt p t.val) c n z (by omega)
        have := x.val_lt
        refine ⟨RunModel.mk (x.val - 1) (by omega), (isSucc_runModel _ _).2 (by simp; omega),
          ?_, fun w hw => ?_, ?_⟩
        · rw [cnt_runModel]
          simp only [RunModel.val_mk, hrun, hc, hx]
        · rw [cnt_runModel] at hw ⊢
          simp only [RunModel.val_mk, hrun, ho, hw]
        · rw [st_runModel]
          simp only [RunModel.val_mk, hrun, hpc]

/-- **Halting gives a finite model.** If `p` halts from address 0 with both counters zero,
`machineSentence p` is finitely satisfiable. -/
theorem finitelySatisfiable_of_halts (h : CM2.DecisionProblem p) :
    FinitelySatisfiable (machineSentence p) := by
  obtain ⟨k, hk⟩ := halts_iff_runAt.1 h
  exact ⟨RunModel p k, inferInstance, inferInstance, inferInstance, runModel_realize hk⟩

end DiagonaLean.FinValid.Reduction

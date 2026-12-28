/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.PrimrecRec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Rules for primitive recursion

The theorems that the tactic `primrec_auto` (`PrimrecAuto.lean`) applies. They take the equations of
a function as hypotheses, like those of `PrimrecRec.lean`.

## Main statements

* `of_option_eqns`, `of_sum_eqns`, `of_bool_eqns`, `of_prod_eqns`: definition by cases on a core
  type.
* `primrec₂_of_nat_branch_eqns`: recursion on `ℕ` with several calls at changed parameters.
* `primrec_of_measure`: recursion that decreases a primitive recursive measure, where the arguments
  of the calls do not depend on the values of other calls.
* `primrec₂_of_nat_nested_eqns`: **Péter's theorem**, nested recursion with a number of calls
  bounded independently of the parameter. The right side is a dialogue: from the answers so far it
  asks for the value at another parameter (`inl b`), or returns (`inr v`). A stack machine evaluates
  it in a number of steps that depends on the level alone.
* `primrec_of_measure_nested`: nested recursion that decreases a measure.
* `of_elems`: definition by cases on a finite type, element by element.
* `of_inhabited`, `of_inhabited₁`: the values may be assumed inhabited.
* `dite_option`, `dite_lit`: partial functions under their condition, and literal patterns, as
  functions that `fun_prop` reads.
* `prim_sizeOf_list`, …: the size of a term, for recursions on inductive types.
-/

namespace DiagonaLean.Foundations.Computability.Auto

variable {α β γ σ T : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
  [Primcodable T]

/-- Definition by cases on an option. -/
theorem of_option_eqns {f : α → Option β → σ} (z : α → σ) (s : α → β → σ)
    (h0 : ∀ a, f a none = z a) (hs : ∀ a b, f a (some b) = s a b) (hz : Primrec z)
    (hsp : Primrec fun p : α × β => s p.1 p.2) : Primrec₂ f :=
  (Primrec.option_casesOn (o := fun p : α × Option β => p.2) (f := fun p => z p.1)
    (g := fun p b => s p.1 b) Primrec.snd (hz.comp Primrec.fst)
    (hsp.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).of_eq
    fun p => by rcases p with ⟨a, _ | b⟩ <;> simp [h0, hs]

/-- Definition by cases on a sum. -/
theorem of_sum_eqns {f : α → β ⊕ γ → σ} (l : α → β → σ) (r : α → γ → σ)
    (hl : ∀ a b, f a (.inl b) = l a b) (hr : ∀ a c, f a (.inr c) = r a c)
    (hlp : Primrec fun p : α × β => l p.1 p.2) (hrp : Primrec fun p : α × γ => r p.1 p.2) :
    Primrec₂ f :=
  (Primrec.sumCasesOn (f := fun p : α × (β ⊕ γ) => p.2) (g := fun p b => l p.1 b)
    (h := fun p c => r p.1 c) Primrec.snd
    (hlp.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    (hrp.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).of_eq
    fun p => by rcases p with ⟨a, b | c⟩ <;> simp [hl, hr]

/-- Definition by cases on a Boolean. -/
theorem of_bool_eqns {f : α → Bool → σ} (u v : α → σ) (hu : ∀ a, f a false = u a)
    (hv : ∀ a, f a true = v a) (hup : Primrec u) (hvp : Primrec v) : Primrec₂ f :=
  (Primrec.cond (c := fun p : α × Bool => p.2) (f := fun p => v p.1) (g := fun p => u p.1)
    Primrec.snd (hvp.comp Primrec.fst) (hup.comp Primrec.fst)).of_eq
    fun p => by rcases p with ⟨a, _ | _⟩ <;> simp [hu, hv]

/-- Definition by the components of a pair. -/
theorem of_prod_eqns {f : α → β × γ → σ} (s : α → β → γ → σ)
    (h : ∀ a b c, f a (b, c) = s a b c) (hs : Primrec fun p : α × β × γ => s p.1 p.2.1 p.2.2) :
    Primrec₂ f :=
  hs.of_eq fun p => (h p.1 p.2.1 p.2.2).symm

/-- The values may be assumed inhabited: otherwise the domain is empty. -/
theorem of_inhabited {f : α → T → σ} (h : Inhabited T → Inhabited σ → Primrec₂ f) : Primrec₂ f := by
  by_cases hn : Nonempty (α × T)
  · obtain ⟨a, t⟩ := hn
    exact h ⟨t⟩ ⟨f a t⟩
  · have : IsEmpty (α × T) := not_nonempty_iff.1 hn
    exact Primrec.dom_finite _

/-- `!=` is primitive recursive. -/
@[fun_prop] theorem prim_bne [DecidableEq β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x != g x := by
  unfold bne; fun_prop

omit [Primcodable σ] in
/-- A literal pattern in a compiled `match` is a comparison. -/
theorem dite_lit {τ : Type*} {d k : τ} [Decidable (d = k)] (m e : σ) :
    (dite (d = k) (Eq.ndrec_symm (motive := fun _ => σ) m) fun _ => e) =
      if d = k then m else e := by
  split
  · next h => subst h; rfl
  · rfl

/-! ### Recursion with changing parameters

`f a (n + 1) = s a n ((H a n).map (f · n))`: compute the parameters level by level downwards
(`level`), then the values level by level upwards (`values`). `primrec_of_measure` is the form for
a recursion that decreases a primitive recursive measure, which covers accumulators. -/

section Measure

variable {α σ : Type*}

/-- The parameters at depth `i` of a recursion of depth `n` started with `a`. -/
def level (H : α → ℕ → List α) (n : ℕ) (a : α) : ℕ → List α
  | 0 => [a]
  | i + 1 => (level H n a i).flatMap fun b => H b (n - 1 - i)

/-- One step up: each `b` takes the values of its own calls off the front of `rs`. -/
def combine (H : α → ℕ → List α) (s : α → ℕ → List σ → σ) (k : ℕ) (L : List α) (rs : List σ) :
    List σ :=
  (L.foldl (fun (st : List σ × List σ) b =>
    (st.1.drop (H b k).length, st.2 ++ [s b k (st.1.take (H b k).length)])) (rs, [])).2

/-- The values at the parameters of depth `n - k`. -/
def values (H : α → ℕ → List α) (z : α → σ) (s : α → ℕ → List σ → σ) (n : ℕ) (a : α) :
    ℕ → List σ
  | 0 => (level H n a n).map z
  | k + 1 => combine H s k (level H n a (n - k - 1)) (values H z s n a k)

/-- `combine` computes the values one level up. -/
theorem combine_eq {H : α → ℕ → List α} {s : α → ℕ → List σ → σ} {f : α → ℕ → σ}
    (hs : ∀ a n, f a (n + 1) = s a n ((H a n).map (f · n))) (k : ℕ) (L : List α) :
    combine H s k L ((L.flatMap (H · k)).map (f · k)) = L.map (f · (k + 1)) := by
  have key : ∀ (L : List α) (out : List σ),
      (L.foldl (fun (st : List σ × List σ) b =>
        (st.1.drop (H b k).length, st.2 ++ [s b k (st.1.take (H b k).length)]))
        ((L.flatMap (H · k)).map (f · k), out)).2 = out ++ L.map (f · (k + 1)) := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro out
      have hd : (((b :: L).flatMap (H · k)).map (f · k)).drop (H b k).length =
          (L.flatMap (H · k)).map (f · k) := by simp
      have ht : (((b :: L).flatMap (H · k)).map (f · k)).take (H b k).length =
          (H b k).map (f · k) := by simp
      rw [List.foldl_cons]
      simp only [hd, ht, ih, ← hs]
      simp
  simpa [combine] using key L []

/-- `values` computes the values at each level. -/
theorem values_eq {H : α → ℕ → List α} {z : α → σ} {s : α → ℕ → List σ → σ} {f : α → ℕ → σ}
    (h0 : ∀ a, f a 0 = z a) (hs : ∀ a n, f a (n + 1) = s a n ((H a n).map (f · n)))
    (n : ℕ) (a : α) : ∀ k ≤ n, values H z s n a k = (level H n a (n - k)).map (f · k)
  | 0, _ => by simp [values, h0]
  | k + 1, hk => by
    have e : n - k = (n - k - 1) + 1 := by omega
    have e' : n - 1 - (n - k - 1) = k := by omega
    rw [values, values_eq h0 hs n a k (by omega), e, level, e']
    exact combine_eq hs k _

/-- **Recursion on `ℕ` with several calls at changed parameters.** -/
theorem primrec₂_of_nat_branch_eqns [Primcodable α] [Primcodable σ] {f : α → ℕ → σ}
    (z : α → σ) (H : α → ℕ → List α) (s : α → ℕ → List σ → σ) (h0 : ∀ a, f a 0 = z a)
    (hs : ∀ a n, f a (n + 1) = s a n ((H a n).map (f · n))) (hz : Primrec z)
    (hH : Primrec fun p : α × ℕ => H p.1 p.2)
    (hsp : Primrec fun p : α × ℕ × List σ => s p.1 p.2.1 p.2.2) : Primrec₂ f := by
  have hl : Primrec fun p : (ℕ × α) × ℕ => level H p.1.1 p.1.2 p.2 :=
    primrec₂_of_nat_eqns (f := fun (q : ℕ × α) i => level H q.1 q.2 i) (fun q => [q.2])
      (fun q i r => r.flatMap fun b => H b (q.1 - 1 - i)) (fun _ => rfl) (fun _ _ => rfl)
      (by fun_prop) (by fun_prop)
  have hc : Primrec fun p : ℕ × List α × List σ => combine H s p.1 p.2.1 p.2.2 := by
    unfold combine; fun_prop
  have hv : Primrec fun p : (ℕ × α) × ℕ => values H z s p.1.1 p.1.2 p.2 :=
    primrec₂_of_nat_eqns (f := fun (q : ℕ × α) i => values H z s q.1 q.2 i)
      (fun q => (level H q.1 q.2 q.1).map z)
      (fun q k r => combine H s k (level H q.1 q.2 (q.1 - k - 1)) r) (fun _ => rfl)
      (fun _ _ => rfl)
      (prim_map (hl.comp (by fun_prop : Primrec fun q : ℕ × α => ((q.1, q.2), q.1)))
        (hz.comp Primrec.snd))
      (hc.comp (prim_pair (by fun_prop) (prim_pair
        (hl.comp (by fun_prop : Primrec fun p : (ℕ × α) × ℕ × List σ =>
          ((p.1.1, p.1.2), p.1.1 - p.2.1 - 1))) (by fun_prop))))
  have : Primrec fun p : α × ℕ => (values H z s p.2 p.1 p.2).head? :=
    Primrec.list_head?.comp (hv.comp (by fun_prop : Primrec fun p : α × ℕ => ((p.2, p.1), p.2)))
  refine Primrec.option_some_iff.1 (this.of_eq fun p => ?_)
  rw [values_eq h0 hs p.2 p.1 p.2 le_rfl]
  simp [level]

/-- **Recursion that decreases a measure.** `H a` lists the arguments of the recursive calls at
`a`, and `s a` combines their values. -/
theorem primrec_of_measure [Primcodable α] [Primcodable σ] {g : α → σ} (m : α → ℕ)
    (H : α → List α) (s : α → List σ → σ)
    (hg : ∀ a, g a = s a ((H a).map g)) (hm : ∀ a, ∀ b ∈ H a, m b < m a) (hmp : Primrec m)
    (hH : Primrec H) (hsp : Primrec fun p : α × List σ => s p.1 p.2) : Primrec g := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
  · exact Primrec.dom_finite _
  -- `g` with fuel
  let F : α → ℕ → σ := fun a n =>
    Nat.rec (motive := fun _ => α → σ) (fun _ => g a₀) (fun _ r a => s a ((H a).map r)) n a
  have hF : Primrec₂ F :=
    primrec₂_of_nat_branch_eqns (fun _ => g a₀) (fun a _ => H a) (fun a _ => s a)
      (fun _ => rfl) (fun _ _ => rfl) (by fun_prop) (by fun_prop) (by fun_prop)
  have key : ∀ n a, m a < n → F a n = g a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a h
      rw [hg a]
      change s a ((H a).map (F · n)) = _
      congr 1
      exact List.map_congr_left fun b hb => ih b (by have := hm a b hb; omega)
  exact (hF.comp Primrec.id (Primrec.succ.comp hmp)).of_eq fun a => key _ a (Nat.lt_succ_self _)

/-- The values may be assumed inhabited, for a function of one argument. -/
theorem of_inhabited₁ [Primcodable α] [Primcodable σ] {g : α → σ}
    (h : Inhabited σ → Primrec g) : Primrec g := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a⟩⟩
  · exact Primrec.dom_finite _
  · exact h ⟨g a⟩

end Measure

/-! ### Nested recursion -/

/-- Definition by cases on a sum, for `fun_prop`. -/
@[fun_prop] theorem prim_sumElim {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ → σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) (hh : Primrec fun p : α × γ => h p.1 p.2) :
    Primrec fun x => (f x).elim (g x) (h x) :=
  (Primrec.sumCasesOn hf hg.to₂ hh.to₂).of_eq fun x => by cases f x <;> rfl

section Nested

variable {α σ : Type*}

/-- The result of the dialogue `q` with answers from `F`, after the answers `as`, if it returns
within `k` rounds. -/
def talk (q : List σ → α ⊕ σ) (F : α → σ) : ℕ → List σ → Option σ
  | 0, _ => none
  | k + 1, as => match q as with
    | .inr v => some v
    | .inl b => talk q F k (as ++ [F b])

/-- A step of the stack machine: a frame is a call `(a, n)` with the answers it has so far, and the
second component is a value just returned. -/
def step (z : α → σ) (s : α → ℕ → List σ → α ⊕ σ) :
    List (α × ℕ × List σ) × Option σ → List (α × ℕ × List σ) × Option σ
  | ([], r) => ([], r)
  | ((a, n, as) :: t, some v) => ((a, n, as ++ [v]) :: t, none)
  | ((a, 0, _) :: t, none) => (t, some (z a))
  | ((a, n + 1, as) :: t, none) => match s a n as with
    | .inr v => (t, some v)
    | .inl b => ((b, n, []) :: (a, n + 1, as) :: t, none)

/-- A bound on the steps for a call at level `n`, if level `n + 1` asks fewer than `c n` times. -/
def bound (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => c n * (bound c n + 2)

/-- The stack machine evaluates a call in a number of steps that depends on its level alone. -/
theorem steps_eval {z : α → σ} {s : α → ℕ → List σ → α ⊕ σ} {f : α → ℕ → σ} {c : ℕ → ℕ}
    (h0 : ∀ a, f a 0 = z a) (hs : ∀ a n, talk (s a n) (f · n) (c n) [] = some (f a (n + 1)))
    (n : ℕ) : ∀ a t,
      ∃ m ≤ bound c n, (step z s)^[m] ((a, n, []) :: t, none) = (t, some (f a n)) := by
  induction n with
  | zero => exact fun a t => ⟨1, le_rfl, by simp [step, h0]⟩
  | succ n ih =>
    intro a t
    have key : ∀ k as v, talk (s a n) (f · n) k as = some v →
        ∃ m ≤ k * (bound c n + 2), (step z s)^[m] ((a, n + 1, as) :: t, none) = (t, some v) := by
      intro k
      induction k with
      | zero => intro as v h; simp [talk] at h
      | succ k ihk =>
        intro as v h
        have e : (k + 1) * (bound c n + 2) = k * (bound c n + 2) + bound c n + 2 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [talk] at h
        cases hq : s a n as with
        | inr w =>
          rw [hq] at h
          obtain rfl : w = v := by simpa using h
          exact ⟨1, by omega, by simp [step, hq]⟩
        | inl b =>
          rw [hq] at h
          obtain ⟨m₁, hm₁, e₁⟩ := ih b ((a, n + 1, as) :: t)
          obtain ⟨m₂, hm₂, e₂⟩ := ihk _ _ h
          refine ⟨m₂ + (1 + (m₁ + 1)), by omega, ?_⟩
          rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
          have s₁ : (step z s)^[1] ((a, n + 1, as) :: t, none) =
              ((b, n, []) :: (a, n + 1, as) :: t, none) := by simp [step, hq]
          rw [s₁, e₁]
          exact e₂
    exact key _ _ _ (hs a n)

variable [Primcodable α] [Primcodable σ]

/-- A step of the stack machine is primitive recursive. -/
theorem step_primrec {z : α → σ} {s : α → ℕ → List σ → α ⊕ σ} (hz : Primrec z)
    (hsp : Primrec fun p : α × ℕ × List σ => s p.1 p.2.1 p.2.2) : Primrec (step z s) := by
  have h : Primrec fun x : List (α × ℕ × List σ) × Option σ =>
      x.1.head?.elim ([], x.2) fun fr => x.2.elim
        (if fr.2.1 = 0 then (x.1.tail, some (z fr.1)) else
          (s fr.1 (fr.2.1 - 1) fr.2.2).elim
            (fun b => ((b, fr.2.1 - 1, []) :: x.1, none)) (fun v => (x.1.tail, some v)))
        (fun v => ((fr.1, fr.2.1, fr.2.2 ++ [v]) :: x.1.tail, none)) := by fun_prop
  refine h.of_eq fun x => ?_
  rcases x with ⟨_ | ⟨⟨a, _ | n, as⟩, t⟩, _ | v⟩
  case cons.succ.none => simp only [step]; cases hs : s a n as <;> simp [hs]
  all_goals simp [step]

/-- The bound is primitive recursive. -/
theorem bound_primrec {c : ℕ → ℕ} (hc : Primrec c) : Primrec (bound c) :=
  primrec_of_nat_eqns 1 (fun n r => c n * (r + 2)) rfl (fun _ => rfl) (by fun_prop)

/-- **Péter's theorem**: nested recursion, where the right side at level `n + 1` uses the values at
level `n` only, in fewer than `c n` calls whatever the parameter. -/
theorem primrec₂_of_nat_nested_eqns {f : α → ℕ → σ} (z : α → σ) (s : α → ℕ → List σ → α ⊕ σ)
    (c : ℕ → ℕ) (h0 : ∀ a, f a 0 = z a)
    (hs : ∀ a n, talk (s a n) (f · n) (c n) [] = some (f a (n + 1))) (hz : Primrec z)
    (hsp : Primrec fun p : α × ℕ × List σ => s p.1 p.2.1 p.2.2) (hc : Primrec c) : Primrec₂ f := by
  have hstep := step_primrec hz hsp
  have hb := bound_primrec hc
  have hrun : Primrec fun p : α × ℕ =>
      ((step z s)^[bound c p.2] ([(p.1, p.2, [])], none)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate (hb.comp Primrec.snd) (by fun_prop)
      (hstep.comp Primrec.snd).to₂)
  refine Primrec.option_some_iff.1 (hrun.of_eq fun p => ?_)
  obtain ⟨m, hm, e⟩ := steps_eval h0 hs p.2 p.1 []
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  rw [hd, Nat.add_comm, Function.iterate_add_apply, e,
    Function.iterate_fixed (by rfl : step z s ([], some (f p.1 p.2)) = _)]

/-! ### With a measure -/

/-- `talk`, returning only if every question `b` has `m b < M`. -/
def talkBelow (m : α → ℕ) (M : ℕ) (q : List σ → α ⊕ σ) (F : α → σ) : ℕ → List σ → Option σ
  | 0, _ => none
  | k + 1, as => match q as with
    | .inr v => some v
    | .inl b => if m b < M then talkBelow m M q F k (as ++ [F b]) else none

/-- **Nested recursion that decreases a measure**, in fewer than `c` calls at each argument. -/
theorem primrec_of_measure_nested {g : α → σ} (m : α → ℕ) (s : α → List σ → α ⊕ σ) (c : ℕ)
    (hg : ∀ a, talkBelow m (m a) (s a) g c [] = some (g a)) (hmp : Primrec m)
    (hsp : Primrec fun p : α × List σ => s p.1 p.2) : Primrec g := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
  · exact Primrec.dom_finite _
  -- the dialogue, cut off after `c` answers, so that it returns whatever the answers are
  let s' : α → List σ → α ⊕ σ := fun a as => if c ≤ as.length then .inr (g a₀) else s a as
  have total : ∀ (F : α → σ) a k (as : List σ), as.length ≤ c → c < as.length + k →
      (talk (s' a) F k as).isSome := by
    intro F a k
    induction k with
    | zero => intro as h h'; omega
    | succ k ih =>
      intro as h h'
      rw [talk]
      cases hq : s' a as with
      | inr v => rfl
      | inl b =>
        have hlt : ¬ c ≤ as.length := fun hc => by simp [s', hc] at hq
        exact ih _ (by simp; omega) (by simp; omega)
  let F : α → ℕ → σ := fun a n => Nat.rec (motive := fun _ => α → σ) (fun _ => g a₀)
    (fun _ r a => (talk (s' a) r (c + 1) []).getD (g a₀)) n a
  have hF : Primrec₂ F := by
    refine primrec₂_of_nat_nested_eqns (fun _ => g a₀) (fun a _ => s' a) (fun _ => c + 1)
      (fun _ => rfl) (fun a n => ?_) (by fun_prop) ?_ (by fun_prop)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (total (F · n) a (c + 1) [] (by simp) (by simp))
      rw [hv]
      change _ = some ((talk (s' a) (F · n) (c + 1) []).getD (g a₀))
      rw [hv]; rfl
    · change Primrec fun p : α × ℕ × List σ =>
        if c ≤ p.2.2.length then Sum.inr (g a₀) else s p.1 p.2.2
      fun_prop
  have key : ∀ n a, m a < n → F a n = g a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a ha
      have agree : ∀ k as v, as.length + k ≤ c → talkBelow m (m a) (s a) g k as = some v →
          talk (s' a) (F · n) (k + 1) as = some v := by
        intro k
        induction k with
        | zero => intro as v _ h; simp [talkBelow] at h
        | succ k ihk =>
          intro as v hk h
          have e : s' a as = s a as := by
            simp [s', show ¬ c ≤ as.length by omega]
          rw [talk, e]
          rw [talkBelow] at h
          cases hq : s a as with
          | inr w => rw [hq] at h; exact h
          | inl b =>
            rw [hq] at h
            by_cases hb : m b < m a
            · simp only [hb, ↓reduceIte] at h
              simp only [ih b (by omega)]
              exact ihk _ _ (by simp; omega) h
            · simp [hb] at h
      change (talk (s' a) (F · n) (c + 1) []).getD (g a₀) = g a
      rw [agree c [] _ (by simp) (hg a)]
      rfl
  exact (hF.comp Primrec.id (Primrec.succ.comp hmp)).of_eq fun a => key _ a (Nat.lt_succ_self _)

end Nested

/-! ### Reading equations -/

section Equations

variable {α β σ τ : Type*}

/-- A property of both summands. -/
theorem forall_sum {P : α ⊕ β → Prop} (h₁ : ∀ a, P (.inl a)) (h₂ : ∀ b, P (.inr b)) : ∀ p, P p :=
  fun p => Sum.rec h₁ h₂ p

/-- The entries of `l`, each with its part of the list of values `rs`: the values of the calls
`h a` that the entry `a` makes. -/
def withVals (h : α → List τ) (l : List α) (rs : List σ) : List (α × List σ) :=
  (l.foldl (fun (st : List σ × List (α × List σ)) a =>
    (st.1.drop (h a).length, st.2 ++ [(a, st.1.take (h a).length)])) (rs, [])).2

/-- Each entry gets the values of its own calls. -/
theorem withVals_append (h : α → List τ) (g : τ → σ) (l : List α) (t : List σ) :
    withVals h l ((l.flatMap h).map g ++ t) = l.map fun a => (a, (h a).map g) := by
  have key : ∀ (l : List α) (out : List (α × List σ)),
      (l.foldl (fun (st : List σ × List (α × List σ)) a =>
        (st.1.drop (h a).length, st.2 ++ [(a, st.1.take (h a).length)]))
        ((l.flatMap h).map g ++ t, out)).2 = out ++ l.map fun a => (a, (h a).map g) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro out
      have hd : (((a :: l).flatMap h).map g ++ t).drop (h a).length =
          (l.flatMap h).map g ++ t := by simp
      have ht : (((a :: l).flatMap h).map g ++ t).take (h a).length = (h a).map g := by simp
      rw [List.foldl_cons]
      simp only [hd, ht, ih]
      simp
  simpa [withVals] using key l []

/-- `withVals_append` without further values. -/
theorem withVals_self (h : α → List τ) (g : τ → σ) (l : List α) :
    withVals h l ((l.flatMap h).map g) = l.map fun a => (a, (h a).map g) := by
  simpa using withVals_append h g l []

/-- The values of the calls after `A`. -/
theorem drop_length_map_append (g : τ → σ) (A : List τ) (t : List σ) :
    (A.map g ++ t).drop A.length = t := by
  simp

/-- `withVals` for an option. -/
def optVals (h : α → List τ) (o : Option α) (rs : List σ) : Option (α × List σ) :=
  o.map fun a => (a, rs.take (h a).length)

/-- The value of an option gets the values of its own calls. -/
theorem optVals_append (h : α → List τ) (g : τ → σ) (o : Option α) (t : List σ) :
    optVals h o ((o.toList.flatMap h).map g ++ t) = o.map fun a => (a, (h a).map g) := by
  cases o <;> simp [optVals]

/-- `optVals_append` without further values. -/
theorem optVals_self (h : α → List τ) (g : τ → σ) (o : Option α) :
    optVals h o ((o.toList.flatMap h).map g) = o.map fun a => (a, (h a).map g) := by
  simpa using optVals_append h g o []

/-- The value of an option is smaller than the option. -/
theorem sizeOf_lt_of_eq_some [SizeOf α] {o : Option α} {a : α} (h : o = some a) :
    sizeOf a < sizeOf o := by
  subst h; simp

/-- A partial function `get`, defined when `c` holds, through an option that holds its value. -/
theorem dite_option {c : Prop} [Decidable c] {o : c → Option α} {get : c → α} (F : c → α → σ)
    (e : σ) (ho : ∀ h, o h = some (get h)) :
    (if h : c then F h (get h) else e) = if h : c then (o h).elim e (F h) else e := by
  split
  · next h => rw [ho h]; rfl
  · rfl

/-- The number of steps of a range, for loops. -/
theorem range_size_eq (r : Std.Legacy.Range) :
    r.size = (r.stop - r.start + r.step - 1) / r.step := rfl

/-- A choice that returns `none` unless `c` holds, when it does. -/
theorem ite_none_eq {c : Prop} [Decidable c] {x y : Option α} (hc : c) (h : x = y) :
    (if c then x else none) = y := by
  simp [hc, h]

/-- A sum over `Finset.range` as the sum of a list. -/
theorem sum_range_eq_sum [AddCommMonoid σ] (n : ℕ) (f : ℕ → σ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  simp [Finset.sum, Finset.range, Multiset.range]

/-! #### Proofs of the equations of a recursion

`primrec_auto` reads the recursive calls of a term `e` into a list `c` and replaces each call by a
lookup in a list `rs` of values from position `off` on, giving `e'`. It proves `e' = e` whenever the
values from `off` on start with those of the calls: `rs.drop off = c.map G ++ t`. The lemmas below
are the steps of that proof, one for each way of reading the calls. -/

/-- A call: its value is at position `off`. -/
theorem read_getD {G : τ → σ} {rs : List σ} {off : ℕ} {a : τ} {t : List σ} (d : σ)
    (h : rs.drop off = [a].map G ++ t) : rs.getD off d = G a := by
  have h' : (rs.drop off).getD 0 d = G a := by rw [h]; rfl
  simpa using h'

/-- The calls of `A ++ B`: those of `A` first. -/
theorem read_left {G : τ → σ} {rs : List σ} {off : ℕ} {A B : List τ} {t : List σ}
    (h : rs.drop off = (A ++ B).map G ++ t) : rs.drop off = A.map G ++ (B.map G ++ t) := by
  simpa using h

/-- After the calls `A`, of known length, come the others. -/
theorem read_right_lit {G : τ → σ} {rs : List σ} {off : ℕ} {A : List τ} {u : List σ}
    (h : rs.drop off = A.map G ++ u) : rs.drop (off + A.length) = u := by
  rw [← List.drop_drop, h]; simp

/-- After the calls `A` come the others. -/
theorem read_right_dyn {G : τ → σ} {rs : List σ} {off : ℕ} {A : List τ} {u : List σ}
    (h : rs.drop off = A.map G ++ u) : ((rs.drop off).drop A.length).drop 0 = u := by
  rw [h]; simp

/-- A choice whose condition makes no call: each branch reads its own calls. -/
theorem read_dite {G : τ → σ} {rs : List σ} {off : ℕ} {t : List σ} {c : Prop} [Decidable c]
    {L₁ : c → List τ} {L₂ : ¬c → List τ} {x x' : c → β} {y y' : ¬c → β}
    (h : rs.drop off = (dite c L₁ L₂).map G ++ t)
    (h₁ : ∀ hc : c, rs.drop off = (L₁ hc).map G ++ t → x' hc = x hc)
    (h₂ : ∀ hc : ¬c, rs.drop off = (L₂ hc).map G ++ t → y' hc = y hc) :
    dite c x' y' = dite c x y := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h ⊢; exact h₁ hc h
  · simp only [hc, ↓reduceDIte] at h ⊢; exact h₂ hc h

/-- The entries of a list with the values of their calls. -/
theorem read_withVals {G : τ → σ} {rs : List σ} {off : ℕ} {t : List σ} (h' : α → List τ)
    (l : List α) (h : rs.drop off = (l.flatMap h').map G ++ t) :
    withVals h' l (rs.drop off) = l.map fun a => (a, (h' a).map G) := by
  rw [h]; exact withVals_append h' G l t

/-- The value of an option with the values of its calls. -/
theorem read_optVals {G : τ → σ} {rs : List σ} {off : ℕ} {t : List σ} (h' : α → List τ)
    (o : Option α) (h : rs.drop off = (o.toList.flatMap h').map G ++ t) :
    optVals h' o (rs.drop off) = o.map fun a => (a, (h' a).map G) := by
  rw [h]; exact optVals_append h' G o t

/-! The operations on lists and options, applied to the entries paired with their values. In each,
`f'` applied to the pair `g a` is `f` applied to `a`. -/

theorem read_map {γ : Type*} (f : α → β) (f' : γ → β) (g : α → γ) (l : List α)
    (hf : ∀ a, f' (g a) = f a) : (l.map g).map f' = l.map f := by
  simp [Function.comp_def, hf]

theorem read_flatMap {γ : Type*} (f : α → List β) (f' : γ → List β) (g : α → γ) (l : List α)
    (hf : ∀ a, f' (g a) = f a) : (l.map g).flatMap f' = l.flatMap f := by
  simp [List.flatMap_map, hf]

theorem read_filterMap {γ : Type*} (f : α → Option β) (f' : γ → Option β) (g : α → γ)
    (l : List α) (hf : ∀ a, f' (g a) = f a) : (l.map g).filterMap f' = l.filterMap f := by
  simp [List.filterMap_map, hf]

theorem read_foldr {γ : Type*} (f : α → β → β) (f' : γ → β → β) (g : α → γ) (b : β)
    (l : List α) (hf : ∀ a x, f' (g a) x = f a x) : (l.map g).foldr f' b = l.foldr f b := by
  simp [List.foldr_map, hf]

theorem read_foldl {γ : Type*} (f : β → α → β) (f' : β → γ → β) (g : α → γ) (b : β)
    (l : List α) (hf : ∀ x a, f' x (g a) = f x a) : (l.map g).foldl f' b = l.foldl f b := by
  simp [List.foldl_map, hf]

theorem read_any {γ : Type*} (f : α → Bool) (f' : γ → Bool) (g : α → γ) (l : List α)
    (hf : ∀ a, f' (g a) = f a) : (l.map g).any f' = l.any f := by
  simp [List.any_map, Function.comp_def, hf]

theorem read_all {γ : Type*} (f : α → Bool) (f' : γ → Bool) (g : α → γ) (l : List α)
    (hf : ∀ a, f' (g a) = f a) : (l.map g).all f' = l.all f := by
  simp [List.all_map, Function.comp_def, hf]

theorem read_countP {γ : Type*} (f : α → Bool) (f' : γ → Bool) (g : α → γ) (l : List α)
    (hf : ∀ a, f' (g a) = f a) : (l.map g).countP f' = l.countP f := by
  simp [List.countP_map, Function.comp_def, hf]

theorem read_optionMap {γ : Type*} (f : α → β) (f' : γ → β) (g : α → γ) (o : Option α)
    (hf : ∀ a, f' (g a) = f a) : (o.map g).map f' = o.map f := by
  cases o <;> simp [hf]

theorem read_optionBind {γ : Type*} (f : α → Option β) (f' : γ → Option β) (g : α → γ)
    (o : Option α) (hf : ∀ a, f' (g a) = f a) : (o.map g).bind f' = o.bind f := by
  cases o <;> simp [hf]

theorem read_optionElim {γ : Type*} (f : α → β) (f' : γ → β) (g : α → γ) (b : β)
    (o : Option α) (hf : ∀ a, f' (g a) = f a) : (o.map g).elim b f' = o.elim b f := by
  cases o <;> simp [hf]

end Equations

section Equations

variable {α β σ τ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ] [Primcodable τ]

/-- `withVals` is primitive recursive. -/
@[fun_prop] theorem prim_withVals {h : β → α → List τ} {l : β → List α} {rs : β → List σ}
    (hh : Primrec fun p : β × α => h p.1 p.2) (hl : Primrec l) (hr : Primrec rs) :
    Primrec fun x => withVals (h x) (l x) (rs x) := by
  unfold withVals; fun_prop

/-- `optVals` is primitive recursive. -/
@[fun_prop] theorem prim_optVals {h : β → α → List τ} {o : β → Option α} {rs : β → List σ}
    (hh : Primrec fun p : β × α => h p.1 p.2) (ho : Primrec o) (hr : Primrec rs) :
    Primrec fun x => optVals (h x) (o x) (rs x) := by
  unfold optVals; fun_prop

end Equations

/-! ### The size of a term -/

/-- The size of a list, from the sizes of its entries. -/
theorem sizeOf_list_eq {α : Type*} [SizeOf α] (l : List α) :
    sizeOf l = (l.map fun a => sizeOf a).foldr (fun a b => 1 + a + b) 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The size of an option, from the size of its value. -/
theorem sizeOf_option_eq {α : Type*} [SizeOf α] (o : Option α) :
    sizeOf o = (o.map fun a => sizeOf a).elim 1 fun a => 1 + a := by
  cases o <;> rfl

/-- The size of a list is primitive recursive if the size of its entries is. -/
theorem prim_sizeOf_list [SizeOf β] (h : Primrec fun b : β => sizeOf b) :
    Primrec fun l : List β => sizeOf l := by
  simp only [sizeOf_list_eq]
  have : Primrec fun p : List β × β => sizeOf p.2 := h.comp Primrec.snd
  fun_prop

/-- The size of an option is primitive recursive if the size of its value is. -/
theorem prim_sizeOf_option [SizeOf β] (h : Primrec fun b : β => sizeOf b) :
    Primrec fun o : Option β => sizeOf o := by
  simp only [sizeOf_option_eq]
  have : Primrec fun p : Option β × β => sizeOf p.2 := h.comp Primrec.snd
  fun_prop

/-- The size of a pair is primitive recursive if the sizes of its components are. -/
theorem prim_sizeOf_prod [SizeOf β] [SizeOf γ] (h : Primrec fun b : β => sizeOf b)
    (h' : Primrec fun c : γ => sizeOf c) : Primrec fun p : β × γ => sizeOf p := by
  have h₁ : Primrec fun p : β × γ => sizeOf p.1 := h.comp Primrec.fst
  have h₂ : Primrec fun p : β × γ => sizeOf p.2 := h'.comp Primrec.snd
  have : Primrec fun p : β × γ => 1 + sizeOf p.1 + sizeOf p.2 := by fun_prop
  exact this.of_eq fun _ => rfl

/-- The default size is primitive recursive. -/
theorem prim_sizeOf_default : Primrec fun b : β => @sizeOf β (instSizeOfDefault β) b :=
  Primrec.const 0

/-! ### Finite types -/

/-- **Definition by cases on a finite type.** If `all` lists every element and `f` is primitive
recursive at each, then so is `f`. -/
theorem of_elems {f : α → T → σ} (all : List T) (hall : ∀ t, t ∈ all)
    (h : ∀ t ∈ all, Primrec fun a => f a t) : Primrec₂ f := by
  classical
  refine of_inhabited fun _ _ => ?_
  have key : ∀ l : List T, (∀ t ∈ l, Primrec fun a => f a t) → Primrec fun p : α × T =>
      l.foldr (fun t r => if p.2 = t then f p.1 t else r) default := by
    intro l
    induction l with
    | nil => intro _; exact Primrec.const _
    | cons t l ih =>
      intro hl
      exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const t))
        ((hl t (by simp)).comp Primrec.fst) (ih fun t ht => hl t (by simp [ht]))
  refine (key all h).of_eq fun p => ?_
  have : ∀ l : List T, p.2 ∈ l →
      l.foldr (fun t r => if p.2 = t then f p.1 t else r) default = f p.1 p.2 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons t l ih =>
      intro h
      by_cases e : p.2 = t
      · simp [← e]
      · simpa [e] using ih (by simpa [e] using h)
  exact this all (hall p.2)

/-- A property of no element. -/
theorem elems_nil {T : Type*} {P : T → Prop} : ∀ t ∈ ([] : List T), P t := by simp

/-- A property of the elements of a list, from the first and the others. -/
theorem elems_cons {T : Type*} {P : T → Prop} {t : T} {l : List T} (h : P t)
    (hs : ∀ t ∈ l, P t) : ∀ t' ∈ t :: l, P t' := by
  simpa using ⟨h, hs⟩

end DiagonaLean.Foundations.Computability.Auto

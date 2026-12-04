/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.Foundations.Arithmetical.Hardness

@[expose] public section

/-! # Totality and finiteness of the domain of a code

A code `c` of a partial recursive function (Mathlib's `Nat.Partrec.Code`) is total (`Total c`)
when it converges on every input, and has finite domain (`FiniteDomain c`) when it converges on
finitely many inputs. `Total` is `Π₂`-complete (`isPi_two_total`, `piHard_two_total`) and
`FiniteDomain` is `Σ₂`-complete (`isSigma_two_finiteDomain`, `sigmaHard_two_finiteDomain`). So
neither predicate nor its complement is recursively enumerable (`not_rePred_total`,
`not_rePred_not_total`, `not_rePred_finiteDomain`, `not_rePred_not_finiteDomain`).

`UniversalPi 2 (c, x)` says that `c` converges on `Nat.pair x n` for every `n`, which is totality
of `c.curry x` (`Code.eval_curry`); `totalReduction` is this map. `UniversalSigma 2 (c, x)` says
that `c` diverges on `Nat.pair x n` for some `n`. A fixed code `e` converges on
`Nat.pair (Nat.pair (encode c) x) s` iff `c` converges on `Nat.pair x n` for every `n ≤ s`
(`IsPrefixChecker`, `exists_isPrefixChecker`). The domain of `e.curry (Nat.pair (encode c) x)`
is then all of `ℕ` if `c` converges on every `Nat.pair x n`, and the numbers below the least `n`
where it diverges otherwise, so it is finite iff `UniversalSigma 2 (c, x)`;
`finiteDomainReduction` is this map.

## Main definitions

* `Total`, `FiniteDomain`: a code converges on every input, on finitely many inputs.
* `totalReduction`, `finiteDomainReduction`: the reductions from `UniversalPi 2` and
  `UniversalSigma 2`.
* `IsPrefixChecker`: the code that `finiteDomainReduction` is built from.

## Main statements

* `isPi_two_total`, `piHard_two_total`: `Total` is `Π₂`-complete.
* `isSigma_two_finiteDomain`, `sigmaHard_two_finiteDomain`: `FiniteDomain` is `Σ₂`-complete.
* `manyOneEquiv_total_universalPi`, `manyOneEquiv_finiteDomain_universalSigma`: they have the
  degrees of `UniversalPi 2` and `UniversalSigma 2`.
* `not_isSigma_two_total`, `not_isPi_two_finiteDomain`: `Total` is not `Σ₂`, `FiniteDomain` is
  not `Π₂`.
* `not_rePred_total`, `not_rePred_not_total`, `not_rePred_finiteDomain`,
  `not_rePred_not_finiteDomain`: neither predicate nor its complement is r.e.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Chapter 14
-/

namespace DiagonaLean.Foundations.Arithmetical

open Nat.Partrec (Code)
open Encodable

/-- **Totality.** `Total c` says that the code `c` converges on every input. -/
def Total (c : Code) : Prop := ∀ x, (c.eval x).Dom

/-- **Finite domain.** `FiniteDomain c` says that the code `c` converges on finitely many
inputs. -/
def FiniteDomain (c : Code) : Prop := {x | (c.eval x).Dom}.Finite

/-! ### Upper bounds -/

/-- **`Total` is `Π₂`.** -/
theorem isPi_two_total : IsPi 2 Total :=
  (IsSigma.forall (q := fun c x => UniversalSigma 1 (c, x)) (isSigma_universalSigma 1)).of_iff
    fun c => forall_congr' fun x => universalSigma_one_iff c x

/-- `c` has finite domain iff, from some `N` on, it diverges on every input. -/
theorem finiteDomain_iff (c : Code) :
    FiniteDomain c ↔ ∃ N, ∀ m, ¬ (c.eval (N + m)).Dom := by
  refine ⟨fun h => ?_, fun ⟨N, hN⟩ => ?_⟩
  · obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.1 h
    exact ⟨N + 1, fun m hm => by have := hN hm; omega⟩
  · refine Set.finite_iff_bddAbove.2 ⟨N, fun x hx => ?_⟩
    by_contra hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hlt)
    exact hN m hx

/-- **`FiniteDomain` is `Σ₂`.** -/
theorem isSigma_two_finiteDomain : IsSigma 2 FiniteDomain :=
  (IsPi.forall (q := fun (y : Code × ℕ) m => UniversalPi 1 (y.1, y.2 + m))
      ((isPi_universalPi 1).comp (f := fun z : (Code × ℕ) × ℕ => (z.1.1, z.1.2 + z.2))
        (by fun_prop))).exists.of_iff
    fun c => ((finiteDomain_iff c).trans <| exists_congr fun N => forall_congr' fun m =>
      not_congr (universalSigma_one_iff c _).symm).symm

/-! ### `Total` is `Π₂`-hard -/

/-- `universalPiToTotal (c, x)` is `c.curry x`, the function of the reduction from
`UniversalPi 2` to `Total`. -/
def universalPiToTotal (y : Code × ℕ) : Code := y.1.curry y.2

/-- `universalPiToTotal` is primitive recursive. -/
@[fun_prop] theorem universalPiToTotal_primrec : Primrec universalPiToTotal := by
  unfold universalPiToTotal; fun_prop

/-- `UniversalPi 2 (c, x)` says that `c.curry x` is total. -/
theorem universalPi_reducesto_total_spec : UniversalPi 2 ⪯_s[universalPiToTotal] Total := by
  intro y
  change (¬ ∃ n, ¬ UniversalSigma 1 (y.1, Nat.pair y.2 n)) ↔ _
  simp only [not_exists_not, universalSigma_one_iff, Total, universalPiToTotal, Code.eval_curry]

/-- **The reduction from `UniversalPi 2` to `Total`.** -/
def totalReduction : PiReduction 2 Total :=
  ⟨universalPiToTotal, universalPiToTotal_primrec.to_comp, universalPi_reducesto_total_spec⟩

/-- **`Total` is `Π₂`-hard.** -/
theorem piHard_two_total : PiHard 2 Total :=
  ⟨totalReduction⟩

/-! ### `FiniteDomain` is `Σ₂`-hard -/

/-- `c` converges on every input `f n` with `n ≤ s` iff some number of steps bounds all of these
runs. -/
theorem exists_steps_iff_forall_le (c : Code) (f : ℕ → ℕ) (s : ℕ) :
    (∃ t, ∀ n ≤ s, (c.evaln t (f n)).isSome) ↔ ∀ n ≤ s, (c.eval (f n)).Dom := by
  simp only [Option.isSome_iff_exists, Part.dom_iff_mem, Code.evaln_complete, Option.mem_def]
  refine ⟨fun ⟨t, ht⟩ n hn => let ⟨v, hv⟩ := ht n hn; ⟨v, t, hv⟩, fun h => ?_⟩
  induction s with
  | zero =>
    obtain ⟨v, t, hv⟩ := h 0 le_rfl
    exact ⟨t, fun n hn => ⟨v, by rwa [Nat.le_zero.1 hn]⟩⟩
  | succ s ih =>
    obtain ⟨t₁, ht₁⟩ := ih fun n hn => h n (Nat.le_succ_of_le hn)
    obtain ⟨v, t₂, hv⟩ := h (s + 1) le_rfl
    refine ⟨max t₁ t₂, fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · obtain ⟨w, hw⟩ := ht₁ n (Nat.le_of_lt_succ hn)
      exact ⟨w, Code.evaln_mono (le_max_left _ _) hw⟩
    · exact ⟨v, Code.evaln_mono (le_max_right _ _) hv⟩

/-- **A code that checks initial segments.** `IsPrefixChecker e` says that `e` converges on
`Nat.pair (Nat.pair (encode c) x) s` iff `c` converges on `Nat.pair x n` for every `n ≤ s`. -/
def IsPrefixChecker (e : Code) : Prop :=
  ∀ (c : Code) x s,
    (e.eval (Nat.pair (Nat.pair (encode c) x) s)).Dom ↔ ∀ n ≤ s, (c.eval (Nat.pair x n)).Dom

/-- **Some code checks initial segments.** -/
theorem exists_isPrefixChecker : ∃ e : Code, IsPrefixChecker e := by
  -- search for a number of steps within which `c` converges on the first `s + 1` inputs
  let g : ℕ × ℕ → Bool := fun p =>
    (List.range (p.1.unpair.2 + 1)).all fun n =>
      (Code.evaln p.2 (Denumerable.ofNat Code p.1.unpair.1.unpair.1)
        (Nat.pair p.1.unpair.1.unpair.2 n)).isSome
  let h : ℕ →. ℕ := fun m => Nat.rfind fun t => Part.some (g (m, t))
  have hh : Partrec h := Partrec.rfind (by fun_prop : Computable g).partrec.to₂
  obtain ⟨e, he⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hh)
  refine ⟨e, fun c x s => ?_⟩
  rw [he, ← exists_steps_iff_forall_le c (Nat.pair x) s]
  refine (Nat.rfind_dom (p := fun t => Part.some (g (_, t)))).trans ?_
  simp only [g, Part.mem_some_iff, Part.some_dom, implies_true, and_true, eq_comm (a := true),
    Nat.unpair_pair, Denumerable.ofNat_encode, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff]

/-- `universalSigmaToFiniteDomain e (c, x)` is `e.curry (Nat.pair (encode c) x)`, the function of
the reduction from `UniversalSigma 2` to `FiniteDomain` when `IsPrefixChecker e`. -/
def universalSigmaToFiniteDomain (e : Code) (y : Code × ℕ) : Code :=
  e.curry (Nat.pair (encode y.1) y.2)

/-- `universalSigmaToFiniteDomain e` is primitive recursive. -/
@[fun_prop] theorem universalSigmaToFiniteDomain_primrec (e : Code) :
    Primrec (universalSigmaToFiniteDomain e) := by
  unfold universalSigmaToFiniteDomain; fun_prop

/-- If `IsPrefixChecker e`, then `UniversalSigma 2 (c, x)` says that
`universalSigmaToFiniteDomain e (c, x)` has finite domain. -/
theorem universalSigma_reducesto_finiteDomain_spec {e : Code} (he : IsPrefixChecker e) :
    UniversalSigma 2 ⪯_s[universalSigmaToFiniteDomain e] FiniteDomain := by
  intro y
  unfold IsPrefixChecker at he
  change (∃ n, ¬ UniversalSigma 1 (y.1, Nat.pair y.2 n)) ↔ _
  simp only [universalSigma_one_iff, finiteDomain_iff, universalSigmaToFiniteDomain,
    Code.eval_curry, he]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, fun m hm => hn (hm n (Nat.le_add_right n m))⟩, fun ⟨N, hN⟩ => ?_⟩
  by_contra hall
  exact hN 0 fun n _ => not_not.1 fun hn => hall ⟨n, hn⟩

/-- **The reduction from `UniversalSigma 2` to `FiniteDomain`**, given a code `e` with
`IsPrefixChecker e`. -/
def finiteDomainReduction (e : Code) (he : IsPrefixChecker e) : SigmaReduction 2 FiniteDomain :=
  ⟨universalSigmaToFiniteDomain e, (universalSigmaToFiniteDomain_primrec e).to_comp,
    universalSigma_reducesto_finiteDomain_spec he⟩

/-- **`FiniteDomain` is `Σ₂`-hard.** -/
theorem sigmaHard_two_finiteDomain : SigmaHard 2 FiniteDomain :=
  let ⟨e, he⟩ := exists_isPrefixChecker
  ⟨finiteDomainReduction e he⟩

/-! ### Consequences -/

/-- **`Total` has the degree of `UniversalPi 2`.** -/
theorem manyOneEquiv_total_universalPi : ManyOneEquiv Total (UniversalPi 2) :=
  piHard_two_total.manyOneEquiv isPi_two_total

/-- **`FiniteDomain` has the degree of `UniversalSigma 2`.** -/
theorem manyOneEquiv_finiteDomain_universalSigma :
    ManyOneEquiv FiniteDomain (UniversalSigma 2) :=
  sigmaHard_two_finiteDomain.manyOneEquiv isSigma_two_finiteDomain

/-- **`Total` is not `Σ₂`.** -/
theorem not_isSigma_two_total : ¬ IsSigma 2 Total :=
  piHard_two_total.not_isSigma

/-- **`FiniteDomain` is not `Π₂`.** -/
theorem not_isPi_two_finiteDomain : ¬ IsPi 2 FiniteDomain :=
  sigmaHard_two_finiteDomain.not_isPi

/-- **The total codes are not recursively enumerable.** -/
theorem not_rePred_total : ¬ REPred Total := fun h =>
  piHard_two_total.not_isSigma_of_le (m := 1) (by omega) (isSigma_one_iff_rePred.2 h)

/-- **The codes that are not total are not recursively enumerable.** -/
theorem not_rePred_not_total : ¬ REPred fun c => ¬ Total c := fun h =>
  piHard_two_total.not_isPi_of_le (m := 1) le_rfl (isPi_one_iff_rePred_not.2 h)

/-- **The codes with finite domain are not recursively enumerable.** -/
theorem not_rePred_finiteDomain : ¬ REPred FiniteDomain := fun h =>
  sigmaHard_two_finiteDomain.not_isSigma_of_le (m := 1) le_rfl (isSigma_one_iff_rePred.2 h)

/-- **The codes with infinite domain are not recursively enumerable.** -/
theorem not_rePred_not_finiteDomain : ¬ REPred fun c => ¬ FiniteDomain c := fun h =>
  sigmaHard_two_finiteDomain.not_isPi_of_le (m := 1) (by omega) (isPi_one_iff_rePred_not.2 h)

end DiagonaLean.Foundations.Arithmetical

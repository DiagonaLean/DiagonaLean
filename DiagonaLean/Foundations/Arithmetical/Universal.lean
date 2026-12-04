/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.Foundations.Arithmetical.Closure

@[expose] public section

/-! # The universal predicates and the hierarchy theorem

`UniversalSigma k` is `Σₖ` (`isSigma_universalSigma`). `UniversalSigma 1 (c, x)` says that the code
`c` converges on `x` (`universalSigma_one_iff`).

Every `Σₖ₊₁` predicate `p` reduces to `UniversalSigma (k + 1)` by `a ↦ (c, encode a)` for a fixed
code `c` (`exists_code_of_isSigma`). For `k = 0`, `p a ↔ ∃ n, q (a, n)` with `q` computable, and
`c` searches for `n`. For `k + 1`, `p a ↔ ∃ n, q (a, n)` with `q` a `Πₖ₊₁` predicate; the
complement of `q` reduces to `UniversalSigma (k + 1)` by `(a, n) ↦ (c, Nat.pair (encode a) n)`,
which is the form that `UniversalSigma (k + 2) (c, encode a)` quantifies over. So every `Σₖ₊₁`
predicate many-one reduces to `UniversalSigma (k + 1)` (`manyOneReducible_universalSigma`), and
`Σ₁` is recursive enumerability (`isSigma_one_iff_rePred`).

The hierarchy theorem: `UniversalSigma (k + 1)` is not `Πₖ₊₁` (`not_isPi_universalSigma`). If it
were, the diagonal `c ↦ ¬ UniversalSigma (k + 1) (c, encode c)` would be `Σₖ₊₁`, so it would be
`UniversalSigma (k + 1) (c₀, encode ·)` for some code `c₀`, which fails at `c₀`.

## Main statements

* `isSigma_universalSigma`, `universalSigma_one_iff`: `UniversalSigma k` is `Σₖ`, and
  `UniversalSigma 1` is convergence.
* `exists_code_of_isSigma`, `manyOneReducible_universalSigma`: every `Σₖ₊₁` predicate reduces to
  `UniversalSigma (k + 1)`, by a constant code.
* `isPi_universalPi`, `manyOneReducible_universalPi`: the same for `Π`.
* `exists_code_of_rePred`, `isSigma_one_iff_rePred`, `isPi_one_iff_rePred_not`: `Σ₁` is r.e., `Π₁`
  is co-r.e.
* `not_isPi_universalSigma`, `not_isSigma_universalPi`: **the hierarchy theorem**.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 14.1
-/

namespace DiagonaLean.Foundations.Arithmetical

open Nat.Partrec (Code)
open Encodable

variable {α : Type*} [Primcodable α]

/-- A bounded run of a code is primitive recursive in the number of steps, the code and the input
(Mathlib's `Code.primrec_evaln`), stated in the compositional form that `fun_prop` uses. -/
@[fun_prop] theorem primrec_code_evaln {f : α → ℕ} {g : α → Code} {h : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => Code.evaln (f a) (g a) (h a) :=
  Code.primrec_evaln.comp ((hf.pair hg).pair hh)

/-- `UniversalSigma 0` is computable: it compares a bounded run of a code with `none`. -/
theorem computablePred_universalSigma_zero : ComputablePred (UniversalSigma 0) := by
  refine ComputablePred.computable_iff.2
    ⟨fun y => (Code.evaln y.2.unpair.2 y.1 y.2.unpair.1).isNone, by fun_prop, ?_⟩
  funext y
  simp only [UniversalSigma, Option.isNone_iff_eq_none]

/-- **`UniversalSigma k` is `Σₖ`.** -/
theorem isSigma_universalSigma : ∀ k, IsSigma k (UniversalSigma k)
  | 0 => computablePred_universalSigma_zero
  | k + 1 =>
    ⟨fun x => ¬ UniversalSigma k (x.1.1, Nat.pair x.1.2 x.2),
      ((isSigma_universalSigma k).comp
        (f := fun x : (Code × ℕ) × ℕ => (x.1.1, Nat.pair x.1.2 x.2)) (by fun_prop)).of_iff
        fun _ => not_not.symm,
      fun _ => Iff.rfl⟩

/-- `UniversalSigma 1 (c, x)` says that the code `c` converges on `x`. -/
theorem universalSigma_one_iff (c : Code) (x : ℕ) : UniversalSigma 1 (c, x) ↔ (c.eval x).Dom := by
  simp only [UniversalSigma, Nat.unpair_pair, Part.dom_iff_mem, Code.evaln_complete,
    Option.mem_def]
  exact ⟨fun ⟨n, hn⟩ => let ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn; ⟨v, n, hv⟩,
    fun ⟨v, n, hv⟩ => ⟨n, by simp [hv]⟩⟩

/-- A predicate of the form `a ↦ ∃ n, q (a, n)`, with `q` computable, is convergence of a fixed
code on `encode a`. -/
theorem exists_code_of_computablePred {p : α → Prop} {q : α × ℕ → Prop} (hq : ComputablePred q)
    (hpq : ∀ a, p a ↔ ∃ n, q (a, n)) : ∃ c : Code, ∀ a, p a ↔ (c.eval (encode a)).Dom := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  -- decode the input, then search for a witness
  let h : ℕ →. ℕ := fun m =>
    (Part.ofOption (decode (α := α) m)).bind fun a => Nat.rfind fun n => Part.some (g (a, n))
  have hh : Partrec h :=
    Computable.decode.ofOption.bind
      (Partrec.rfind
        (by fun_prop : Computable fun x : (ℕ × α) × ℕ => g (x.1.2, x.2)).partrec.to₂).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hh)
  refine ⟨c, fun a => ?_⟩
  simp only [hc, h, encodek, Part.coe_some, Part.bind_some, hpq]
  refine Iff.trans ?_ (Nat.rfind_dom (p := fun n => Part.some (g (a, n)))).symm
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true, eq_comm (a := true)]

/-- **Every `Σₖ₊₁` predicate is `UniversalSigma (k + 1)` at a fixed code**, applied to the
encoding of its argument. -/
theorem exists_code_of_isSigma {k : ℕ} {p : α → Prop} (h : IsSigma (k + 1) p) :
    ∃ c : Code, ∀ a, p a ↔ UniversalSigma (k + 1) (c, encode a) := by
  induction k generalizing α with
  | zero =>
    obtain ⟨q, hq, hpq⟩ := h
    obtain ⟨c, hc⟩ := exists_code_of_computablePred (hq.not.of_eq fun _ => not_not) hpq
    exact ⟨c, fun a => (hc a).trans (universalSigma_one_iff c _).symm⟩
  | succ k ih =>
    obtain ⟨q, hq, hpq⟩ := h
    obtain ⟨c, hc⟩ := ih hq
    refine ⟨c, fun a => (hpq a).trans (exists_congr fun n => ?_)⟩
    rw [← not_iff_not, not_not, hc, encode_prod_val, encode_nat]

/-- **Every `Σₖ₊₁` predicate many-one reduces to `UniversalSigma (k + 1)`.** -/
theorem manyOneReducible_universalSigma {k : ℕ} {p : α → Prop} (h : IsSigma (k + 1) p) :
    ManyOneReducible p (UniversalSigma (k + 1)) :=
  let ⟨c, hc⟩ := exists_code_of_isSigma h
  ⟨fun a => (c, encode a), by fun_prop, hc⟩

/-- **`UniversalPi k` is `Πₖ`.** -/
theorem isPi_universalPi (k : ℕ) : IsPi k (UniversalPi k) :=
  (isSigma_universalSigma k).of_iff fun _ => not_not.symm

/-- **Every `Πₖ₊₁` predicate many-one reduces to `UniversalPi (k + 1)`.** -/
theorem manyOneReducible_universalPi {k : ℕ} {p : α → Prop} (h : IsPi (k + 1) p) :
    ManyOneReducible p (UniversalPi (k + 1)) :=
  let ⟨c, hc⟩ := exists_code_of_isSigma h
  ⟨fun a => (c, encode a), by fun_prop, fun a => by
    rw [UniversalPi, ← hc, not_not]⟩

/-- An r.e. predicate is convergence of a fixed code on `encode a`. -/
theorem exists_code_of_rePred {p : α → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ a, p a ↔ (c.eval (encode a)).Dom := by
  -- decode the input, then run the semi-decision procedure
  let g : ℕ →. ℕ := fun m =>
    (Part.ofOption (decode (α := α) m)).bind fun a =>
      (Part.assert (p a) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g :=
    Computable.decode.ofOption.bind ((hp.comp Computable.snd).map (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨c, fun a => ?_⟩
  simp only [hc, g, encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

/-- **`Σ₁` is recursive enumerability.** -/
theorem isSigma_one_iff_rePred {p : α → Prop} : IsSigma 1 p ↔ REPred p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := exists_code_of_isSigma (k := 0) h
    exact ((Code.eval_part.comp (Computable.const c) Computable.encode).dom_re).of_eq fun a =>
      ((hc a).trans (universalSigma_one_iff c _)).symm
  · obtain ⟨c, hc⟩ := exists_code_of_rePred h
    exact IsSigma.of_manyOneReducible ⟨fun a => (c, encode a), by fun_prop,
      fun a => (hc a).trans (universalSigma_one_iff c _).symm⟩ (isSigma_universalSigma 1)

/-- **`Π₁` is co-recursive enumerability.** -/
theorem isPi_one_iff_rePred_not {p : α → Prop} : IsPi 1 p ↔ REPred fun a => ¬ p a :=
  isSigma_one_iff_rePred

/-- **The hierarchy theorem**: `UniversalSigma (k + 1)` is not `Πₖ₊₁`. -/
theorem not_isPi_universalSigma (k : ℕ) : ¬ IsPi (k + 1) (UniversalSigma (k + 1)) := fun h => by
  obtain ⟨c, hc⟩ := exists_code_of_isSigma
    (IsSigma.comp (p := fun y => ¬ UniversalSigma (k + 1) y)
      (f := fun c : Code => (c, encode c)) (by fun_prop) h)
  exact not_iff_self (hc c)

/-- **The hierarchy theorem**, for `Π`: `UniversalPi (k + 1)` is not `Σₖ₊₁`. -/
theorem not_isSigma_universalPi (k : ℕ) : ¬ IsSigma (k + 1) (UniversalPi (k + 1)) :=
  not_isPi_universalSigma k

end DiagonaLean.Foundations.Arithmetical

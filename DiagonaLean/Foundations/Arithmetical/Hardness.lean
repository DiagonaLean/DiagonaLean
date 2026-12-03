/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.Foundations.Arithmetical.Universal
public import DiagonaLean.Foundations.Computability.HaltK

@[expose] public section

/-! # Hardness for the levels of the arithmetical hierarchy

A `Σₖ`-reduction to `P` (`SigmaReduction k P`) is a proved reduction from `UniversalSigma k`, and
`P` is `Σₖ`-hard (`SigmaHard k P`) when one exists; `PiReduction` and `PiHard` are the same with
`UniversalPi k`. These are the definitions of `HaltReduction` and `HaltHard` with another source.
Reductions compose with proved links (`SigmaReduction.trans`, `PiReduction.trans`), and hardness
transfers along many-one reducibility (`SigmaHard.of_manyOneReducible`,
`PiHard.of_manyOneReducible`). The tactics `reduce_from` and `hard_reduce_from` start only from
`HaltReduction`, so for `k ≥ 2` a chain into `SigmaHard k P` is composed with these theorems. A
predicate is `Σₖ`-complete when it is `Σₖ`-hard and `Σₖ`, and likewise for `Π`.

For levels `k + 1`, `P` is `Σₖ₊₁`-hard iff every `Σₖ₊₁` predicate many-one reduces to it
(`sigmaHard_iff_forall`), so hardness does not depend on the choice of `UniversalSigma (k + 1)`;
`P` is `Πₖ`-hard iff its complement is `Σₖ`-hard (`piHard_iff_sigmaHard_not`). Level 0 is
degenerate: `UniversalSigma 0` is computable, so `SigmaHard 0 P` only says that `P` has an instance
in it and one outside it. At level 1 these are the library's notions: `Σ₁`-hardness is
halting-hardness (`sigmaHard_one_iff_haltHard`) and `Π₁`-hardness is co-halting-hardness
(`piHard_one_iff_coHaltHard`), so every halting-hard problem of the library is `Σ₁`-hard. Hardness
at a higher level implies the level-1 notion (`SigmaHard.haltHard`, `PiHard.coHaltHard`), with its
consequences, such as `CoHaltHard.not_rePred`.

By the hierarchy theorem, a `Σₖ₊₁`-hard predicate is not `Πₖ₊₁` (`SigmaHard.not_isPi`), hence not
`Σₘ` for `m ≤ k` and not `Πₘ` for `m ≤ k + 1` (`SigmaHard.not_isSigma_of_le`,
`SigmaHard.not_isPi_of_le`), not computable and not decided by any machine. A `Σₖ₊₁`-complete
predicate is many-one equivalent to `UniversalSigma (k + 1)` (`SigmaHard.manyOneEquiv`), so any two
are many-one equivalent (`manyOneEquiv_of_sigmaHard_of_isSigma`).

## Main definitions

* `SigmaReduction`, `PiReduction`: proved reductions from `UniversalSigma k`, `UniversalPi k`.
* `SigmaHard`, `PiHard`: hardness for `Σₖ` and `Πₖ`.

## Main statements

* `sigmaHard_iff_forall`, `piHard_iff_forall`: hardness is many-one reducibility from every
  predicate of the level; `ManyOneReducible.of_isSigma_of_sigmaHard` and
  `ManyOneReducible.of_isPi_of_piHard` state one direction for two predicates.
* `SigmaHard.of_manyOneReducible`, `PiHard.of_manyOneReducible`: hardness transfers along
  reductions.
* `sigmaHard_one_iff_haltHard`, `piHard_one_iff_coHaltHard`: level 1 is halting-hardness and
  co-halting-hardness; `SigmaHard.haltHard`, `PiHard.coHaltHard`: higher levels imply them.
* `SigmaHard.not_isPi`, `SigmaHard.not_isSigma_of_le`, `SigmaHard.not_isPi_of_le`,
  `SigmaHard.not_computablePred`, `SigmaHard.not_machineDecidable`, and for `PiHard` the same with
  `Σ` and `Π` exchanged.
* `SigmaHard.manyOneEquiv`, `manyOneEquiv_of_sigmaHard_of_isSigma`, and the same for `Π`: complete
  predicates have the degree of the universal predicate.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 14.1
-/

namespace DiagonaLean.Foundations.Arithmetical

open Nat.Partrec (Code)
open DiagonaLean.Foundations.Computability DiagonaLean.Synthetic.Definitions

section Definitions

variable {β : Type*} [Primcodable β]

/-- **A `Σₖ`-reduction.** `SigmaReduction k P` is a proved reduction from `UniversalSigma k` to
`P`. -/
abbrev SigmaReduction (k : ℕ) (P : β → Prop) := UniversalSigma k ⪯ P

/-- **A `Πₖ`-reduction.** `PiReduction k P` is a proved reduction from `UniversalPi k` to `P`. -/
abbrev PiReduction (k : ℕ) (P : β → Prop) := UniversalPi k ⪯ P

/-- **`Σₖ`-hardness.** `SigmaHard k P` says that a proved reduction from `UniversalSigma k` to `P`
exists. -/
abbrev SigmaHard (k : ℕ) (P : β → Prop) : Prop := Nonempty (SigmaReduction k P)

/-- **`Πₖ`-hardness.** `PiHard k P` says that a proved reduction from `UniversalPi k` to `P`
exists. -/
abbrev PiHard (k : ℕ) (P : β → Prop) : Prop := Nonempty (PiReduction k P)

end Definitions

universe u

variable {k : ℕ} {α : Type*} [Primcodable α] {β : Type*} [Primcodable β]

/-- A `Σₖ`-reduction composes with a proved link. -/
def SigmaReduction.trans {p : α → Prop} {q : β → Prop} (h : SigmaReduction k p) (r : p ⪯ q) :
    SigmaReduction k q :=
  ComputableReduction.trans h r

/-- A `Πₖ`-reduction composes with a proved link. -/
def PiReduction.trans {p : α → Prop} {q : β → Prop} (h : PiReduction k p) (r : p ⪯ q) :
    PiReduction k q :=
  ComputableReduction.trans h r

/-- `Σₖ`-hardness is Mathlib's many-one reducibility from `UniversalSigma k`. -/
theorem sigmaHard_iff {P : β → Prop} : SigmaHard k P ↔ ManyOneReducible (UniversalSigma k) P :=
  ⟨fun ⟨r⟩ => r.manyOneReducible, fun ⟨f, hf, h⟩ => ⟨⟨f, hf, h⟩⟩⟩

/-- `Πₖ`-hardness is Mathlib's many-one reducibility from `UniversalPi k`. -/
theorem piHard_iff {P : β → Prop} : PiHard k P ↔ ManyOneReducible (UniversalPi k) P :=
  ⟨fun ⟨r⟩ => r.manyOneReducible, fun ⟨f, hf, h⟩ => ⟨⟨f, hf, h⟩⟩⟩

/-- **`Σₖ`-hardness transfers along many-one reducibility.** -/
theorem SigmaHard.of_manyOneReducible {p : α → Prop} {q : β → Prop} (h : SigmaHard k p)
    (r : ManyOneReducible p q) : SigmaHard k q :=
  sigmaHard_iff.2 ((sigmaHard_iff.1 h).trans r)

/-- **`Πₖ`-hardness transfers along many-one reducibility.** -/
theorem PiHard.of_manyOneReducible {p : α → Prop} {q : β → Prop} (h : PiHard k p)
    (r : ManyOneReducible p q) : PiHard k q :=
  piHard_iff.2 ((piHard_iff.1 h).trans r)

/-- `UniversalSigma k` is `Σₖ`-hard. -/
theorem sigmaHard_universalSigma (k : ℕ) : SigmaHard k (UniversalSigma k) :=
  ⟨ComputableReduction.refl _⟩

/-- `UniversalPi k` is `Πₖ`-hard. -/
theorem piHard_universalPi (k : ℕ) : PiHard k (UniversalPi k) :=
  ⟨ComputableReduction.refl _⟩

/-- **`P` is `Πₖ`-hard iff its complement is `Σₖ`-hard.** -/
theorem piHard_iff_sigmaHard_not {P : β → Prop} : PiHard k P ↔ SigmaHard k fun b => ¬ P b := by
  rw [piHard_iff, sigmaHard_iff, ← manyOneReducible_compl_iff]
  simp only [UniversalPi, not_not]

/-- **A `Σₖ₊₁` predicate reduces to every `Σₖ₊₁`-hard predicate.** -/
theorem _root_.ManyOneReducible.of_isSigma_of_sigmaHard {p : α → Prop} {q : β → Prop}
    (hp : IsSigma (k + 1) p) (hq : SigmaHard (k + 1) q) : ManyOneReducible p q :=
  (manyOneReducible_universalSigma hp).trans (sigmaHard_iff.1 hq)

/-- **A `Πₖ₊₁` predicate reduces to every `Πₖ₊₁`-hard predicate.** -/
theorem _root_.ManyOneReducible.of_isPi_of_piHard {p : α → Prop} {q : β → Prop}
    (hp : IsPi (k + 1) p) (hq : PiHard (k + 1) q) : ManyOneReducible p q :=
  (manyOneReducible_universalPi hp).trans (piHard_iff.1 hq)

/-- `ULift.up` on the pairs of `UniversalSigma` is computable. -/
theorem computable_ulift_up : Computable (ULift.up : Code × ℕ → ULift.{u} (Code × ℕ)) :=
  (Primrec.encode_iff.1 (Primrec.encode (α := Code × ℕ))).to_comp

/-- `ULift.down` on the pairs of `UniversalSigma` is computable. -/
theorem computable_ulift_down : Computable (ULift.down : ULift.{u} (Code × ℕ) → Code × ℕ) :=
  (Primrec.encode_iff.1 (Primrec.encode (α := ULift.{u} (Code × ℕ)))).to_comp

/-- **`Σₖ₊₁`-hardness is many-one reducibility from every `Σₖ₊₁` predicate**, over a type in any
universe. -/
theorem sigmaHard_iff_forall {P : β → Prop} : SigmaHard (k + 1) P ↔
    ∀ (α : Type u) [Primcodable α] (p : α → Prop), IsSigma (k + 1) p → ManyOneReducible p P :=
  ⟨fun h _ _ _ hp => .of_isSigma_of_sigmaHard hp h, fun h =>
    sigmaHard_iff.2 (ManyOneReducible.trans ⟨ULift.up, computable_ulift_up, fun _ => Iff.rfl⟩
      (h _ _ ((isSigma_universalSigma (k + 1)).comp computable_ulift_down)))⟩

/-- **`Πₖ₊₁`-hardness is many-one reducibility from every `Πₖ₊₁` predicate**, over a type in any
universe. -/
theorem piHard_iff_forall {P : β → Prop} : PiHard (k + 1) P ↔
    ∀ (α : Type u) [Primcodable α] (p : α → Prop), IsPi (k + 1) p → ManyOneReducible p P :=
  ⟨fun h _ _ _ hp => .of_isPi_of_piHard hp h, fun h =>
    piHard_iff.2 (ManyOneReducible.trans ⟨ULift.up, computable_ulift_up, fun _ => Iff.rfl⟩
      (h _ _ ((isPi_universalPi (k + 1)).comp computable_ulift_down)))⟩

/-! ### Consequences of hardness -/

/-- **A `Σₖ₊₁`-hard predicate is not `Πₖ₊₁`**: the hierarchy theorem, through the reduction. -/
theorem SigmaHard.not_isPi {P : β → Prop} (h : SigmaHard (k + 1) P) : ¬ IsPi (k + 1) P :=
  fun hP => not_isPi_universalSigma k (hP.of_manyOneReducible (sigmaHard_iff.1 h))

/-- **A `Πₖ₊₁`-hard predicate is not `Σₖ₊₁`**: the hierarchy theorem, through the reduction. -/
theorem PiHard.not_isSigma {P : β → Prop} (h : PiHard (k + 1) P) : ¬ IsSigma (k + 1) P :=
  fun hP => not_isSigma_universalPi k (hP.of_manyOneReducible (piHard_iff.1 h))

/-- **A `Σₖ₊₁`-hard predicate is not `Πₘ` for `m ≤ k + 1`.** -/
theorem SigmaHard.not_isPi_of_le {m : ℕ} {P : β → Prop} (h : SigmaHard (k + 1) P)
    (hm : m ≤ k + 1) : ¬ IsPi m P :=
  fun hP => h.not_isPi (hP.mono hm)

/-- **A `Πₖ₊₁`-hard predicate is not `Σₘ` for `m ≤ k + 1`.** -/
theorem PiHard.not_isSigma_of_le {m : ℕ} {P : β → Prop} (h : PiHard (k + 1) P)
    (hm : m ≤ k + 1) : ¬ IsSigma m P :=
  fun hP => h.not_isSigma (hP.mono hm)

/-- **A `Σₖ₊₁`-hard predicate is not `Σₘ` for `m ≤ k`.** -/
theorem SigmaHard.not_isSigma_of_le {m : ℕ} {P : β → Prop} (h : SigmaHard (k + 1) P)
    (hm : m ≤ k) : ¬ IsSigma m P :=
  fun hP => h.not_isPi (hP.mono hm).isPi_succ

/-- **A `Πₖ₊₁`-hard predicate is not `Πₘ` for `m ≤ k`.** -/
theorem PiHard.not_isPi_of_le {m : ℕ} {P : β → Prop} (h : PiHard (k + 1) P)
    (hm : m ≤ k) : ¬ IsPi m P :=
  fun hP => h.not_isSigma (hP.mono hm).isSigma_succ

/-- **`Σₖ₊₁`-hard predicates are not computable.** -/
theorem SigmaHard.not_computablePred {P : β → Prop} (h : SigmaHard (k + 1) P) :
    ¬ ComputablePred P :=
  fun hP => h.not_isPi (isPi_of_computablePred hP (k + 1))

/-- **`Πₖ₊₁`-hard predicates are not computable.** -/
theorem PiHard.not_computablePred {P : β → Prop} (h : PiHard (k + 1) P) : ¬ ComputablePred P :=
  fun hP => h.not_isSigma (isSigma_of_computablePred hP (k + 1))

/-- **No machine decides a `Σₖ₊₁`-hard predicate**, under any computable encoding. -/
theorem SigmaHard.not_machineDecidable {P : β → Prop} (h : SigmaHard (k + 1) P)
    {enc : β → List Bool} (henc : Computable enc) : ¬ MachineDecidable enc P :=
  not_machineDecidable_of_not_computablePred henc h.not_computablePred

/-- **No machine decides a `Πₖ₊₁`-hard predicate**, under any computable encoding. -/
theorem PiHard.not_machineDecidable {P : β → Prop} (h : PiHard (k + 1) P)
    {enc : β → List Bool} (henc : Computable enc) : ¬ MachineDecidable enc P :=
  not_machineDecidable_of_not_computablePred henc h.not_computablePred

/-- **A `Σₖ₊₁`-complete predicate has the degree of `UniversalSigma (k + 1)`.** -/
theorem SigmaHard.manyOneEquiv {P : β → Prop} (h : SigmaHard (k + 1) P) (hP : IsSigma (k + 1) P) :
    ManyOneEquiv P (UniversalSigma (k + 1)) :=
  ⟨manyOneReducible_universalSigma hP, sigmaHard_iff.1 h⟩

/-- **A `Πₖ₊₁`-complete predicate has the degree of `UniversalPi (k + 1)`.** -/
theorem PiHard.manyOneEquiv {P : β → Prop} (h : PiHard (k + 1) P) (hP : IsPi (k + 1) P) :
    ManyOneEquiv P (UniversalPi (k + 1)) :=
  ⟨manyOneReducible_universalPi hP, piHard_iff.1 h⟩

/-- **Two `Σₖ₊₁`-complete predicates are many-one equivalent.** -/
theorem manyOneEquiv_of_sigmaHard_of_isSigma {p : α → Prop} {q : β → Prop}
    (hp : SigmaHard (k + 1) p) (hp' : IsSigma (k + 1) p) (hq : SigmaHard (k + 1) q)
    (hq' : IsSigma (k + 1) q) : ManyOneEquiv p q :=
  ⟨.of_isSigma_of_sigmaHard hp' hq, .of_isSigma_of_sigmaHard hq' hp⟩

/-- **Two `Πₖ₊₁`-complete predicates are many-one equivalent.** -/
theorem manyOneEquiv_of_piHard_of_isPi {p : α → Prop} {q : β → Prop}
    (hp : PiHard (k + 1) p) (hp' : IsPi (k + 1) p) (hq : PiHard (k + 1) q)
    (hq' : IsPi (k + 1) q) : ManyOneEquiv p q :=
  ⟨.of_isPi_of_piHard hp' hq, .of_isPi_of_piHard hq' hp⟩

/-! ### Level 1 is halting-hardness -/

/-- **`UniversalSigma 1` is Mathlib's halting problem**, up to many-one equivalence. -/
theorem manyOneEquiv_universalSigma_one_haltK : ManyOneEquiv (UniversalSigma 1) HaltK :=
  ⟨manyOneReducible_haltK_of_rePred (isSigma_one_iff_rePred.1 (isSigma_universalSigma 1)),
    ⟨fun c => (c, 0), Computable.id.pair (Computable.const 0),
      fun c => (universalSigma_one_iff c 0).symm⟩⟩

/-- **`Σ₁`-hardness is halting-hardness.** -/
theorem sigmaHard_one_iff_haltHard {P : β → Prop} : SigmaHard 1 P ↔ HaltHard P := by
  rw [sigmaHard_iff, haltHard_iff_manyOneReducible_haltK]
  exact ⟨manyOneEquiv_universalSigma_one_haltK.2.trans,
    manyOneEquiv_universalSigma_one_haltK.1.trans⟩

/-- **`Π₁`-hardness is co-halting-hardness.** -/
theorem piHard_one_iff_coHaltHard {P : β → Prop} : PiHard 1 P ↔ CoHaltHard P := by
  rw [piHard_iff_sigmaHard_not, sigmaHard_one_iff_haltHard, CoHaltHard]

/-- **A `Σₖ₊₁`-hard predicate is halting-hard**: `HaltK` is `Σ₁`, hence `Σₖ₊₁`. -/
theorem SigmaHard.haltHard {P : β → Prop} (h : SigmaHard (k + 1) P) : HaltHard P :=
  haltHard_iff_manyOneReducible_haltK.2 (.of_isSigma_of_sigmaHard
    ((isSigma_one_iff_rePred.2 haltK_rePred).mono (Nat.succ_le_succ k.zero_le)) h)

/-- **A `Πₖ₊₁`-hard predicate is co-halting-hard**: the complement of `HaltK` is `Π₁`, hence
`Πₖ₊₁`. -/
theorem PiHard.coHaltHard {P : β → Prop} (h : PiHard (k + 1) P) : CoHaltHard P := by
  obtain ⟨f, hf, hfr⟩ := ManyOneReducible.of_isPi_of_piHard
    ((isSigma_iff_isPi_not.1 (isSigma_one_iff_rePred.2 haltK_rePred)).mono
      (Nat.succ_le_succ k.zero_le)) h
  exact haltHard_iff_manyOneReducible_haltK.2
    ⟨f, hf, fun c => not_not.symm.trans (not_congr (hfr c))⟩

end DiagonaLean.Foundations.Arithmetical

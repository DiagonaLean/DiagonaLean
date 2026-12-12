/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import DiagonaLean.Machines.Rice.Basic
public import DiagonaLean.Foundations.Computability.HaltK

@[expose] public section

/-! # Mathlib's halting problem reduces to Rice's problem

Let `cT` compute a function in `C`, and let the nowhere-defined function not be in `C`. The program
that on input `y` first runs `c` on `0` and then runs `cT` on `y` computes `cT.eval` when `c` halts
on `0`, and the nowhere-defined function otherwise. So it is in `C` iff `c` halts on `0`, and it is
obtained from `c` computably, by `Code.curry` on one fixed program. Hence `HaltK` many-one reduces
to `RiceProblem C` (`haltK_manyOneReducible_rice`).

## Main statements

* `haltK_manyOneReducible_rice`: `HaltK ≤₀ RiceProblem C`.

## References

* [H. G. Rice, *Classes of recursively enumerable sets and their decision problems*][Rice1953]
-/

namespace DiagonaLean.Machines.Rice.Reduction

open Nat.Partrec DiagonaLean.Foundations.Computability

/-- **Mathlib's halting problem many-one reduces to Rice's problem**, when some program computes a
function in `C` and the nowhere-defined function is not in `C`. -/
theorem haltK_manyOneReducible_rice {C : Set (ℕ →. ℕ)} (hne : ∃ c : Code, c.eval ∈ C)
    (hbot : (fun _ => Part.none : ℕ →. ℕ) ∉ C) : ManyOneReducible HaltK (RiceProblem C) := by
  obtain ⟨cT, hT⟩ := hne
  -- `g` on `⟨c, y⟩` runs `c` on `0` and then `cT` on `y`
  have hg : Partrec₂ fun (c : Code) (y : ℕ) => (c.eval 0).bind fun _ => cT.eval y :=
    (Code.eval_part.comp .fst (.const 0)).bind
      (Code.eval_part.comp (.const cT) (Computable.snd.comp .fst)).to₂
  have hg' : Nat.Partrec fun n : ℕ =>
      ((Denumerable.ofNat Code n.unpair.1).eval 0).bind fun _ => cT.eval n.unpair.2 :=
    Partrec.nat_iff.1 <| hg.comp ((Computable.ofNat Code).comp (Computable.fst.comp .unpair))
      (Computable.snd.comp .unpair)
  obtain ⟨g, hg''⟩ := Code.exists_code.1 hg'
  refine ⟨fun c => g.curry (Encodable.encode c),
    (Code.primrec₂_curry.comp (.const g) .encode).to_comp, fun c => ?_⟩
  have key : (g.curry (Encodable.encode c)).eval =
      fun y => (c.eval 0).bind fun _ => cT.eval y := by
    funext y
    rw [Code.eval_curry, hg'']
    simp
  change (c.eval 0).Dom ↔ (g.curry (Encodable.encode c)).eval ∈ C
  rw [key]
  constructor
  · intro h
    have : (fun y => (c.eval 0).bind fun _ => cT.eval y) = cT.eval :=
      funext fun y => by rw [← Part.some_get h, Part.bind_some]
    rw [this]
    exact hT
  · intro h
    by_contra hc
    have : (fun y => (c.eval 0).bind fun _ => cT.eval y) = fun _ => Part.none := by
      funext y
      rw [Part.eq_none_iff'.2 hc, Part.bind_none]
    rw [this] at h
    exact hbot h

end DiagonaLean.Machines.Rice.Reduction

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import Mathlib.Computability.Halting
public import DiagonaLean.Foundations.Computability.CoHalt

@[expose] public section

/-! # The halting problem on canonical machines is Mathlib's halting problem

Mathlib states the halting problem on its codes of partial recursive functions: the set of codes
`c` such that `c.eval n` is defined is recursively enumerable and not computable
(`ComputablePred.halting_problem_re`, `ComputablePred.halting_problem`). `HaltK` is this set for
`n = 0`. It is many-one equivalent to the halting problem on canonical machines
(`manyOneEquiv_haltCanon_haltK`), so halting-hardness is many-one reducibility from `HaltK`
(`haltHard_iff_manyOneReducible_haltK`), and auditing the results of the library does not require
auditing canonical machines.

* `HaltK` reduces to `HaltCanon` because it is recursively enumerable, and `HaltCanon` is complete
  for the recursively enumerable predicates (`manyOneReducible_haltCanon_of_rePred`).
* Mathlib does not state that `HaltK` is complete. Every recursively enumerable predicate reduces to
  it by s-m-n (`manyOneReducible_haltK_of_rePred`): if the code `c` converges on
  `Nat.pair (encode a) 0` exactly when `p a`, then `a ↦ c.curry (encode a)` is a reduction
  (`Nat.Partrec.Code.eval_curry`). `HaltCanon` is recursively enumerable (`haltCanon_rePred`), so
  it reduces to `HaltK`.

## Main statements

* `manyOneReducible_haltK_of_rePred`: `HaltK` is complete for the r.e. predicates.
* `manyOneEquiv_haltCanon_haltK`: `HaltCanon` and `HaltK` are many-one equivalent.
* `haltHard_iff_manyOneReducible_haltK`: halting-hardness is many-one reducibility from `HaltK`.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 7.2
-/

namespace DiagonaLean.Foundations.Computability

open Nat.Partrec

/-- **Mathlib's halting problem**: the code `c` converges on input `0`. -/
abbrev HaltK (c : Code) : Prop := (c.eval 0).Dom

/-- `HaltK` is recursively enumerable (`ComputablePred.halting_problem_re`). -/
theorem haltK_rePred : REPred HaltK :=
  ComputablePred.halting_problem_re 0

variable {α : Type*} [Primcodable α]

/-- **`HaltK` is complete for the r.e. predicates**: every recursively enumerable predicate many-one
reduces to it, by s-m-n (`Code.curry`). -/
theorem manyOneReducible_haltK_of_rePred {p : α → Prop} (hp : REPred p) :
    ManyOneReducible p HaltK := by
  -- the semi-decision procedure, reading its argument from the first component of a pair
  let g : ℕ →. ℕ := fun m =>
    (Part.ofOption (Encodable.decode (α := α) m.unpair.1)).bind fun a =>
      (Part.assert (p a) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g :=
    (Computable.decode.comp (Computable.fst.comp Computable.unpair)).ofOption.bind
      ((hp.comp Computable.snd).map (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨fun a => c.curry (Encodable.encode a),
    (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp, fun a => ?_⟩
  change p a ↔ (Code.eval (c.curry (Encodable.encode a)) 0).Dom
  simp only [Code.eval_curry, hc, g, Nat.unpair_pair, Encodable.encodek, Part.coe_some,
    Part.bind_some, Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

/-- **The halting problem on canonical machines is Mathlib's halting problem**, up to many-one
equivalence. -/
theorem manyOneEquiv_haltCanon_haltK : ManyOneEquiv HaltCanon HaltK :=
  ⟨manyOneReducible_haltK_of_rePred haltCanon_rePred,
    manyOneReducible_haltCanon_of_rePred haltK_rePred⟩

variable {β : Type*} [Primcodable β]

/-- **Halting-hardness is many-one reducibility from Mathlib's halting problem** `HaltK`. -/
theorem haltHard_iff_manyOneReducible_haltK {P : β → Prop} :
    HaltHard P ↔ ManyOneReducible HaltK P := by
  rw [haltHard_iff]
  exact ⟨manyOneEquiv_haltCanon_haltK.2.trans, manyOneEquiv_haltCanon_haltK.1.trans⟩

end DiagonaLean.Foundations.Computability

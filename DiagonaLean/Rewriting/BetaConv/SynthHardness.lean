/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Rewriting.BetaConv.Reductions.Halt_to_BetaConv

@[expose] public section

/-! # β-conversion is synthetically halting-hard

`reduction U C` (`Reductions/Halt_to_BetaConv.lean`) many-one reduces the halting problem to
β-conversion of λ-terms (`BetaConv.synthFromHaltWith`), given a universal term `U` and a race
program `C`. With the universal code `u` and the race program `C` for its SKI term `u.toSKI`, from
the recursion theorem, it is `BetaConv.synthFromHalt`. They are only known to exist, so `C` and the
proofs `hu : IsUniversal u` and `hC : RaceProg u.toSKI C` are arguments, and `u` is implicit. The
undecidability results are in `Undecidable.lean`.

## References

* [A. Church, *An Unsolvable Problem of Elementary Number Theory*][Church1936]
(for the λI-calculus)
* [R. M. Smullyan, *Undecidability and recursive inseparability*][Smullyan1958]
-/

namespace DiagonaLean.Rewriting.BetaConv.Reduction

open Cslib SKI LambdaCalculus.LocallyNameless.Untyped Nat.Partrec
  DiagonaLean.Foundations.LambdaCalculus DiagonaLean.Foundations.Computability
  DiagonaLean.Machines.Halt DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Machines.Halt.Inseparable DiagonaLean.Synthetic.Definitions

/-- `HaltProblem` many-one reduces to β-conversion. -/
def _root_.DiagonaLean.Rewriting.BetaConv.synthFromHaltWith {u : Code} (U : SKI) (C : Code)
    (hu : Foundations.CombinatoryLogic.IsUniversal u) (hU : Computes U u.eval)
    (hC : RaceProg U C) : HaltProblem ⪯_s BetaConvProblem :=
  ⟨reduction U C, halt_reducesto_betaConv_spec hu hU hC⟩

end DiagonaLean.Rewriting.BetaConv.Reduction

namespace DiagonaLean.Rewriting.BetaConv.Reduction

open Cslib SKI LambdaCalculus.LocallyNameless.Untyped Nat.Partrec
  DiagonaLean.Foundations.LambdaCalculus DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Machines.Halt.Inseparable

/-- **β-conversion of λ-terms is synthetically halting-hard**, given a universal code `u`
(`Foundations.CombinatoryLogic.exists_isUniversal`) and the race program `C` for `u.toSKI`
(`exists_raceProg`). These finite constants are only known to exist, so they are arguments rather
than computed here. The statement without them is `not_machineDecidable_betaConv`. -/
def _root_.DiagonaLean.Rewriting.BetaConv.synthFromHalt {u : Code} (C : Code)
    (hu : Foundations.CombinatoryLogic.IsUniversal u) (hC : RaceProg u.toSKI C) :
    SynthHaltReduction BetaConvProblem :=
  BetaConv.synthFromHaltWith u.toSKI C hu (Code.toSKI_correct u) hC

end DiagonaLean.Rewriting.BetaConv.Reduction

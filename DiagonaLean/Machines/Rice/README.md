```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kshitij Salunke, Aalok Thakkar, Prathamesh TVH
```

# `Rice`: Rice's Problem

## Problem Statement

Fix a set `C : Set (ℕ →. ℕ)` of partial functions. Given a program `c : Nat.Partrec.Code`, is the function it computes in `C` (`c.eval ∈ C`)? The answer depends only on `c.eval`, so programs that compute the same function get the same answer. `C` is non-trivial (`IsNontrivial`) if some program computes a function in `C` and some program computes a function not in `C`; equivalently, `C` contains a partial recursive function and misses one (`isNontrivial_iff`), the hypotheses of Mathlib's `ComputablePred.rice`. Rice's theorem says that the problem is not a computable predicate for every non-trivial `C`.

## Results

* `Rice.haltHard`, `Rice.Compl.haltHard`: `RiceProblem C` is halting-hard when the nowhere-defined function is not in `C` and some program computes a function that is, and its complement is halting-hard when the nowhere-defined function is in `C` and some program computes a function that is not; by a computable reduction from `HaltK` (`Reductions/HaltK_to_Rice.lean`).

* `Rice.not_computablePred`: for non-trivial `C`, `RiceProblem C` is not a `ComputablePred` (Mathlib's `ComputablePred.rice`).
* `Rice.not_machineDecidable`: for non-trivial `C`, no `SingleTapeTM Bool` decides `RiceProblem C` under any computable encoding of programs, such as `encUnary` (through `Foundations/Computability/MachineBridge.lean`).
* `Rice.synthFromHalt`, `Rice.synthComplFromHalt`: `HaltProblem` reduces to `RiceProblem C` when the nowhere-defined function is not in `C`, and to its complement when it is.

```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akhilesh Balaji
```
# `UTMHalt`: The Universal Turing Machine Halting Problem
## Problem Statement
Given an encoding `instanceEncoding M w` of a TM `M` and input `w`, does `U`, a Turing machine satisfying `IsUniversal`, halt on `instanceEncoding M w`?

## Layout
* `Basic.lean`: the problem.
* `Reductions/Halt_to_UTMHalt.lean`: `M` halts on `w` exactly when a (weakly) universal machine halts on the encoded instance (`halt_iff_weakutmhalt`, `halt_iff_utmhalt`), so a halting decider for that machine decides `HaltProblem` (`isHaltDecider_of_isHaltDeciderFor`).
* `Undecidable.lean`: no Turing machine decides the halting problem of a weakly universal machine (`not_exists_haltDeciderFor_of_isWeaklyUniversal`), and some weakly universal machine exists, so the statement is not vacuous (`exists_not_exists_haltDeciderFor`). The machine is obtained classically, so this is a statement about machines, not a many-one reduction.
* `UniversalTuringMachine/`: universal machines and the theorems that `instanceEncoding tm w` determines the code of `tm` and the input `w` (`instanceEncoding_inj`) and, through `halts_iff_of_code_eq` and `outputs_iff_of_code_eq` in `Foundations/Computability/CodeSim.lean`, what `tm` does on `w` (`halts_iff_of_instanceEncoding_eq`, `outputs_iff_of_instanceEncoding_eq`), in `Basic.lean`, and the proof that universality does not depend on how a machine and its input are packaged into one string, as long as a Turing machine translates one packaging into the other (`Translation.lean`), and the existence of a weakly universal machine (`exists_isWeaklyUniversal`, `Existence.lean`). That machine reads a canonical machine and an input off its input string and halts exactly when the canonical machine halts on the input; this set of strings is recursively enumerable, so one machine halts exactly on it (`exists_halts_iff_of_rePred`).

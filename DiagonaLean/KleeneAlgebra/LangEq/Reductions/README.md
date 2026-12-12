```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
```
# `KleeneAlgebra.LangEq.Reductions`: Equality on `L Σ̈` Reductions
1. [`Halt ⪯_s ¬LangEq`](#halt-_s-langeq)

## `Halt ⪯_s ¬LangEq`
Since `e ≤ f` iff `e + f = f`, `haltEqRed` turns the inequality `haltRed (M, w)` of `ModelLe` into an equality instance (`modelLe_iff_langEq`). Equality in the language model is co-r.e., so the reduction lands in the complement.

`halt_reducesto_not_langEq_spec` gives `HaltProblem ⪯_s[haltEqRed] Complement LangEqProblem`, packaged as `KleeneAlgebra.LangEq.synthComplFromHalt`.

### Undecidability
`SynthHardness.lean` collects `KleeneAlgebra.LangEq.synthComplFromHalt`. `Undecidable.lean` collects the machine-level statement `not_machineDecidable_langEq`: no Turing machine decides equality of languages under `encNat`, the binary digits of the code of a pair of expressions. It is Theorem 18 (`not_machineDecidable_eq_between`, `Foundations/KleeneAlgebra/Between.lean`) with the predicate taken to be equality of languages. `not_machineDecidable_langEq_of_conv` extends it to any encoding that a machine computes from `encNat`. Since the code has a primitive recursive decoder, it is also not a computable predicate (`KleeneAlgebra.LangEq.not_computablePred`, by `not_computablePred_of_bitsPair`), so no machine decides it under any computable encoding.

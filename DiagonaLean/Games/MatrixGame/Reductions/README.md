```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
```
# `MatrixGame.Reductions`: Zero Reachability in an Alternating Matrix Game Reductions
1. [`MatMort ⪯_s MatrixGame`](#matmort-_s-matrixgame)

## `MatMort ⪯_s MatrixGame`
`signGame moves` is the instance where Eve plays `moves` and Adam plays `1` or `-1`. If a word over `moves` has product zero, Eve wins by playing its letters in order, since a sign does not change whether a product is zero. Conversely, a winning strategy beats the Adam who always plays `1`, and Eve's moves in that play form a word with product zero. So `matMort_reducesto_matrixGame_spec` gives `MatMort.DecisionProblem ⪯_s[signGame] MatrixGame.DecisionProblem`, packaged as `MatrixGame.synthFromMatMort`.

### Undecidability
`SynthHardness.lean` states `MatrixGame.synthFromHalt`: the matrix game is synthetically halting-hard, by `reduce_from MatMort.synthFromHalt via synthFromMatMort`, the route that `undec? from MatMort.DecisionProblem` finds. `Undecidable.lean` proves the halting reduction `MatrixGame.fromHalt` by `reduce_from MatMort.fromHalt via synthFromMatMort`, which proves `signGame` computable (`computable_signGame`), and states its consequences with `halt_results`: `MatrixGame.haltHard`, `MatrixGame.not_computablePred`, `MatrixGame.not_machineDecidable`.

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.Rabin.FixedGame
public import DiagonaLean.Games.Rabin.Undecidable
public import DiagonaLean.Games.Rabin.SynthHardness
public import DiagonaLean.Games.MatrixGame.Undecidable
public import DiagonaLean.Games.MatrixGame.SynthHardness
public meta import DiagonaLean.Games.MatrixGame.Search
public meta import DiagonaLean.Games.MatrixGame.Reductions.MatMort_to_MatrixGame

@[expose] public section

/-! # Two game reductions

Run `lake env lean examples/GameReductions.lean` to see the routes and proof terms.
The last command runs a bounded search on a concrete winning arena.
-/

open DiagonaLean DiagonaLean.Machines DiagonaLean.Correspondence DiagonaLean.Games
  DiagonaLean.Synthetic.Definitions

-- In the fixed Rabin game II can win, but every computable reply strategy can be defeated.
#check Rabin.rabin_game

-- When the payoff program is the input, deciding whether I wins is halting-hard.
example : SynthHaltReduction Rabin.DecisionProblem := by
  undec? from Halt.HaltProblem

-- Starting at binary PCP exposes the intermediate alphabet change and matrix mortality.
example {enc : MatrixGame.Instance → List Bool} (he : Computable enc) :
    ¬ MachineDecidable enc MatrixGame.DecisionProblem := by
  undec? from PCP.PCProblem

/-- The shift matrix, which has a nonzero square and zero cube. Adam can only change its sign. -/
def shift : MatrixGame.Mat := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
#eval (MatrixGame.winsWithin (MatrixGame.Reduction.signGame {shift}) 2 1,
       MatrixGame.winsWithin (MatrixGame.Reduction.signGame {shift}) 3 1)

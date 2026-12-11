/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.TeamGame.Reductions.ListHalt_to_TeamGame
public import DiagonaLean.Foundations.Computability.HaltResults

@[expose] public section

/-! # Undecidability of team games with imperfect information

`listToTeamGame` (`Reductions/ListHalt_to_TeamGame.lean`) reduces halting of list machines given
by a table to team reachability games over `ℕ` (`listHalt_reducesto_teamReach_spec`), and to the
complement of team safety games over `ℕ` (`listHalt_reducesto_not_teamSafety_spec`); its games
are total, and it is primitive recursive (`listToTeamGame_prim`). Halting of list machines is
halting-hard (`ListHalt.fromHalt`), so team reachability games are (`TeamGame.fromHalt`), and so
is the complement of team safety games (`TeamGame.complFromHalt`). This is a version of the
undecidability of multiple-person games with imperfect information of Peterson and Reif. The
synthetic results are in `SynthHardness.lean`.

## Main statements

* `TeamGame.fromHalt`: team reachability games are halting-hard.
* By `halt_results`: `TeamGame.haltHard`, `TeamGame.not_computablePred`,
  `TeamGame.not_machineDecidable`. Whether two players with private observations have a joint
  strategy against Nature that reaches a target is halting-hard and undecidable, and no Turing
  machine decides it under any computable encoding.
* `TeamGame.complFromHalt`: the complement of team safety games is halting-hard.
* By `halt_results`: `TeamGame.Compl.haltHard`, `TeamGame.Compl.not_computablePred`,
  `TeamGame.Compl.not_machineDecidable`, for the complement of team safety games.
* `TeamGame.Safety.not_computablePred`: team safety games are undecidable.

## References

* [G. L. Peterson, J. H. Reif, *Multiple-person alternation*][PetersonReif1979]
* [A. Pnueli, R. Rosner, *Distributed reactive systems are hard to synthesize*][PnueliRosner1990]
* D. Berwanger, Ł. Kaiser, *Information tracking in distributed games*, talk at ACTS 2010 (slides)
-/

namespace DiagonaLean.Games.TeamGame

open DiagonaLean.Games.TeamGame.Reduction DiagonaLean.Foundations.Computability

/-- **Team reachability games are halting-hard**: halting of list machines is
(`ListHalt.fromHalt`), and `listToTeamGame .reach` reduces it to team reachability games and is
primitive recursive. -/
def fromHalt : HaltReduction (@DecisionProblem ℕ ℕ ℕ _ _) := by
  hard_reduce_from ListHalt.fromHalt with (listToTeamGame .reach)
    using listHalt_reducesto_teamReach_spec

halt_results (@DecisionProblem ℕ ℕ ℕ _ _) from fromHalt

/-- **The complement of team safety games is halting-hard**: halting of list machines is
(`ListHalt.fromHalt`), and `listToTeamGame .safety` reduces it to the complement of team safety
games and is primitive recursive. -/
def complFromHalt :
    HaltReduction (Synthetic.Definitions.Complement (@DecisionProblemSafety ℕ ℕ ℕ _ _)) := by
  hard_reduce_from ListHalt.fromHalt with (listToTeamGame .safety)
    using listHalt_reducesto_not_teamSafety_spec

halt_results Compl for (Synthetic.Definitions.Complement (@DecisionProblemSafety ℕ ℕ ℕ _ _))
  from complFromHalt

/-- **Team safety games are undecidable**: a decider for them would decide their complement. -/
theorem Safety.not_computablePred : Undecidable (@DecisionProblemSafety ℕ ℕ ℕ _ _) :=
  fun h => Compl.not_computablePred h.not

end DiagonaLean.Games.TeamGame

```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
```
# `TeamGame`: Team Games with Imperfect Information
## Problem Statement
A team game over a type `α` is a finite game graph: an initial position, a list of actions, edges `(v, a₀, a₁, v')` labelled by a pair of actions, one per player, an observation of each position for each player, and a list of goal positions (`Game`); positions, actions and observations all live in `α`, and the reductions use `α = ℕ`. In each round both players choose an action at the same time and Nature picks any successor along an edge labelled with the pair. The first listed observation of a position counts, and an unlisted position gets the default observation `d`. A strategy of player `i` maps the list of its observations of the positions so far, the current one included, to an action (`IsPlay`), and must choose listed actions (`Legal`). The reachability problem asks whether the two players have such strategies that make every play visit a goal position (`DecisionProblem` in `Basic.lean`); the safety problem asks whether they have strategies such that no play visits one, the goal positions being the bad ones (`DecisionProblemSafety`).

An instance of either problem must be a total game (`Game.Total`): at every position of the game, the initial one and the ends of its edges, every pair of listed actions labels an edge. This is the setting of Peterson and Reif, where every action pair is enabled at every position. Without it, a play that reaches a position with no edge for the chosen actions cannot continue and so is no play, and strategies could win by choosing such actions. Totality is a conjunct of each problem (`DecisionProblem (G, d) ↔ G.Total ∧ TeamWinsReach G d`) rather than a subtype of games, so the instances stay the pairs `(G, d)`, which are `Primcodable`; a game that is not total is a negative instance of both problems. The games built by the reductions are total (`total_codeGame`).

To audit the definitions, read `Game`, `Game.Total`, `IsPlay`, `Legal`, `decisionProblem_mk` and `decisionProblemSafety_mk` in `Basic.lean`; all but `Game` and `Legal` are pinned in `test/HeadlineTest.lean`.

## Layout
* `Basic.lean`: games, plays, legal strategies, and the two problems (`TeamWinsReach`, `TeamWinsSafety`).
* `Machine.lean`: the rows of a list machine (`Foundations/Computability/ListMachine.lean`) as sequences of cells, the local rule that computes a row from the one before (`row_next`), and the tableau of a run, which has a halting head iff the machine halts (`halts_iff_tab`).
* `Construction.lean`: the game of a list machine, with positions and actions as Lean types, in two variants (`Variant`), and the team's winning conditions (`WinReach`, `WinSafety`).
* `Correctness.lean`: the checks as functions of the players' outputs, and the plays that show what safe strategies output.
* `Winning.lean`: the team wins the reachability variant iff the machine halts (`winReach_iff_halts`), and the safety variant iff it does not halt (`winSafety_iff_not_halts`).
* `Coding.lean`: a game given by a successor function on finitely many positions, coded as a `Game ℕ` (`codeGame`, `teamWinsReach_codeGame_iff`, `teamWinsSafety_codeGame_iff`), total when every listed position has a successor for every two listed actions (`total_codeGame`).
* `Finite.lean`: the positions and actions of the game of a list machine as finite lists, closed under successors (`succs_closed`, `succs_closed_of_mem`); when the lists hold the states the machine enters, the winning strategies choose listed actions (`winReachIn_iff_halts`, `winSafetyIn_iff_not_halts`).
* `Primrec.lean`: cells, actions, positions and games are `Primcodable`, and for a machine given by a table the successors are primitive recursive (`succsP`, `succsP_eq`, `succsP_prim`).
* `Reductions/Halt_to_TeamGame.lean`: `HaltProblem ⪯_s DecisionProblem` (`halt_reducesto_teamReach_spec`) and `HaltProblem ⪯_s Complement DecisionProblemSafety` (`halt_reducesto_not_teamSafety_spec`).
* `Reductions/ListHalt_to_TeamGame.lean`: the same from halting of list machines given by a table (`listHalt_reducesto_teamReach_spec`, `listHalt_reducesto_not_teamSafety_spec`), by a primitive recursive reduction (`listToTeamGame_prim`). See `Reductions/README.md`.
* `SynthHardness.lean`: the reachability problem and the complement of the safety problem are synthetically halting-hard (`TeamGame.synthFromHalt`, `TeamGame.synthComplFromHalt`).
* `Undecidable.lean`: the reachability problem and the complement of the safety problem are halting-hard (`TeamGame.fromHalt`, `TeamGame.complFromHalt`), so both, and the safety problem, are undecidable, and no Turing machine decides the first two under any computable encoding (`TeamGame.haltHard`, `TeamGame.not_computablePred`, `TeamGame.not_machineDecidable`, `TeamGame.Compl.haltHard`, `TeamGame.Compl.not_computablePred`, `TeamGame.Compl.not_machineDecidable`, `TeamGame.Safety.not_computablePred`).

## Proof sketch
Nature picks one of three checks in secret and waits; both players see nothing while it waits. In the Init check, player 1 is triggered at round 1 and must output the initial row of the machine, one cell per round, then `fin`. In the Eq check, both players are triggered at the same round and must output the same row. In the Succ check, player 0 is triggered one round before player 1, and player 1 must output the row after player 0's by the local rule. A position of the game records what the check needs, so a wrong output leads to a failed check. A player's observations after its trigger at round `m` are the same in every check, so its output depends only on `m`. Hence safe strategies output row `m - 1` of the tableau after a trigger at round `m`, by induction on `m` (`rows_of_safe`).

In the safety variant, an output halting head is losing. If the machine halts at row `t`, the Eq check at round `t + 1` reaches a halting head, so the team loses; if it does not halt, outputting the rows of the tableau passes every check. In the reachability variant, every passed check is winning, and player 0 can stop the waiting; this triggers both players for an Eq check that also needs a halting head. Player 0 sees nothing before its stop round `n`, so `n` is fixed by its strategy, and player 1 cannot tell the stop check from the Succ check that triggers player 0 at round `n`; so the stop check forces row `n` to have a halting head. A team that never stops loses to Nature waiting forever.

The statement is a version of the results of Peterson and Reif on multiple-person games, and of Pnueli and Rosner on distributed synthesis. The game follows the outline of the undecidability argument for two players against Nature in a 2010 talk by Berwanger and Kaiser. The talk gives an outline; the complete construction and proofs here, including the stop action of the reachability variant, were written for this library. Hearn documents gaps in the 1979 proof of Peterson and Reif; the proofs here are the authors' own and do not follow theirs. Only the problems where the game depends on the machine are formalized here; no fixed game is shown undecidable.

## References
* G. L. Peterson, J. H. Reif, *Multiple-person alternation*, FOCS 1979
* A. Pnueli, R. Rosner, *Distributed reactive systems are hard to synthesize*, FOCS 1990
* D. Berwanger, Ł. Kaiser, *Information tracking in distributed games*, talk at ACTS 2010 (slides)
* R. A. Hearn, *Games, Puzzles, and Computation*, PhD thesis, MIT, 2006, Section 7.2

```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
```
# `TeamGame.Reductions`: Team Games with Imperfect Information Reductions
1. [`Halt ⪯_s DecisionProblem`](#halt-_s-decisionproblem)
2. [`Halt ⪯_s ¬ DecisionProblemSafety`](#halt-_s--decisionproblemsafety)
3. [`ListHalt ⪯ DecisionProblem` and `ListHalt ⪯ ¬ DecisionProblemSafety`](#listhalt--decisionproblem-and-listhalt---decisionproblemsafety)

## `Halt ⪯_s DecisionProblem`
For a machine that never writes a blank and never moves left at the left end of its tape, the machine halts on `w` iff its list machine halts from the initial configuration (`ListMachine.halts_iff` in `Foundations/Computability/ListMachine.lean`). `haltToTeamGame` normalises the machine and its input (`Foundations/Computability/Normalize/`), so that both conditions hold, takes the game of the normalised list machine (`succs`, `observe` in `Construction.lean`), lists its positions and actions (`allPos`, `allMoves` in `Finite.lean`), and codes them as natural numbers with their derived `Encodable` codes (`codeGame` in `Coding.lean`). The reachability variant, `haltToTeamReach`, has the passed check as its goal. Every position has a successor for every two actions (`succs_ne_nil`), so the coded game is total (`total_codeGame`). The team wins it iff the list machine halts (`winReach_iff_halts`), so `halt_reducesto_teamReach_spec` gives `HaltProblem ⪯_s[haltToTeamReach] DecisionProblem`, packaged as `TeamGame.synthFromHalt`.

## `Halt ⪯_s ¬ DecisionProblemSafety`
The safety variant, `haltToTeamSafety`, has the failed check and the halting head as its bad positions. Its coded game is total as well. The team wins it iff the list machine does not halt (`winSafety_iff_not_halts`), so `halt_reducesto_not_teamSafety_spec` gives `HaltProblem ⪯_s[haltToTeamSafety] Complement DecisionProblemSafety`, packaged as `TeamGame.synthComplFromHalt`.

## `ListHalt ⪯ DecisionProblem` and `ListHalt ⪯ ¬ DecisionProblemSafety`
An instance of `ListHalt` (`Foundations/Computability/ListHalt.lean`) is a program of a list machine on numeric states, a start state and a tape. `listToTeamGame var` takes the game of variant `var` of the machine of the program from its start configuration, on numeric states, and lists the positions and actions whose cells have states in `ListHalt.states` (`allPos`, `allMoves`), coded by their `Primcodable` instances (`posCode`, `moveCode`). The machine enters only these states (`actIn_act`), so the listed positions are closed under successors for listed actions (`succs_closed_of_mem`), the coded game is total (`total_listToTeamGame`), and the winning strategies choose listed actions (`winReachIn_iff_halts`, `winSafetyIn_iff_not_halts` in `Finite.lean`). So `listHalt_reducesto_teamReach_spec` gives `ListHalt.DecisionProblem none ⪯_s[listToTeamGame .reach] DecisionProblem`, and `listHalt_reducesto_not_teamSafety_spec` gives `ListHalt.DecisionProblem none ⪯_s[listToTeamGame .safety] Complement DecisionProblemSafety`. The successors are computed by `succsP` (`Primrec.lean`), which reads the rules of the program and agrees with `succs` on its transition function (`succsP_eq`), so the reduction is primitive recursive (`listToTeamGame_prim`).

### Undecidability
`SynthHardness.lean` collects `TeamGame.synthFromHalt` (team reachability games over ℕ are synthetically halting-hard) and `TeamGame.synthComplFromHalt` (the complement of team safety games over ℕ is synthetically halting-hard). `Undecidable.lean` composes `ListHalt.fromHalt` with `listToTeamGame` into `TeamGame.fromHalt` and `TeamGame.complFromHalt`, and states with `halt_results`:
* `TeamGame.haltHard`, `TeamGame.not_computablePred`, `TeamGame.not_machineDecidable`: team reachability games over ℕ are halting-hard and undecidable, and no Turing machine decides them under any computable encoding;
* `TeamGame.Compl.haltHard`, `TeamGame.Compl.not_computablePred`, `TeamGame.Compl.not_machineDecidable`: the same for the complement of team safety games over ℕ;
* `TeamGame.Safety.not_computablePred`: team safety games over ℕ are undecidable.

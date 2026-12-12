```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
```
# `TwoCounter`: Halting of Two-Counter Machines
## Problem Statement
A two-counter machine is a list of instructions on two counters with values in `ℕ`; the addresses of the list are the states of the machine. `inc c n` increments counter `c` and goes to address `n`. `dec c n z` goes to `z` when counter `c` is zero, and otherwise decrements it and goes to `n`. A configuration is an address and the two counter values. An address outside the program has no instruction, and the machine halts there. Given a machine, does it halt from address 0 with both counters zero? This is `DecisionProblem p` in `Basic.lean`. `HaltsFrom p s` is halting from a configuration `s`. These are the deterministic two-counter Minsky machines of Niskanen, Potapov and Reichert, with the addresses as states and address 0 as the initial state. Their machines have one sink state; here every address outside the program is a sink.

## Layout
* `Basic.lean`: counters (`Fin 2`), instructions, configurations, `step`, one step `s ⭢[p] t`, `Halted`, and the problem.
* `Primcodable.lean`: instructions and configurations are `Primcodable`.
* `Assembly.lean`: blocks of code with labelled exits (`Block`), the statement that a block runs from given counters to an exit (`Block.Runs`), and the blocks `goto`, `inc`, `dec`, `rename`, `loop`.
* `Arithmetic.lean`: registers (`Register`, `Register.Models`), and addition, multiplication and division with remainder by a constant (`add`, `multiply`, `divide`).
* `Registers.lean`: the exponents of 2, 3 and 5 in the first counter are three registers (`Register.factor`, `Register.encode`).
* `Link.lean`: a list of blocks linked into one program (`link`, `loaded_link`), and induction along a halting computation (`haltsFrom_induction`).
* `Simulation.lean`: the kinds of blocks (`Kind`, `kindBlock`), the program of a list machine for an initial configuration (`codes`, `program`), and its correctness (`haltsFrom_program_iff`).
* `Assembler.lean`: turning a list of kinds and exits into instructions is primitive recursive (`assemble_prim`).
* `Reductions/ListHalt_to_TwoCounter.lean`: the reduction `listToTwoCounter` from halting of list machines given by a table (`Foundations/Computability/ListHalt.lean`), its correctness (`listHalt_reducesto_twoCounter_spec`) and its computability (`listToTwoCounter_prim`). See `Reductions/README.md`.
* `SynthHardness.lean`: halting of two-counter machines is synthetically halting-hard (`TwoCounter.synthFromHalt`), from `ListHalt.synthFromHalt`.
* `Undecidable.lean`: it is halting-hard by a reduction proved computable (`TwoCounter.fromHalt`, from `ListHalt.fromHalt`), so it is undecidable (`TwoCounter.not_computablePred`) and no Turing machine decides it under any computable encoding (`TwoCounter.not_machineDecidable`).
* `RE.lean`: halting of two-counter machines is recursively enumerable (`TwoCounter.rePred`), by a search for the number of steps (`REPred.of_reaches`); with `TwoCounter.haltHard`, it is exactly as hard as the halting problem.

## Proof sketch
The tape of a Turing machine left and right of the head is two stacks. A stack is a number in base `B`, one more than the number of tape symbols, with the top symbol in the lowest digit and digits starting at 1, so the empty stack is 0. A push multiplies by `B` and adds a digit; a pop divides by `B` and branches on the remainder. Three registers hold the two stacks and scratch space. They are the exponents of 2, 3 and 5 in the first counter; the second counter is zero between operations. An increment of an exponent multiplies the first counter by the prime, and a decrement divides it by the prime, both by loops that move the value through the second counter. The state and the head symbol are the address of a block of the program, one block for each pair. The block performs the transition on the two stacks and goes to the block of the next pair, or to an address outside the program on a halting transition. The program starts from zero counters: its first blocks set the first counter to 1 and push the input on the right stack, cell by cell, before the jump to the block of the start state.

## References
* M. L. Minsky, *Computation: Finite and Infinite Machines* (1967), Section 14.1
* R. Niskanen, I. Potapov, J. Reichert, *On decidability and complexity of low-dimensional robot games* (2020), Section 2

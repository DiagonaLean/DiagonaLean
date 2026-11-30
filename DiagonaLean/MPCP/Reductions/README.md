```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Sonnet 4.6, Akhilesh Balaji
```
# `MPCP.Reductions`: Modified Post's Correspondence Problem Reductions
1. [`Halt ⪯_s MPCP`](#halt-_s-mpcp)

## `Halt ⪯_s MPCP`
Given a TM `tm` and input `w`, construct an MPCP instance `(startTile tm w, haltTiles tm)` such that `Halts tm w ↔ MPCP.Solvable (startTile tm w) (haltTiles tm)` (`halt_iff_mpcp`), subject to two side conditions of Hopcroft, Motwani and Ullman: `NoBlankWrites tm` (the transition function never writes a blank) and `NoLeftBoundary tm w` (no reachable configuration invokes a left-move at the left tape boundary).

### Proof sketch
#### Alphabet
The tape alphabet is extended to `Alpha Q S` with four constructors:

| Symbol | Notation | Meaning |
|---|---|---|
| `tape s` | `↟ₜs` | lifted tape symbol |
| `state q` | `↟ₛq` | TM state (marks head position) |
| `halt` | `h⊥` | halted-TM marker |
| `sep` | `#` | configuration separator |

#### Configuration Encoding
A running configuration `⟨some q, t⟩` is encoded as
```
t.left.reverse ++ [↟ₛq] ++ [↟ₜt.head] ++ t.right
```
with the state symbol placed immediately before the head symbol. A halted configuration `⟨none, t⟩` uses `h⊥` in place of the state symbol. Each configuration block is wrapped in `#…#` separators.

#### Tile Families
Five families of tiles are used:

| Tile | Top | Bottom | Role |
|---|---|---|---|
| `startTile tm w` | `[#]` | `# :: encodeCfg(initCfg) ++ [#]` | Seeds the bottom with the initial configuration |
| `copyTile tm a` | `[↟ₜa]` | `[↟ₜa]` | Copies an unchanged tape symbol |
| `sepTile tm` | `[#]` | `[#]` | Copies the configuration separator |
| Transition tiles | local window (top) | rewritten window (bot) | Advances the head by one TM step |
| `absorbLeftTile`, `absorbRightTile`, `finalTile` | none | none | Shrinks the halted encoding down to `[h⊥]` and closes the match |

The four transition tile constructors handle the four reachable TM-step cases:

| Case | Tile | Top | Bottom |
|---|---|---|---|
| No movement | `noMoveTile q a qNew w` | `[↟ₛq, ↟ₜa]` | `[stateMarker qNew, ↟ₜw]` |
| Right, interior | `rightMoveTile q a qNew w` | `[↟ₛq, ↟ₜa]` | `[↟ₜw, stateMarker qNew]` |
| Right, boundary | `rightMoveBoundaryTile q a qNew w` | `[↟ₛq, ↟ₜa, #]` | `[↟ₜw, stateMarker qNew, ↟ₜnone, #]` |
| Left, interior | `leftMoveTile q a qNew w b` | `[↟ₜb, ↟ₛq, ↟ₜa]` | `[stateMarker qNew, ↟ₜb, ↟ₜw]` |

where `stateMarker qNew = ↟ₛq'` if `qNew = some q'`, and `h⊥` if `qNew = none`.

`NoBlankWrites` ensures `w ≠ none` throughout, preventing blank-stripping degeneracy in Cslib's `BiTape`. `NoLeftBoundary` ensures the left-boundary case is never reached, so `leftMoveBoundaryTile` is omitted from `haltTiles`.

#### Simulation Invariant
Throughout a matching solution, the bottom string is one configuration ahead of the top:
```
bot = top ++ encodeCfg(next config) ++ [#]
```
The `startTile` establishes this offset with `top = [#]` and `bot = # :: encodeCfg(initCfg) ++ [#]`. Each TM step is realised by a canonical tile block whose `τ1` reproduces the current configuration block and whose `τ2` extends the bottom by the next configuration block.

#### Forward Direction (`mHasSolution_if_halt`)
Given a halting trace `initCfg →ⁿ ⟨none, tape⟩`, construct the solution by induction on `n`:

Base case (`n = 0`, already halted): apply `absorbAndFinish`, which iteratively absorbs tape symbols around `h⊥` using `absorbLeftTile` and `absorbRightTile`, then closes with `finalTile`. The matching invariant `τ1 = encodeHaltList ++ [#] ++ τ2` is proved by structural induction (`absorbAndFinish_matching`).

Inductive step: prepend the canonical step tile block for the current TM step (`stepTiles tm q t`) whose `τ1` reproduces the current configuration block and whose `τ2` produces the next. `stepTiles_subset_haltTiles` confirms membership; `NoLeftBoundary` discharges the left-boundary sub-case.

Unlike the other step sequences, `stepTilesLeftBoundary` is not a subsequence of `haltTiles`: following the one-sided tape of Hopcroft, Motwani and Ullman, `leftMoveBoundaryTile` is not in `haltTiles`. The forward direction is gated by `NoLeftBoundary`, which ensures the dispatcher (`stepTilesAux`) never enters the left-boundary branch in a reachable configuration.

#### Backward Direction (`halt_if_mHasSolution`)
A solution `A` may use the start tile again after its first occurrence, so the tiles of `A` come from `startTile :: haltTiles tm`. The proof keeps a queue of configurations still to be matched, each with a proof `initCfg →* c` that it is reachable, and inducts on a bound of `A.length` (`backward_aux`). Each step peels one canonical step block off `A`:
- `copy_prefix_forced`: the `liftTape L` prefix of `τ1 A` forces copy tiles for `L`.
- `copy_prefix_forced_state_lead`: before a state, the left tape forces copy tiles up to the state.
- `transition_forced`: the `↟ₛq :: ↟ₜa` lead forces a transition tile for `(q, a)`.
- `sep_forced`: the `#` lead forces `sepTile` or `startTile`; the start tile pushes a fresh `initCfg`, with the proof `refl`, onto the queue.

`noMove_step_forced`, `rightInterior_step_forced`, `rightBoundary_step_forced` and `leftInterior_step_forced` combine these for each kind of step. The right-boundary alternative (`rightMoveTile` vs `rightMoveBoundaryTile`) is resolved by `τ1_no_state_marker_then_sharp`: a `rightMoveTile` decomposition would expose `↟ₛq :: # :: …` in `τ1`, which never contains it. The halt-now sub-case (`qNew = none`, boundary) is handled directly by a single TM step.

The tiles are defined in `HaltToMPCP/Tiles.lean`, the forward direction is proved in `HaltToMPCP/Forward.lean` and the backward direction in `HaltToMPCP/Backward.lean`; `Halt_to_MPCP.lean` combines them into `halt_iff_mpcp`.

### Undecidability
`Halt_to_MPCP.lean` ends with `haltToMpcpNorm`, which normalizes the machine and input (`Foundations/Computability/Normalize/`) so that they meet the two side conditions, encodes the states as natural numbers (`Alpha.map`) and builds the MPCP instance; `halt_reducesto_mpcp_spec`, which gives `HaltProblem ⪯_s[haltToMpcpNorm]` the MPCP decision problem over the alphabet `Alpha ℕ Foundations.Computability.Normalize.Sym2`; and `MPCP.synthFromHalt`, which packages it. Renaming the states uses `mpcp_map_iff` (`AlphabetLift.lean`): an injective map on letters preserves and reflects MPCP solvability.

`SynthHardness.lean` lifts `MPCP.synthFromHalt`, the `SynthHaltReduction` over `Alpha ℕ Sym2`, along `mpcpFunctor` to any alphabet with two distinct letters `b0` and `b1` (`MPCP.synthFromHaltOver b0 b1 hne`) and to `Bool` (`MPCP.synthFromHaltBool`).

### Machine level
`haltToMpcpNorm` takes the machine itself, whose state type is arbitrary, so it is not a function between `Primcodable` types and says nothing about machines. `HaltCanon_to_MPCP.lean` builds the same instance from a transition table in the format of `rowsE` (`instOf`): it computes the transitions of the normalised machine from the table (`normTrN`, equal to `normTr` by `normTrN_eq`), and lists the tiles of `haltTiles` with each state `(q, c)` of the normalised machine renamed to `Nat.pair (encode q) (encode c)` (`stIdx`). The renamed tiles of `haltTiles` and the tiles of `stackN (rowsE M)` are the same set (`mem_stackN`), though in a different order, and solvability depends only on the set of tiles (`mpcp_congr`). So `M` halts on `w` iff the instance of its table on `w` is solvable (`halts_iff_mpcpN`). The same file reads the table off a canonical machine (`canonInst`, primitive recursive by `fun_prop`), which shares lookup and state numbers with the table of its machine (`SameTable`, `CanonTM.sameTable`). This gives the halting reduction `MPCP.fromHalt` (`Undecidable.lean`), lifted along `mpcpFunctor` to any alphabet with two distinct letters (`MPCP.fromHaltOver`), from which `MPCP.haltHard`, `MPCP.not_computablePred` and `MPCP.not_machineDecidable` follow over any nontrivial `Primcodable` alphabet.

/-
A fixture for `scripts/CheckLayering.lean`, which must reject it: `Foundations` reaches `PCP`
through `Synthetic`, by a `public import` and then a `meta import`. Not part of the library;
nothing imports it.
-/
module

public import DiagonaLean.Synthetic.Tactic

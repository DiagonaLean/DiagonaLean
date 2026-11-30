/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

/-! # Citations

Cites [a known entry][Known2000] and [a missing entry][Unknown2001].

/- A nested comment, after which the outer comment goes on. -/ Cites [another][Nested2002].
-/

/-- Indexing twice is not a citation: `xs[0][Key]`, and neither is the code below. -/
def second (xs : List (List Nat)) (j : Nat) : Nat := xs[0]![j]!

/-- A string that contains a comment opener. -/
def opener : String := "/-"

-- A line comment with a comment opener: /- here

/-! After the string and the line comment, citations are read again: [a missing entry][After2003].
-/

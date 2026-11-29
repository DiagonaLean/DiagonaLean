/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import Lean

/-! # Checking links and bibliography keys

Run by CI as `lake env lean --run scripts/CheckText.lean [ROOT]`, where `ROOT` is the repository
root and defaults to the current directory. It checks that

* every relative link `[text](path)` or `[text](path#anchor)` of a Markdown file points to an
  existing file or folder, and its anchor, when the target is a Markdown file, to a heading of it;
* every citation `[text][Key]` in a comment of a Lean file, or in a Markdown file that does not
  define `[Key]: ...` itself, names an entry of `ROOT/bibliography.bib`.

The anchor GitHub gives a heading is its text in lower case, with each space turned into `-` and
punctuation and symbols removed, so `` ## `Halt ⪯_s MPCP` `` gets `halt-_s-mpcp`; a repeated anchor
gets `-1`, `-2`, ... . `isRemovedFromAnchor` and `lowerForAnchor` approximate GitHub's Unicode
classes by ranges, which cover the characters of the library's headings.

Lines inside fenced code blocks are skipped, and so are folders whose name starts with `.` or ends
with `-fixture`. The fixture `scripts/text-fixture` breaks each rule and the check must reject it.
-/

open System

/-- GitHub removes `c` from a heading's anchor: `c` is ASCII punctuation other than `-` and `_`,
or a non-ASCII space, punctuation mark or symbol of the ranges below. -/
def isRemovedFromAnchor (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then !(c.isAlphanum || c == '-' || c == '_' || c == ' ') else
    -- Latin-1 punctuation and symbols, keeping the letters `ª µ º` and the numbers `¹ ² ³ ¼ ½ ¾`
    (0xA0 ≤ n && n ≤ 0xBF && ![0xAA, 0xB2, 0xB3, 0xB5, 0xB9, 0xBA, 0xBC, 0xBD, 0xBE].contains n) ||
    n == 0xD7 || n == 0xF7 ||
    -- general punctuation, then arrows, mathematical operators and technical symbols
    (0x2000 ≤ n && n ≤ 0x206F) || (0x2190 ≤ n && n ≤ 0x23FF) ||
    -- box drawing, shapes, dingbats, then mathematical symbols and arrows
    (0x2500 ≤ n && n ≤ 0x27BF) || (0x27C0 ≤ n && n ≤ 0x2BFF) ||
    -- CJK punctuation
    (0x3000 ≤ n && n ≤ 0x303F)

/-- The lower case of `c` for anchors: ASCII, Latin-1 and Greek capitals are lowered. -/
def lowerForAnchor (c : Char) : Char :=
  let n := c.toNat
  if (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7) || (0x391 ≤ n && n ≤ 0x3A9 && n != 0x3A2) then
    Char.ofNat (n + 0x20)
  else c.toLower

/-- The anchor GitHub gives a heading with text `text`, before repeats are numbered. -/
def slug (text : String) : String :=
  String.ofList <| (text.trimAscii.toString.toList.filter (!isRemovedFromAnchor ·)).map fun c =>
    if c == ' ' then '-' else lowerForAnchor c

/-- The fence of `line`, if it starts a fence: its character (`` ` `` or `~`), the length of its
run (at least three), and whether only spaces follow the run. Up to three spaces may precede it. -/
def fenceOf (line : String) : Option (Char × Nat × Bool) :=
  let indent := line.toList.takeWhile (· == ' ')
  let rest := line.toList.drop indent.length
  match rest.head? with
  | some c =>
    let run := rest.takeWhile (· == c)
    if indent.length ≤ 3 && (c == '`' || c == '~') && run.length ≥ 3 then
      some (c, run.length, (rest.drop run.length).all (· == ' '))
    else none
  | none => none

/-- Whether `line` closes a code block opened by the fence `opening`: a fence of the same character,
at least as long, with nothing after it. -/
def closes (opening : Char × Nat) (line : String) : Bool :=
  match fenceOf line with
  | some (c, n, bare) => c == opening.1 && n ≥ opening.2 && bare
  | none => false

/-- The lines of `text` outside fenced code blocks, numbered from `1`; fence lines are dropped. -/
def linesOutsideFences (text : String) : List (Nat × String) :=
  let numbered := (text.splitOn "\n").zipIdx.map fun (l, i) => (i + 1, l)
  let step := fun ((fence, acc) : Option (Char × Nat) × List (Nat × String))
      ((i, l) : Nat × String) =>
    match fence with
    | some f => (if closes f l then none else some f, acc)
    | none =>
      match fenceOf l with
      | some (c, n, _) => (some (c, n), acc)
      | none => (none, (i, l) :: acc)
  (numbered.foldl step (none, [])).2.reverse

/-- The text of the heading `line`, if it is an ATX heading `# ...` to `###### ...`. -/
def headingText (line : String) : Option String :=
  let hashes := line.toList.takeWhile (· == '#')
  let rest := line.toList.drop hashes.length
  if 1 ≤ hashes.length && hashes.length ≤ 6 && rest.head? == some ' ' then
    some (String.ofList rest)
  else none

/-- The anchors of the headings of the Markdown text `text`, with repeats numbered. -/
def anchors (text : String) : List String :=
  let slugs := (linesOutsideFences text).filterMap fun (_, l) => (headingText l).map slug
  let step := fun ((seen, acc) : List String × List String) (s : String) =>
    let k := seen.count s
    (s :: seen, (if k == 0 then s else s!"{s}-{k}") :: acc)
  (slugs.foldl step ([], [])).2

/-- `line` without its inline code spans `` `...` ``, whose text is not Markdown. -/
def outsideCodeSpans (line : String) : String :=
  "".intercalate ((line.splitOn "`").zipIdx.filterMap fun (s, i) => if i % 2 == 0 then s else none)

/-- The targets of the inline links `[text](target)` of `line`, outside code spans. -/
def linkTargets (line : String) : List String :=
  (((outsideCodeSpans line).splitOn "](").drop 1).map fun after =>
    String.ofList (after.toList.takeWhile fun c => c != ')' && c != ' ')

/-- Whether `target` is a link to another site. -/
def isExternal (target : String) : Bool :=
  ["http://", "https://", "mailto:"].any (target.startsWith ·)

/-- `path` with the directory `root` removed from its front. -/
def relativeTo (root path : FilePath) : FilePath :=
  ⟨(path.toString.drop (root.toString.length + 1)).toString⟩

/-- The value of the hexadecimal digit `c`, if it is one. -/
def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- The UTF-8 bytes of `cs` with every `%XX` replaced by the byte it encodes. -/
def percentBytes : List Char → List UInt8
  | '%' :: h :: l :: rest =>
    match hexValue h, hexValue l with
    | some a, some b => (16 * a + b).toUInt8 :: percentBytes rest
    | _, _ => '%'.toString.toUTF8.toList ++ percentBytes (h :: l :: rest)
  | c :: rest => c.toString.toUTF8.toList ++ percentBytes rest
  | [] => []

/-- `s` with its percent-encoded bytes decoded, as GitHub decodes link targets, or `s` itself if
the result is not UTF-8. -/
def percentDecode (s : String) : String :=
  (String.fromUTF8? ⟨(percentBytes s.toList).toArray⟩).getD s

/-- The error of the link to `target` on line `i` of the Markdown file `file`, if it is broken. -/
def linkError (root file : FilePath) (i : Nat) (target : String) : IO (Option String) := do
  if target.isEmpty || isExternal target then return none
  let (path, anchor) := match (percentDecode target).splitOn "#" with
    | [p] => (p, none)
    | p :: a => (p, some ("#".intercalate a))
    | [] => (target, none)
  let dest := if path.isEmpty then file else (file.parent.getD "." / path)
  let at_ := s!"{relativeTo root file}:{i}"
  unless ← dest.pathExists do
    return some s!"{at_}: broken link `{target}`: no file {path}"
  match anchor with
  | some a =>
    if dest.extension != some "md" then return none
    if (anchors (← IO.FS.readFile dest)).contains a then return none
    return some s!"{at_}: broken link `{target}`: no heading with anchor `{a}`"
  | none => return none

/-- The keys `Key` of the citations `[text][Key]` in `line`, outside code spans. A key has at least
two characters and a letter, so indexing such as `xs[i][j]` or `m[0][1]` is not a citation. -/
def citedKeys (line : String) : List String :=
  (((outsideCodeSpans line).splitOn "][").drop 1).filterMap fun after =>
    let key := after.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '-' || c == ':'
    if key.length ≥ 2 && key.any Char.isAlpha &&
        (after.toList.drop key.length).head? == some ']' then
      some (String.ofList key)
    else none

/-- What the scanner of `commentChars` is reading outside block comments. -/
inductive Scan where
  /-- Code. -/
  | code
  /-- A string literal, after its opening quote. -/
  | str
  /-- A line comment `-- ...`, up to the end of the line. -/
  | line

/-- The characters of `cs` inside block comments `/- ... -/`, which nest, where `depth` is the
current nesting depth and `mode` what is read outside them; the line breaks are kept, so lines
keep their numbers. Outside comments, string literals (with escapes), the character literal `'"'`
and line comments are skipped, so that a comment opener inside them opens no comment. -/
def commentChars : List Char → Nat → Scan → List Char → List Char
  | '\n' :: rest, depth, .line, acc => commentChars rest depth .code ('\n' :: acc)
  | _ :: rest, depth, .line, acc => commentChars rest depth .line acc
  | '\\' :: _ :: rest, depth, .str, acc => commentChars rest depth .str acc
  | '"' :: rest, depth, .str, acc => commentChars rest depth .code acc
  | '\n' :: rest, depth, .str, acc => commentChars rest depth .str ('\n' :: acc)
  | _ :: rest, depth, .str, acc => commentChars rest depth .str acc
  | '/' :: '-' :: rest, depth, .code, acc => commentChars rest (depth + 1) .code (' ' :: acc)
  | '-' :: '/' :: rest, depth + 1, .code, acc => commentChars rest depth .code (' ' :: acc)
  | '\'' :: '"' :: '\'' :: rest, 0, .code, acc => commentChars rest 0 .code acc
  | '"' :: rest, 0, .code, acc => commentChars rest 0 .str acc
  | '-' :: '-' :: rest, 0, .code, acc => commentChars rest 0 .line acc
  | c :: rest, depth, .code, acc =>
    commentChars rest depth .code (if depth > 0 || c == '\n' then c :: acc else acc)
  | [], _, _, acc => acc.reverse

/-- The keys defined in the Markdown lines `lines` by reference definitions `[Key]: ...`. -/
def definedKeys (lines : List (Nat × String)) : List String :=
  lines.filterMap fun (_, l) =>
    match l.splitOn "]:" with
    | first :: _ :: _ => if first.startsWith "[" then some (first.drop 1).toString else none
    | _ => none

/-- The keys of the entries `@type{Key, ...` of the BibTeX text `text`. -/
def bibKeys (text : String) : List String :=
  (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "@" then
      match l.splitOn "{" with
      | _ :: rest :: _ => some (rest.splitOn ",").head!.trimAscii.toString
      | _ => none
    else none

/-- The errors of the citations in the numbered lines `lines` of `file` whose keys are not
in `keys` or `defined`. -/
def citationErrors (root file : FilePath) (keys defined : List String)
    (lines : List (Nat × String)) : Array String :=
  lines.foldl (init := #[]) fun errors (i, l) =>
    (citedKeys l).foldl (init := errors) fun errors k =>
      if keys.contains k || defined.contains k then errors else
        errors.push s!"{relativeTo root file}:{i}: citation `{k}` is not in bibliography.bib"

/-- Whether the walk from `root` enters the folder `dir`: always for `root`, and otherwise not for
`.lake`, `.git` and other hidden folders, nor for fixtures. -/
def enters (root dir : FilePath) : IO Bool := do
  let name := dir.fileName.getD ""
  return dir == root || (!name.startsWith "." && !name.endsWith "-fixture")

/-- The errors of the Markdown file `file`, given the bibliography keys `keys`. -/
def markdownErrors (root file : FilePath) (keys : List String) : IO (Array String) := do
  let lines := linesOutsideFences (← IO.FS.readFile file)
  let mut errors := citationErrors root file keys (definedKeys lines) lines
  for (i, l) in lines do
    for target in linkTargets l do
      if let some e ← linkError root file i target then
        errors := errors.push e
  return errors

/-- The errors of the Lean file `file`, given the bibliography keys `keys`. -/
def leanErrors (root file : FilePath) (keys : List String) : IO (Array String) := do
  let comments := String.ofList (commentChars (← IO.FS.readFile file).toList 0 .code [])
  let lines := (comments.splitOn "\n").zipIdx.map fun (l, i) => (i + 1, l)
  return citationErrors root file keys [] lines

/-- Checks the repository at the root given as the first argument, prints every error, and returns
`1` if there is one. -/
def main (args : List String) : IO UInt32 := do
  let root : FilePath := args.headD "."
  let bib := root / "bibliography.bib"
  let keys ← if ← bib.pathExists then pure (bibKeys (← IO.FS.readFile bib)) else pure []
  let files := (← root.walkDir (enters root)).qsort (·.toString < ·.toString)
  let md := files.filter (·.extension == some "md")
  let lean := files.filter (·.extension == some "lean")
  let mut errors := #[]
  for f in md do
    errors := errors ++ (← markdownErrors root f keys)
  for f in lean do
    errors := errors ++ (← leanErrors root f keys)
  for e in errors do
    IO.println e
  if errors.isEmpty then
    IO.println s!"check_text: links of {md.size} Markdown files and citations of {lean.size} Lean \
      files checked against {keys.length} bibliography entries"
    return 0
  IO.println s!"check_text: {errors.size} errors"
  return 1

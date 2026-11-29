# Text fixture

`scripts/CheckText.lean` must reject this tree; `scripts/check-text-fixture.sh` checks that it reports each broken link and citation below, and nothing on the lines marked as valid.

## Valid

Links to [a file](Doc.md), [a heading](Doc.md#a-heading), [its repeat](Doc.md#a-heading-1), [a heading with a symbol](Doc.md#halt-_s-x), [this file](#text-fixture), [a folder](sub) and [another site](https://example.com). A link in code, `[x](nowhere.md)`, is not checked. Citations of [an entry][Known2000] and of [a reference defined here][Local].

[Local]: https://example.com

```
[a link in a fenced block](nowhere.md)
```

## Broken

Links to [a missing file](missing.md), [a missing heading](Doc.md#no-such-heading) and [an anchor with the symbol kept](Doc.md#halt-ₘ-x). A citation of [a missing entry][Unknown1999].

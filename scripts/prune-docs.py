#!/usr/bin/env python3
"""Remove whole packages (e.g. Mathlib) from a doc-gen4 output directory.

    prune-docs.py DOC_DIR [ROOT ...]

doc-gen4 renders every module that the library imports. For each ROOT (a top-level module name such
as `Mathlib`) this removes again

  * `ROOT.html` and the `ROOT/` directory,
  * its entry in the module tree of the sidebar (`navbar.html`),
  * its entries in the search index (`declarations/declaration-data.bmp`, which is JSON) and the
    per-module `declarations/declaration-data-ROOT*.bmp` files.

Links from the remaining pages into the removed ones are left as they are. The website redirects
`/docs/ROOT/...` to the hosted documentation of that package (see `vercel.json` in the website repo),
so they keep working. Running this twice, or on a directory without ROOT, changes nothing.

Standard library only.
"""

import json
import re
import shutil
import sys
from pathlib import Path


def in_root(module: str, root: str) -> bool:
    return module == root or module.startswith(root + ".")


def prune_pages(doc: Path, root: str) -> int:
    """Delete ROOT.html and the ROOT/ tree; returns the number of files removed."""
    removed = 0
    page = doc / f"{root}.html"
    if page.is_file():
        page.unlink()
        removed += 1
    tree = doc / root
    if tree.is_dir():
        removed += sum(1 for p in tree.rglob("*") if p.is_file())
        shutil.rmtree(tree)
    return removed


TOKEN = re.compile(r"<details\b|</details>")


def prune_navbar(doc: Path, root: str) -> bool:
    """Cut the top-level `<details>` node of ROOT out of navbar.html."""
    navbar = doc / "navbar.html"
    html = navbar.read_text(encoding="utf-8")
    start = re.search(
        rf'<details class="nav_sect" data-path="\./{re.escape(root)}\.html"[^>]*>', html
    )
    if not start:
        return False
    depth = 0
    for tok in TOKEN.finditer(html, start.start()):
        depth += 1 if tok.group().startswith("<details") else -1
        if depth == 0:
            navbar.write_text(html[: start.start()] + html[tok.end():], encoding="utf-8")
            return True
    raise SystemExit(f"{navbar}: unbalanced <details> around {root}")


def prune_index(doc: Path, roots: list[str]) -> tuple[int, int]:
    """Drop the roots' modules and declarations from the search index; returns (before, after)."""
    for root in roots:
        for f in (doc / "declarations").glob(f"declaration-data-{root}*.bmp"):
            if in_root(f.name[len("declaration-data-"):-len(".bmp")], root):
                f.unlink()

    index_file = doc / "declarations" / "declaration-data.bmp"
    if not index_file.is_file():
        return 0, 0
    index = json.loads(index_file.read_text(encoding="utf-8"))

    def pruned_link(link: str) -> bool:
        return any(link.startswith((f"./{r}/", f"./{r}.html")) for r in roots)

    decls = index["declarations"]
    gone = {name for name, d in decls.items() if pruned_link(d["docLink"])}
    gone_modules = {m for m in index["modules"] if any(in_root(m, r) for r in roots)}

    out = {
        "declarations": {n: d for n, d in decls.items() if n not in gone},
        # these hold declaration names, which the page scripts look up in `declarations`
        "instances": {c: [i for i in xs if i not in gone]
                      for c, xs in index["instances"].items() if c not in gone},
        "modules": {m: {**v, "importedBy": [i for i in v["importedBy"] if i not in gone_modules]}
                    for m, v in index["modules"].items() if m not in gone_modules},
        "instancesFor": {t: [i for i in xs if i not in gone]
                         for t, xs in index["instancesFor"].items() if t not in gone},
    }
    index_file.write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    return len(decls), len(out["declarations"])


def main(argv: list[str]) -> None:
    if not argv:
        sys.exit(__doc__)
    doc, roots = Path(argv[0]), argv[1:]
    if not roots:
        print("prune-docs: nothing to prune")
        return
    if not (doc / "index.html").is_file() or not (doc / "navbar.html").is_file():
        sys.exit(f"prune-docs: {doc} does not look like a doc-gen4 output directory")
    for root in roots:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", root):
            sys.exit(f"prune-docs: '{root}' is not a top-level module name")

    for root in roots:
        files = prune_pages(doc, root)
        in_nav = prune_navbar(doc, root)
        print(f"prune-docs: {root}: removed {files} files" + (", sidebar entry" if in_nav else ""))
    before, after = prune_index(doc, roots)
    if before:
        print(f"prune-docs: search index: {before} -> {after} declarations")


if __name__ == "__main__":
    main(sys.argv[1:])

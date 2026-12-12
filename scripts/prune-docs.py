#!/usr/bin/env python3
"""Replace the pages of dependencies in a doc-gen4 output directory by links to their hosted docs.

    prune-docs.py DOC_DIR --keep ROOT[,ROOT...] [ROOT=URL ...] [--website-theme]

For each `ROOT=URL` (ROOT a top-level
module name such as `Mathlib`, URL the address of the doc-gen4 site that hosts it) this

  * deletes `ROOT.html` and the `ROOT/` directory,
  * cuts its entry out of the module tree of the sidebar (`navbar.html`),
  * drops its entries from the search index (`declarations/declaration-data.bmp`, which is JSON)
    and the per-module `declarations/declaration-data-ROOT*.bmp` files,
  * rewrites every link of the remaining pages into ROOT to point into URL.

It then fails if a top-level module outside the `--keep` list is still in the output, so a new
dependency is linked to its hosted docs instead of hosted here. Running this twice changes nothing.

Standard library only.
"""

import json
import re
import shutil
import sys
from pathlib import Path

ROOT_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TOKEN = re.compile(r"<details\b|</details>")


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


def is_pruned_link(link: str, roots: list[str]) -> bool:
    return any(link.startswith((f"./{r}/", f"./{r}.html")) for r in roots)


def prune_index(doc: Path, roots: list[str]) -> tuple[int, int, set[str]]:
    """Drop the roots' modules and declarations from the search index.

    Returns the number of declarations before and after, and the modules left."""
    for root in roots:
        for f in (doc / "declarations").glob(f"declaration-data-{root}*.bmp"):
            if in_root(f.name[len("declaration-data-"):-len(".bmp")], root):
                f.unlink()

    index_file = doc / "declarations" / "declaration-data.bmp"
    index = json.loads(index_file.read_text(encoding="utf-8"))

    decls = index["declarations"]
    gone = {name for name, d in decls.items() if is_pruned_link(d["docLink"], roots)}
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
    index_file.write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")),
                          encoding="utf-8")
    return len(decls), len(out["declarations"]), set(out["modules"])


def relink_pages(doc: Path, urls: dict[str, str], website_theme: bool) -> int:
    """Point the links of every page into a pruned root at its hosted docs.

    doc-gen4 writes a link to module `A.B` as `href="<site root>A/B.html#decl"`, where the site
    root is `./` after one `../` per directory level. Returns the number of links changed."""
    alternatives = "|".join(re.escape(r) for r in urls)
    link = re.compile(rf'(href|src)="(?:\.\./)*\./({alternatives})(/|\.html)')
    changed = 0
    for page in doc.rglob("*.html"):
        html = page.read_text(encoding="utf-8")
        new, n = html, 0
        if urls:
            new, n = link.subn(lambda m: f'{m[1]}="{urls[m[2]]}{m[2]}{m[3]}', html)
        if website_theme and 'src="/docs-theme/docs.js"' not in new:
            tags = ('<link rel="stylesheet" href="/docs-theme/docs.css">'
                    '<script src="/docs-theme/docs.js"></script>')
            new = new.replace("</head>", tags + "</head>", 1)
        if new != html:
            page.write_text(new, encoding="utf-8")
            changed += n
    return changed


def parse_args(argv: list[str]) -> tuple[Path, set[str], dict[str, str]]:
    if len(argv) < 3 or argv[1] != "--keep":
        sys.exit(__doc__)
    doc, keep, urls = Path(argv[0]), set(argv[2].split(",")), {}
    for spec in argv[3:]:
        root, sep, url = spec.partition("=")
        if not sep or not ROOT_NAME.fullmatch(root) or not url.startswith("https://"):
            sys.exit(f"prune-docs: '{spec}' is not ROOT=https://...")
        urls[root] = url if url.endswith("/") else url + "/"
    return doc, keep, urls


def main(argv: list[str]) -> None:
    website_theme = argv[-1:] == ["--website-theme"]
    doc, keep, urls = parse_args(argv[:-1] if website_theme else argv)
    if not (doc / "index.html").is_file() or not (doc / "navbar.html").is_file():
        sys.exit(f"prune-docs: {doc} does not look like a doc-gen4 output directory")

    index_file = doc / "declarations" / "declaration-data.bmp"
    if not index_file.is_file():
        sys.exit(f"prune-docs: missing search index: {index_file}")

    roots = list(urls)
    for root in roots:
        files = prune_pages(doc, root)
        in_nav = prune_navbar(doc, root)
        print(f"prune-docs: {root}: removed {files} files" + (", sidebar entry" if in_nav else ""))
    before, after, modules = prune_index(doc, roots)
    if before:
        print(f"prune-docs: search index: {before} -> {after} declarations")
    print(f"prune-docs: {relink_pages(doc, urls, website_theme)} links now point to hosted docs")

    hosted = sorted({m.split(".")[0] for m in modules} - keep)
    if hosted:
        sys.exit("prune-docs: no hosted docs given for " + ", ".join(hosted)
                 + "; add ROOT=URL for each")


if __name__ == "__main__":
    main(sys.argv[1:])

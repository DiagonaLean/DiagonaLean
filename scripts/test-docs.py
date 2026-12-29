#!/usr/bin/env python3
"""Check the built API site and the pruner's missing-index diagnostic."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class DocsTest(unittest.TestCase):
    def test_project_index(self):
        site = ROOT / "docbuild/.lake/build/doc"
        index = json.loads((site / "declarations/declaration-data.bmp").read_text())
        sources = [ROOT / "DiagonaLean.lean", *(ROOT / "DiagonaLean").rglob("*.lean")]
        modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}
        self.assertEqual(modules, set(index["modules"]))
        self.assertTrue(index["declarations"])
        for name in modules:
            self.assertTrue((site / index["modules"][name]["url"]).is_file(), name)

    def test_dependency_links(self):
        site = ROOT / "docbuild/.lake/build/doc/DiagonaLean"
        for module, host, decl in [
            ("Grammars/AmbigCFG/AlphabetLift", "leanprover-community.github.io/mathlib4_docs",
             "Primcodable"),
            ("Rewriting/BetaConv/Basic", "api.cslib.io/docs",
             "Cslib.LambdaCalculus.LocallyNameless.Untyped.Term"),
        ]:
            with self.subTest(module=module):
                html = (site / f"{module}.html").read_text()
                self.assertRegex(html, rf'href="https://{re.escape(host)}/[^"]*#{re.escape(decl)}"')

    def test_missing_index_preserves_site(self):
        with tempfile.TemporaryDirectory() as tmp:
            doc = Path(tmp)
            for page in ("index.html", "navbar.html", "Mathlib.html"):
                (doc / page).touch()
            result = subprocess.run(
                [sys.executable, ROOT / "scripts/prune-docs.py", doc, "--keep", "DiagonaLean",
                 "Mathlib=https://example.org/"], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing search index", result.stderr)
            self.assertTrue((doc / "Mathlib.html").is_file())


if __name__ == "__main__":
    unittest.main()

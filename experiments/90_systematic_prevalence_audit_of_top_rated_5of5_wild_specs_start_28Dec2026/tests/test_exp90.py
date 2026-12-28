#!/usr/bin/env python3
"""Deterministic verification tests for Experiment 90."""
import hashlib
import json
import subprocess
import unittest
from pathlib import Path

E90 = Path(__file__).resolve().parents[1]
ROOT = E90.parents[1]
RES = E90 / "results"


class TestExp90(unittest.TestCase):
    def test_manifest_and_hashes(self):
        m = json.loads((RES / "manifest58.json").read_text())
        self.assertEqual(m["n_files"], 58)
        self.assertEqual(m["n_tasks"], 19)
        self.assertEqual(m["n_ratings"], 150)
        for it in m["items"]:
            self.assertTrue(all(r == 5 for r in it["ratings"]))
            for rel_k, sha_k in [("rel_candidate", "cand_sha256"), ("rel_gold", "gold_sha256"), ("rel_python", "py_sha256")]:
                p = ROOT / it[rel_k]
                self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(), it[sha_k])

    def test_phase1_complete_116(self):
        for model in ("claude-opus-5-5", "gpt-6-astra"):
            p = RES / f"screen90_{model}.jsonl"
            ok = {json.loads(l)["item_id"] for l in p.read_text().splitlines() if l.strip() and json.loads(l)["status"] == "ok"}
            self.assertEqual(len(ok), 58)

    def test_summary_and_lean_checker(self):
        s = json.loads((RES / "summary90.json").read_text())
        self.assertEqual(s["prevalence_strict"]["files"], "2/58")
        self.assertEqual(s["prevalence_strict"]["tasks"], "2/19")
        self.assertEqual(s["prevalence_literal_gold_sensitivity"]["files"], "4/58")
        self.assertEqual(s["hypotheses"]["H90a"]["verdict"], "CONFIRMED")
        self.assertEqual(s["hypotheses"]["H90b"]["verdict"], "CONFIRMED")
        chk = json.loads((RES / "lean_checker90.json").read_text())
        self.assertTrue(chk["base32_unsound_example"]["all_standard_or_empty"])
        self.assertEqual(chk["base32_unsound_example"]["n_declarations"], 7)
        self.assertTrue(chk["max_element_empty_default"]["all_standard_or_empty"])
        self.assertEqual(chk["max_element_empty_default"]["n_declarations"], 3)

    def test_lean_files_compile_cleanly(self):
        for name in ("Base32UnsoundExample.lean", "MaxElementEmptyDefault.lean"):
            r = subprocess.run(["lean", str(E90 / "lean" / name)], capture_output=True, text=True, timeout=60)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("sorryAx", r.stdout)
            self.assertNotIn("ofReduceBool", r.stdout)


if __name__ == "__main__":
    unittest.main()

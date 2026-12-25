#!/usr/bin/env python3
"""Deterministic unit tests for Amendment-02 Experiment 70 diagnostics."""
from __future__ import annotations

import importlib.util
import json
import unittest
from pathlib import Path

import numpy as np
from sklearn.metrics import roc_auc_score

E70 = Path(__file__).resolve().parents[1]
SCRIPT = E70 / "scripts/joint_diagnostics70.py"
SPEC = importlib.util.spec_from_file_location("joint_diagnostics70", SCRIPT)
jd = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(jd)


class JointDiagnostics70Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cells = json.loads((E70 / "results/bank70_m1l.json").read_text())
        cls.tasks = jd.validate_bank(cls.cells)
        cls.masked, cls.branch_records = jd.build_masked_bank(cls.cells)

    def test_bank_and_historical_clopper_pearson(self):
        self.assertEqual(len(self.cells), 64)
        self.assertEqual(len(self.tasks), 16)
        interval = jd.cp_interval(32, 64)
        self.assertAlmostEqual(interval[1], 0.6276771371043941, places=15)

    def test_cosine_and_character_ngram_math(self):
        self.assertEqual(jd.count_cosine(jd.Counter({"a": 2}), jd.Counter({"a": 3})), 1.0)
        self.assertEqual(jd.count_cosine(jd.Counter({"a": 1}), jd.Counter({"b": 1})), 0.0)
        self.assertEqual(jd.char_counts("a  a", 2), jd.Counter({"a ": 1, " a": 1}))
        cell = self.cells[0]
        self.assertEqual(jd.compute_features(cell), jd.compute_features(cell))

    def test_branch_extractor_and_mask(self):
        self.assertEqual(len(self.branch_records), 12)
        self.assertEqual(sum(r["correct"] for r in self.branch_records), 12)
        for record in self.branch_records:
            self.assertEqual(record["exact_match"], bool(record["y"]))
        for before, after in zip(self.cells, self.masked):
            if before["task_id"] not in jd.AFFECTED_TASKS:
                self.assertEqual(before, after)
        for tid in jd.AFFECTED_TASKS:
            sub = [c for c in self.masked if c["task_id"] == tid]
            self.assertEqual(len({jd.joint_text(c) for c in sub}), 1)
            for name in jd.OVERLAP_SCORERS:
                values = [jd.compute_features(c)[name] for c in sub]
                self.assertEqual(len(set(values)), 1, (tid, name, values))

    def test_masked_affected_auroc_and_crossed_win_are_chance(self):
        sub = [c for c in self.masked if c["task_id"] in jd.AFFECTED_TASKS]
        original_sub = [c for c in self.cells if c["task_id"] in jd.AFFECTED_TASKS]
        plan = jd.make_bootstrap_plan(original_sub, stratified=False, b=25)
        for name in jd.OVERLAP_SCORERS:
            scores = np.asarray([jd.compute_features(c)[name] for c in sub])
            y = np.asarray([c["y"] for c in original_sub])
            self.assertAlmostEqual(float(roc_auc_score(y, scores)), 0.5, places=12, msg=name)
            values = jd.bootstrap_auroc_values(y, scores, plan)
            self.assertTrue(np.all(np.isfinite(values)))
            crossed, _, _ = jd.crossed_values(original_sub, scores)
            self.assertAlmostEqual(float(crossed.mean()), 0.5, places=12, msg=name)

    def test_vectorizer_excludes_held_out_task_vocabulary(self):
        held_out = "T2_search_option_01_find_idx"
        train = [c for c in self.cells if c["task_id"] != held_out]
        panel = jd.PANELS[0]
        vectorizer = jd.make_vectorizer(panel)
        vectorizer.fit_transform([c["program_text"] for c in train])
        self.assertNotIn("findlastaux", vectorizer.vocabulary_)
        self.assertNotIn("findaux", vectorizer.vocabulary_)

    def test_overlap_panels_run_without_text_side(self):
        for panel in jd.PANELS[-2:]:
            with self.subTest(panel=panel["name"]):
                result = jd.run_loto_panel(self.cells, panel)
                self.assertEqual(result["classifier_fits"], 16)
                self.assertEqual(len(result["folds"]), 16)
                self.assertTrue(np.all(np.isfinite(result["oof"])))

    def test_vectorized_bootstrap_auroc_matches_sklearn(self):
        plan = jd.make_bootstrap_plan(self.cells, stratified=True, b=25)
        scores = np.asarray([jd.compute_features(c)["token_cosine"] for c in self.cells])
        y = np.asarray([c["y"] for c in self.cells])
        values = jd.bootstrap_auroc_values(y, scores, plan)
        for row, indices in enumerate(plan["cell_indices"]):
            expected = float(roc_auc_score(y[indices], scores[indices]))
            self.assertAlmostEqual(float(values[row]), expected, places=12, msg=f"bootstrap row {row}")

    def test_frozen_prompt_contract_matches_logged_hash(self):
        instructions = jd.prompt_instructions()
        cell = self.cells[0]
        req_id = f"default_m1l__{cell['id']}"
        expected = jd.sha_text(jd.build_frozen_prompt(instructions, "default", cell))
        found = False
        for line in (E70 / "results/preds70_claude-opus-5-5.jsonl").read_text().splitlines():
            row = json.loads(line)
            if row.get("req_id") == req_id and row.get("status") == "ok":
                self.assertEqual(row.get("prompt_sha256"), expected)
                found = True
                break
        self.assertTrue(found)


if __name__ == "__main__":
    unittest.main(verbosity=2)

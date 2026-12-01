"""Unit tests for Phase 0 nested-CV helpers (no full 5-fold refit)."""
from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path

import numpy as np

EXP = Path(__file__).resolve().parents[1]
ROOT = EXP.parents[1]
sys.path.insert(0, str(ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/scripts"))
SPEC = importlib.util.spec_from_file_location("run_nested_cv", EXP / "scripts/run_nested_cv.py")
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


class NestedHelperTests(unittest.TestCase):
    def test_h4_struct_drops_all_h2_and_h3(self) -> None:
        self.assertEqual(
            MOD.H4_STRUCT_FEATURES,
            ["h4_astra", "h4_argon", "h4_opus", "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity"],
        )
        MOD.assert_h2_free(MOD.H4_STRUCT_FEATURES)
        MOD.assert_h2_free(MOD.FG8_DKEYS + MOD.FG8_FKEYS + ["thm_ratio"])
        with self.assertRaisesRegex(RuntimeError, "H2/H3"):
            MOD.assert_h2_free(["h4_astra", "astra"])
        with self.assertRaisesRegex(RuntimeError, "H2/H3"):
            MOD.assert_h2_free(["h2_opus"])
        with self.assertRaisesRegex(RuntimeError, "H2/H3"):
            MOD.assert_h2_free(["h4_astra", "is_new"])

    def test_fg8_plus_thm_ratio_is_fg8_plus_one_column(self) -> None:
        self.assertEqual(MOD.FG8_THM_FKEYS, MOD.FG8_FKEYS + ["thm_ratio"])
        self.assertNotIn("thm_ratio", MOD.FG8_FKEYS)

    def test_snapshot_counts_and_published_baselines(self) -> None:
        D = MOD.load_exp29()
        self.assertEqual(D["n"], 175)
        self.assertEqual(len(set(D["task"])), 50)
        self.assertEqual(int(D["C"].sum()), 445)
        self.assertEqual(sorted(set(D["cv5_fold"].tolist())), [0, 1, 2, 3, 4])
        Qconst = MOD.foldwise_set_aware_constant(D)
        Qcand = MOD.load_candidate_q(D["item"])
        const_rps = float(MOD.rps(D["P"], Qconst).mean())
        cand_rps = float(MOD.rps(D["P"], Qcand).mean())
        self.assertAlmostEqual(const_rps, 0.1186, places=4)
        self.assertAlmostEqual(cand_rps, 0.0684, places=4)
        # No task leakage: each fold's constant is built from the other 40 tasks only.
        for fold in range(5):
            te = set(D["task"][D["cv5_fold"] == fold].tolist())
            tr = set(D["task"][D["cv5_fold"] != fold].tolist())
            self.assertTrue(te.isdisjoint(tr))
            self.assertEqual(len(te), 10)
            self.assertEqual(len(tr), 40)

    def test_pack_metrics_and_bootstrap_are_seeded(self) -> None:
        D = MOD.load_exp29()
        Q = MOD.load_candidate_q(D["item"])
        a = MOD.pack_metrics(D["P"], Q, D["task"], D["set"], draws=200, seed=20261127)
        b = MOD.pack_metrics(D["P"], Q, D["task"], D["set"], draws=200, seed=20261127)
        c = MOD.pack_metrics(D["P"], Q, D["task"], D["set"], draws=200, seed=20261128)
        self.assertEqual(a["cohorts"]["pooled"]["RPS"], b["cohorts"]["pooled"]["RPS"])
        self.assertNotEqual(a["cohorts"]["pooled"]["RPS"]["ci95"], c["cohorts"]["pooled"]["RPS"]["ci95"])
        # Old and new cohorts both exist.
        self.assertEqual(a["cohorts"]["old"]["n_artifacts"], 75)
        self.assertEqual(a["cohorts"]["new"]["n_artifacts"], 100)

    def test_strict_beats_requires_ci_below_zero(self) -> None:
        good = {"dRPS": {"point": -0.05, "ci95": [-0.07, -0.03], "p_ge0": 0.0001}}
        bad = {"dRPS": {"point": -0.05, "ci95": [-0.07, 0.002], "p_ge0": 0.03}}
        self.assertTrue(MOD.bool_beats_rps(good))
        self.assertFalse(MOD.bool_beats_rps(bad))

    def test_works_rule_fails_if_ce_worsens(self) -> None:
        paired = {"dRPS": {"point": -0.05, "ci95": [-0.07, -0.03], "p_ge0": 0.0001}}
        prim = {"CE": {"point": 1.2}, "TVD": {"point": 0.3}}
        other = {"CE": {"point": 1.0}, "TVD": {"point": 0.4}}
        self.assertEqual(MOD.works_vs(paired, prim, other), "not_found")
        prim2 = {"CE": {"point": 0.9}, "TVD": {"point": 0.3}}
        self.assertEqual(MOD.works_vs(paired, prim2, other), "works")


if __name__ == "__main__":
    unittest.main()

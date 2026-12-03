"""Unit tests for Experiment 42 leave-one-judge-out and leave-one-feature-out ablation."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp42Ablation(unittest.TestCase):
    def test_ablation_feature_lists_are_exact_subsets(self):
        import run_exp42_ablation as m

        full = list(m.FULL_FEATURES)
        self.assertEqual(
            full,
            [
                "astra", "opus", "h4_astra", "h4_argon", "h4_opus",
                "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
            ],
        )
        specs = m.build_ablation_menu()
        self.assertEqual(specs["full_candidate_fsc_v1"]["features"], full)
        for col in full:
            key = f"drop_{col}"
            self.assertIn(key, specs)
            self.assertEqual(len(specs[key]["features"]), 8)
            self.assertNotIn(col, specs[key]["features"])

        self.assertEqual(
            specs["drop_family_astra"]["features"],
            [c for c in full if c not in ("astra", "h4_astra")],
        )
        self.assertEqual(
            specs["drop_family_opus"]["features"],
            [c for c in full if c not in ("opus", "h4_opus")],
        )
        self.assertEqual(
            specs["drop_all_4_structural"]["features"],
            ["astra", "opus", "h4_astra", "h4_argon", "h4_opus"],
        )
        self.assertEqual(
            specs["drop_all_5_judges"]["features"],
            ["thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity"],
        )

    def test_full_refit_reproduces_published_candidate_fsc_v1(self):
        import run_exp42_ablation as m

        m.verify_pins()
        D, fold_specs, Q_pub = m.load_panel_and_specs()
        Q_refit, fold_logs = m.refit_oof_with_recorded_specs(D, fold_specs, list(m.FULL_FEATURES))
        max_cell_diff = float(np.max(np.abs(Q_refit - Q_pub)))
        rps_diff = float(abs(m.rps(D["P"], Q_refit).mean() - m.rps(D["P"], Q_pub).mean()))
        self.assertLess(rps_diff, 1e-5)
        self.assertLess(max_cell_diff, 5e-3)
        self.assertEqual(len(fold_logs), 5)
        self.assertTrue(all(fl["optimizer_success"] for fl in fold_logs))


if __name__ == "__main__":
    unittest.main()

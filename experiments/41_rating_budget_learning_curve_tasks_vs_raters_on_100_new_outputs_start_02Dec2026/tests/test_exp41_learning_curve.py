"""Unit tests for Experiment 41 rating-budget learning curve and variance decomposition."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp41LearningCurve(unittest.TestCase):
    def test_linear_delta_identity_for_rps_and_ce(self):
        import run_exp41_learning_curve as m

        rng = np.random.default_rng(42)
        Q = m.smooth(rng.dirichlet(np.ones(6), size=10))
        Qc = m.smooth(rng.dirichlet(np.ones(6), size=10))
        ratings_list = [rng.integers(0, 6, size=int(rng.integers(2, 5))).tolist() for _ in range(10)]
        C = np.array([np.bincount(r, minlength=6) for r in ratings_list], dtype=np.float64)
        P = C / C.sum(axis=1, keepdims=True)

        drps_hist = m.rps(P, Q) - m.rps(P, Qc)
        dce_hist = m.ce(P, Q) - m.ce(P, Qc)

        eye6 = np.eye(6, dtype=np.float64)
        for i, rats in enumerate(ratings_list):
            one_hots = eye6[rats]
            drps_avg = float(np.mean(m.rps(one_hots, Q[i : i + 1]) - m.rps(one_hots, Qc[i : i + 1])))
            dce_avg = float(np.mean(m.ce(one_hots, Q[i : i + 1]) - m.ce(one_hots, Qc[i : i + 1])))
            self.assertAlmostEqual(float(drps_hist[i]), drps_avg, places=14)
            self.assertAlmostEqual(float(dce_hist[i]), dce_avg, places=14)

    def test_three_level_variance_decomposition_recovers_pure_between_and_within(self):
        import run_exp41_learning_curve as m

        # Case 1: Pure between-task variance, zero candidate variance, zero rater variance
        tasks = np.repeat([f"t{k:02d}" for k in range(10)], 4)
        per_item_deltas = []
        for k in range(10):
            val = float(k) * 0.05 - 0.20
            for _ in range(4):
                per_item_deltas.append([val, val, val])

        dec1 = m.decompose_three_level_variance(tasks, per_item_deltas)
        self.assertAlmostEqual(dec1["var_within_task_observed"], 0.0, places=14)
        self.assertAlmostEqual(dec1["mean_file_rater_sampling_var"], 0.0, places=14)
        self.assertAlmostEqual(dec1["rater_share_of_task_mean_var"], 0.0, places=14)
        self.assertAlmostEqual(dec1["icc_between_task_observed"], 1.0, places=12)

        # Case 2: Pure rater variance inside identical tasks
        rng = np.random.default_rng(99)
        per_item_rater_only = [rng.normal(0.0, 0.1, size=3).tolist() for _ in range(40)]
        dec2 = m.decompose_three_level_variance(tasks, per_item_rater_only)
        self.assertGreater(dec2["mean_file_rater_sampling_var"], 0.0)
        self.assertGreater(dec2["var_within_task_observed"], 0.0)

    def test_task_bootstrap_matrix_width_decreases_with_tasks(self):
        import run_exp41_learning_curve as m

        rng = np.random.default_rng(2026)
        task_means = rng.normal(-0.03, 0.06, size=(50, 25))
        w10 = m.batch_task_bootstrap_summary(task_means[:, :10], draws=2000, seed=11)["mean_ci95_width"]
        w25 = m.batch_task_bootstrap_summary(task_means, draws=2000, seed=11)["mean_ci95_width"]
        self.assertLess(w25, w10)


if __name__ == "__main__":
    unittest.main()

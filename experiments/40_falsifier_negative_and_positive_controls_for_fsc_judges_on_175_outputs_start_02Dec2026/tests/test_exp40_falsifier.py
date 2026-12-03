"""Unit tests for Experiment 40 negative and positive controls (falsifier)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp40Falsifier(unittest.TestCase):
    def test_synthetic_null_and_oracle_power(self):
        import run_exp40_falsifier as m

        rng = np.random.default_rng(12345)
        # 10 tasks x 4 items = 40 items across 5 folds
        tasks = np.repeat([f"task_{t:02d}" for t in range(10)], 4)
        sets = np.where(np.arange(40) < 20, "old", "new")
        folds = np.repeat(np.arange(5), 8)

        # Construct items with genuine within-task variation in ratings
        C = np.zeros((40, 6), dtype=np.float64)
        for i in range(40):
            base = 1 + (i % 4) if sets[i] == "old" else min(5, 2 + (i % 4))
            s1 = base
            s2 = min(5, max(0, base + int(rng.choice([-1, 0, 1]))))
            s3 = base
            for sc in (s1, s2, s3):
                C[i, sc] += 1.0
        P = C / C.sum(axis=1, keepdims=True)
        Q_const = m.compute_foldwise_set_constant_batch(C[None, :, :], folds, sets)[0]

        # 1) Noise judge (constant within task -> zero within-task discrimination)
        Q_task_only = np.zeros((40, 6), dtype=np.float64)
        for t in sorted(set(tasks)):
            ix = np.where(tasks == t)[0]
            Q_task_only[ix] = m.smooth(P[ix].mean(axis=0))

        nc1_task_only = m.run_nc1_within_task_shuffle(
            P=P, Q=Q_task_only, Q_const=Q_const, tasks=tasks, sets=sets, draws=500, seed=99
        )
        # Shuffling identical within-task forecasts cannot change RPS at all
        self.assertAlmostEqual(
            nc1_task_only["pooled"]["dRPS_obs"],
            nc1_task_only["pooled"]["dRPS_null_ci95"][0],
            places=12,
        )
        self.assertFalse(nc1_task_only["pooled"]["pass_rps_95_band"])

        # 2) Oracle judge that sees item human mean must pass NC1, NC2, NC3
        D_syn = {
            "C": C,
            "P": P,
            "set": sets,
            "cv5_fold": folds,
            "human_mean": P @ np.arange(6, dtype=np.float64),
        }
        Q_oracle = m.build_oof_human_mean_oracle(D_syn)
        nc1_ora = m.run_nc1_within_task_shuffle(
            P=P, Q=Q_oracle, Q_const=Q_const, tasks=tasks, sets=sets, draws=1000, seed=101
        )
        nc2_ora = m.run_nc2_permuted_rater_labels(
            C=C, Q=Q_oracle, folds=folds, sets=sets, draws=1000, seed=102
        )
        nc3_ora = m.run_nc3_across_task_shuffle(
            C=C, Q=Q_oracle, tasks=tasks, folds=folds, sets=sets, draws=1000, seed=103
        )
        self.assertTrue(nc1_ora["pooled"]["pass_rps_95_band"])
        self.assertTrue(nc2_ora["pooled"]["pass_rps_95_band"])
        self.assertTrue(nc3_ora["pooled"]["pass_rps_95_band"])

    def test_nc1_vectorized_matches_direct_permutation(self):
        import run_exp40_falsifier as m

        rng = np.random.default_rng(7)
        tasks = np.array(["t0", "t0", "t0", "t1", "t1", "t1", "t1"])
        sets = np.array(["old", "old", "old", "new", "new", "new", "new"])
        P = rng.dirichlet(np.ones(6), size=7)
        Q = m.smooth(rng.dirichlet(np.ones(6), size=7))
        Q_const = m.smooth(np.full((7, 6), 1.0 / 6.0))

        # Check one explicit within-task permutation against pairwise matrix lookup
        perm = np.array([2, 0, 1, 6, 4, 3, 5])
        direct_drps = float(np.mean(m.rps(P, Q[perm]) - m.rps(P, Q_const)))
        direct_dce = float(np.mean(m.ce(P, Q[perm]) - m.ce(P, Q_const)))
        direct_dtvd = float(np.mean(m.tvd(P, Q[perm]) - m.tvd(P, Q_const)))

        r_mat = m.rps(P[:, None, :], Q[None, :, :]) - m.rps(P, Q_const)[:, None]
        c_mat = m.ce(P[:, None, :], Q[None, :, :]) - m.ce(P, Q_const)[:, None]
        t_mat = m.tvd(P[:, None, :], Q[None, :, :]) - m.tvd(P, Q_const)[:, None]
        idx = np.arange(7)
        self.assertAlmostEqual(direct_drps, float(np.mean(r_mat[idx, perm])), places=14)
        self.assertAlmostEqual(direct_dce, float(np.mean(c_mat[idx, perm])), places=14)
        self.assertAlmostEqual(direct_dtvd, float(np.mean(t_mat[idx, perm])), places=14)

    def test_privacy_scanner_rejects_name_and_rater_item_row(self):
        import tempfile
        import run_exp40_falsifier as m

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "leak.csv"
            p.write_text("T05,native-heavy-11-11-2026__item001,5\n")
            with self.assertRaises(RuntimeError):
                m.privacy_scan_dir(Path(td), {"Test Person"})


if __name__ == "__main__":
    unittest.main()

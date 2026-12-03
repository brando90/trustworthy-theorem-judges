#!/usr/bin/env python3
"""Unit tests for Experiment 35 (N1) correlation decomposition."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

from scipy import stats

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from run_n1_decomposition import (  # noqa: E402
    pearson_covariance_decomposition,
    pearson_safe,
    spearman_safe,
    verify_pins,
    within_set_rank_spearman,
)


class TestN1Decomposition(unittest.TestCase):
    def test_pins_match(self):
        verified = verify_pins()
        self.assertEqual(len(verified), 6)

    def test_fast_correlations_match_scipy(self):
        rng = np.random.default_rng(7)
        x = rng.integers(0, 6, size=80).astype(float)
        y = rng.normal(3.0, 1.2, size=80)
        self.assertAlmostEqual(spearman_safe(x, y), float(stats.spearmanr(x, y).statistic), places=13)
        self.assertAlmostEqual(pearson_safe(x, y), float(np.corrcoef(x, y)[0, 1]), places=13)

    def test_exact_covariance_identity(self):
        rng = np.random.default_rng(42)
        sets = np.array(["old"] * 30 + ["new"] * 40)
        z_old = rng.normal(2.5, 0.8, 30)
        z_new = rng.normal(4.6, 0.4, 40)
        x = np.concatenate([z_old + rng.normal(0, 0.2, 30), z_new + rng.normal(0, 0.2, 40)])
        y = np.concatenate([z_old + rng.normal(0, 0.2, 30), z_new + rng.normal(0, 0.2, 40)])
        dec = pearson_covariance_decomposition(x, y, sets)
        self.assertAlmostEqual(dec["r_between_contrib"] + dec["r_within_contrib"], dec["r_pool"], places=12)
        self.assertTrue(0.0 < dec["between_cov_share"] < 1.0)

    def test_pure_cohort_step_has_unit_between_share(self):
        sets = np.array(["old"] * 10 + ["new"] * 10)
        x = np.array([2.0] * 10 + [4.5] * 10)
        y = np.array([1.5, 2.5] * 5 + [4.0, 5.0] * 5)
        dec = pearson_covariance_decomposition(x, y, sets)
        self.assertAlmostEqual(dec["r_within_contrib"], 0.0, places=12)
        self.assertAlmostEqual(dec["between_cov_share"], 1.0, places=12)
        self.assertTrue(np.isnan(within_set_rank_spearman(x, y, sets)))


if __name__ == "__main__":
    unittest.main()

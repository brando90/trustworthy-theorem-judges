#!/usr/bin/env python3
"""Unit tests for Experiment 37 (N4) rating-free hard-stratum evaluation."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from run_n4_hard_stratum import compute_h3_free_5judge_score, verify_pins  # noqa: E402


class TestN4HardStratum(unittest.TestCase):
    def test_pins_match(self):
        v = verify_pins()
        self.assertEqual(len(v), 6)

    def test_old_stratifier_ignores_human_ratings_and_penalizes_consensus_five(self):
        unanimous_five = [np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0]) for _ in range(5)]
        split_mid = [
            np.array([0.0, 0.2, 0.6, 0.2, 0.0, 0.0]),
            np.array([0.0, 0.0, 0.1, 0.4, 0.5, 0.0]),
            np.array([0.1, 0.5, 0.4, 0.0, 0.0, 0.0]),
            np.array([0.0, 0.0, 0.2, 0.6, 0.2, 0.0]),
            np.array([0.0, 0.1, 0.3, 0.5, 0.1, 0.0]),
        ]
        self.assertAlmostEqual(compute_h3_free_5judge_score(unanimous_five), 0.0, places=12)
        self.assertGreater(compute_h3_free_5judge_score(split_mid), 0.5)


if __name__ == "__main__":
    unittest.main()

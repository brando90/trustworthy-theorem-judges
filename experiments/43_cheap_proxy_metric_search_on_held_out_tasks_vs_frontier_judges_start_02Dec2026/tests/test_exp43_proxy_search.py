"""Unit tests for Experiment 43 cheap proxy-metric search."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp43ProxySearch(unittest.TestCase):
    def test_strong_tests_heuristics_controls(self):
        import run_exp43_proxy_search as m

        gold = (
            "theorem sort_sorted (xs : List Int) : List.Pairwise (· ≤ ·) (mySort xs) := by sorry\n"
            "theorem sort_perm (xs : List Int) : List.Perm (mySort xs) xs := by sorry\n"
        )
        # 1) Vacuous candidate (: True) gets penalized to 0 on spec_strength_ratio
        cand_vacuous = "theorem main_claim : True := trivial\n"
        f_vac = m.extract_strong_test_heuristics(gold, cand_vacuous, n_gold=2, n_cand=1, cand_sorry=0, thm_ratio=0.5, ident_jaccard=0.1)
        self.assertAlmostEqual(f_vac["spec_strength_ratio"], 0.0, places=12)

        # 2) Strong proved candidate with #guard/#eval tests scores higher than sorry-only stub
        cand_strong = (
            "theorem sort_sorted (xs : List Int) : List.Pairwise (· ≤ ·) (mySort xs) := by simp\n"
            "theorem sort_perm (xs : List Int) : List.Perm (mySort xs) xs := by simp\n"
            "#guard mySort [3, 1, 2] == [1, 2, 3]\n"
            "#eval mySort [5, 4]\n"
        )
        cand_sorry = (
            "theorem sort_sorted (xs : List Int) : List.Pairwise (· ≤ ·) (mySort xs) := by sorry\n"
            "theorem sort_perm (xs : List Int) : List.Perm (mySort xs) xs := by sorry\n"
        )
        f_strong = m.extract_strong_test_heuristics(gold, cand_strong, n_gold=2, n_cand=2, cand_sorry=0, thm_ratio=1.0, ident_jaccard=0.9)
        f_stub = m.extract_strong_test_heuristics(gold, cand_sorry, n_gold=2, n_cand=2, cand_sorry=2, thm_ratio=1.0, ident_jaccard=0.9)
        self.assertGreater(f_strong["proved_non_sorry_ratio"], f_stub["proved_non_sorry_ratio"])
        self.assertGreater(f_strong["exec_test_log"], f_stub["exec_test_log"])
        self.assertGreater(f_strong["rubric_heuristic_0_5"], f_stub["rubric_heuristic_0_5"])

        # 3) Theorem spam (20 trivial theorems vs 2 gold) triggers -0.40 spam penalty
        cand_spam = "\n".join(f"theorem spam_{i} (n : Nat) : n = n := rfl" for i in range(20))
        f_spam = m.extract_strong_test_heuristics(gold, cand_spam, n_gold=2, n_cand=20, cand_sorry=0, thm_ratio=1.0, ident_jaccard=0.2)
        self.assertEqual(f_spam["spam_flag"], 1.0)
        self.assertLess(f_spam["rubric_heuristic_0_5"], f_strong["rubric_heuristic_0_5"])

    def test_linear_score_interpolation_valid_pmf(self):
        import run_exp43_proxy_search as m

        scores = np.array([0.0, 1.25, 3.7, 5.0])
        Q = m.interp_score_0_5_to_pmf(scores)
        self.assertEqual(Q.shape, (4, 6))
        self.assertTrue(np.all(Q > 0))
        self.assertTrue(np.allclose(Q.sum(axis=1), 1.0, atol=1e-12))

    def test_no_task_leakage_across_splits(self):
        import run_exp43_proxy_search as m

        m.verify_pins()
        D = m.load_and_extract_proxies()
        tr_t = set(D["task"][D["split"] == "train"].tolist())
        va_t = set(D["task"][D["split"] == "val"].tolist())
        te_t = set(D["task"][D["split"] == "test"].tolist())
        self.assertEqual(len(tr_t), 20)
        self.assertEqual(len(va_t), 10)
        self.assertEqual(len(te_t), 20)
        self.assertEqual(len(tr_t & va_t), 0)
        self.assertEqual(len(tr_t & te_t), 0)
        self.assertEqual(len(va_t & te_t), 0)


if __name__ == "__main__":
    unittest.main()

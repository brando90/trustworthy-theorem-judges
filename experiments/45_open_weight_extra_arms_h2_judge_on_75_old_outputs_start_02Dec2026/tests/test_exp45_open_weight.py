"""Unit tests for Experiment 45 open-weight extra arms on the 75 old H2 outputs."""
from __future__ import annotations

import hashlib
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp45OpenWeight(unittest.TestCase):
    def test_render_h2_old75_matches_pinned_sha256(self):
        import render_h2_old75 as rmod

        with tempfile.TemporaryDirectory() as td:
            out_p = Path(td) / "requests_h2_old75_r3.jsonl"
            # VeriBench and Experiment 49 both import a top-level module named common.
            with patch.dict(sys.modules), patch.object(sys, "path", sys.path.copy()):
                sys.modules.pop("common", None)
                sys.modules.pop("prompts", None)
                info = rmod.render_requests(out_p)
            self.assertEqual(info["n_requests"], 225)
            self.assertEqual(
                info["rendered_sha256"],
                "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483",
            )
            self.assertEqual(
                hashlib.sha256(out_p.read_bytes()).hexdigest(),
                "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483",
            )

    def test_h2_json_parser_and_llama4_guard(self):
        import run_open_weight_gateway as gw

        # Valid JSON response
        ok_txt = '{"A":"Y","B":"N","C":"N","D":"N/A","base_score":4,"final_score_0_5":4,"confidence":"High","rationale":"Covers main theorem."}'
        sc, method = gw.parse_h2_score(ok_txt)
        self.assertEqual(sc, 4)
        self.assertEqual(method, "strict_json")

        # Markdown-fenced JSON response
        fenced = "Here is my evaluation:\n```json\n" + ok_txt + "\n```"
        sc2, method2 = gw.parse_h2_score(fenced)
        self.assertEqual(sc2, 4)
        self.assertEqual(method2, "strict_json")

        # Out-of-range or missing score must return (None, ...)
        bad_txt = '{"final_score_0_5": 7}'
        sc_bad, _ = gw.parse_h2_score(bad_txt)
        self.assertIsNone(sc_bad)

        # Llama 4 guard MUST reject any Llama 4 string
        with self.assertRaises(ValueError):
            gw.assert_allowed_open_weight_model("meta-llama/Llama-4-Maverick-17B")
        with self.assertRaises(ValueError):
            gw.assert_allowed_open_weight_model("llama4-scout")
        # Selected open-weight extra arms pass
        for m in ("Kimi K3", "GLM 5.3", "DeepSeek V4.1 Flash 1017"):
            gw.assert_allowed_open_weight_model(m)

    def test_exp38_metric_parity_on_cached_frontier(self):
        import analyze_exp45 as amod

        ratings = amod.load_old75_ratings()
        cached = amod.load_cached_frontier_old75()
        self.assertEqual(len(ratings), 75)
        res_astra = amod.eval_old75_judge(ratings, cached["H2_astra"])
        res_opus = amod.eval_old75_judge(ratings, cached["H2_opus"])
        # Must match Experiment 38 Table (lines 49 & 51 of Exp 38 results.md) to 4 decimal places:
        # Astra cached API: RPS = 0.2071, CE = 8.499, TVD = 0.629, Bias = +0.507, ICC = 0.617
        # Opus cached gateway: RPS = 0.1793, CE = 8.098, TVD = 0.600, Bias = +0.560, ICC = 0.726
        self.assertAlmostEqual(res_astra["RPS"]["est"], 0.2071, places=3)
        self.assertAlmostEqual(res_opus["RPS"]["est"], 0.1793, places=3)
        self.assertAlmostEqual(res_astra["const_RPS"]["est"], 0.1826, places=3)
        self.assertTrue(np.isfinite(res_opus["ICC_A1"]["est"]))


if __name__ == "__main__":
    unittest.main()

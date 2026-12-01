"""Unit tests for the Phase 0 Wave-2 power script."""
from __future__ import annotations

import importlib.util
import json
import unittest
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("wave2_power", EXP / "scripts/wave2_power.py")
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


class Wave2PowerTests(unittest.TestCase):
    def test_crossing_is_23_and_22_still_positive(self) -> None:
        self.assertGreater(MOD.exp30_upper(22), 0.0)
        self.assertLess(MOD.exp30_upper(23), 0.0)
        self.assertEqual(MOD.first_crossing_m(), 23)
        # Published rounded digits from Experiment 30 RESULTS.md.
        self.assertAlmostEqual(MOD.exp30_upper(22), 0.0003, places=4)
        self.assertAlmostEqual(MOD.exp30_upper(23), -0.0005, places=4)

    def test_formula_matches_published_curve_endpoints(self) -> None:
        # Exact values from analysis_11-27-2026.json.
        self.assertAlmostEqual(MOD.exp30_upper(20), 0.002009525113164122, places=15)
        self.assertAlmostEqual(MOD.exp30_upper(21), 0.0011143977605061889, places=15)
        self.assertAlmostEqual(MOD.exp30_upper(23), -0.0004974033181113779, places=15)

    def test_exp15_arithmetic_middle_and_range(self) -> None:
        payload = MOD.compute(recompute_exp15=True)
        e15 = payload["experiment_15_sizing"]
        self.assertEqual(e15["middle_80_percent_power_counts"], [13, 49, 234])
        self.assertEqual(e15["halfwidth_0.01_middle_low_high"], [37, 3, 155])
        self.assertTrue(e15["matches_published_middle_80_percent_power"])
        self.assertTrue(e15["matches_published_halfwidth_0.01"])
        self.assertTrue(payload["exp15_live_recompute"])
        self.assertTrue(payload["experiment_30_extrapolation"]["matches_published_crossing"])

    def test_closed_form_is_deterministic(self) -> None:
        a = MOD.compute(recompute_exp15=True)
        b = MOD.compute(recompute_exp15=True)
        self.assertEqual(
            a["experiment_30_extrapolation"]["curve_20_to_40"],
            b["experiment_30_extrapolation"]["curve_20_to_40"],
        )
        self.assertEqual(a["wave2_planning"]["n80_table"], b["wave2_planning"]["n80_table"])

    def test_units_for_power_and_half_width_formulas(self) -> None:
        # METHODS_AND_ALLOCATION.md: n = ceil(((1.96+0.84) s / delta)^2)
        # Use the exact z values in the script, not the 2-decimal prose rounding.
        sd = 0.030659
        self.assertEqual(MOD.units_for_power(sd, 0.024234), 13)
        self.assertEqual(MOD.units_for_power(sd, 0.012299), 49)
        self.assertEqual(MOD.units_for_power(sd, 0.005626), 234)
        self.assertEqual(MOD.units_for_half_width(sd, 0.01), 37)

    def test_implied_sd_recovers_interval_half_width(self) -> None:
        sd = MOD.implied_sd(MOD.EXP30_LO, MOD.EXP30_HI, 20)
        hw = MOD.half_width_at(sd, 20)
        self.assertAlmostEqual(hw, (MOD.EXP30_HI - MOD.EXP30_LO) / 2.0, places=12)

    def test_rejects_bad_inputs(self) -> None:
        with self.assertRaises(ValueError):
            MOD.exp30_upper(0)
        with self.assertRaises(ValueError):
            MOD.units_for_power(0.1, 0.0)
        with self.assertRaises(ValueError):
            MOD.implied_sd(0.0, 1.0, 0)

    def test_write_outputs_roundtrip(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            rc = MOD.main(["--output-dir", td])
            self.assertEqual(rc, 0)
            data = json.loads((Path(td) / "wave2_power_11-29-2026.json").read_text())
            text = (Path(td) / "wave2_power_11-29-2026.md").read_text()
            self.assertEqual(data["experiment_30_extrapolation"]["crossing_task_count"], 23)
            self.assertIn("m = 23", text)
            self.assertIn("13 / 49 / 234", text)
            # Privacy: power outputs must not look like rating exports or credentials.
            for banned in ("rater_name", "final_score_0_5", "api_key", "BEGIN PRIVATE"):
                self.assertNotIn(banned, text)
                self.assertNotIn(banned, json.dumps(data))


if __name__ == "__main__":
    unittest.main()

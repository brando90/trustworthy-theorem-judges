#!/usr/bin/env python3
"""Deterministic unit, numerical, and saved-artifact checks for Experiment 83."""
from __future__ import annotations

import json
import math
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from statistics import NormalDist

import numpy as np
from scipy.stats import binom

import run_exp83 as exp


def floor_reference_pvalue(r_hat: float, n: int, alpha: float) -> float:
    """Amendment 02's invalid floor rule, retained only for the counterexample test."""
    if r_hat >= alpha:
        return 1.0
    eps = 1e-12
    r = max(eps, min(1.0 - eps, r_hat))
    a = max(eps, min(1.0 - eps, alpha))
    kl = r * math.log(r / a) + (1.0 - r) * math.log((1.0 - r) / (1.0 - a))
    hoeffding = math.exp(-n * max(0.0, kl))
    k = min(n, max(0, math.floor(n * r_hat + 1e-12)))
    return min(1.0, hoeffding, math.e * float(binom.cdf(k, n, alpha)))


class Experiment83Tests(unittest.TestCase):
    def test_loader_denominators_and_missingness(self):
        panels = {panel.name: panel for panel in exp.load_panels()}
        expected = {
            exp.EXP50: (175, 50, 52),
            exp.EXP68: (96, 24, 48),
            exp.EXP70: (63, 16, None),
            exp.EXP81: (120, 40, 80),
            exp.EXP79: (72, 24, 48),
        }
        for name, (items, tasks, defects) in expected.items():
            panel = panels[name]
            self.assertEqual(len(panel.items), items, name)
            self.assertEqual(len({item["task_id"] for item in panel.items}), tasks, name)
            self.assertEqual(panel.expected_items, {'Exp50_Human449_Astra': 175, 'Exp68_DefaultM1L_Astra': 96, 'Exp70_DefaultM1L_Astra_AvailableCase': 64, 'Exp81_M1Equiv_Astra': 120, 'Exp79_VB256_M1equiv_Opus_Secondary': 72}[name])
            if defects is not None:
                self.assertEqual(sum(item["defect"] for item in panel.items), defects, name)
            exp.validate_items(panel.items)
        self.assertEqual(panels[exp.EXP50].n_ratings, 449)
        self.assertEqual(panels[exp.EXP50].missing_predictions, [])
        self.assertEqual(panels[exp.EXP68].missing_predictions, [])
        self.assertEqual(panels[exp.EXP70].missing_predictions, [exp.EXP70_MISSING])
        self.assertEqual(panels[exp.EXP81].missing_predictions, [])
        self.assertEqual(panels[exp.EXP79].missing_predictions, [])

        bank70_path = Path(panels[exp.EXP70].sources["exp70_bank_m1l"]["path"])
        bank70 = json.loads((exp.ROOT / bank70_path).read_text())
        missing_row = next(row for row in bank70 if f"default_m1l__{row['id']}" == exp.EXP70_MISSING)
        expected_defects70 = sum(1 - int(row["y"]) for row in bank70) - (1 - int(missing_row["y"]))
        self.assertEqual(sum(item["defect"] for item in panels[exp.EXP70].items), expected_defects70)

    def test_hb_pvalue_exact_binomial_boundary(self):
        requested = 0
        executed = 0
        invalid = 0
        failures = []
        worst_probability = -1.0
        worst_case = None
        worst_excess = -float("inf")
        for n in range(1, 31):
            for alpha in (0.05, 0.10, 0.15, 0.25, 0.50):
                probabilities = [
                    math.comb(n, k) * alpha**k * (1.0 - alpha)**(n - k)
                    for k in range(n + 1)
                ]
                if not math.isclose(sum(probabilities), 1.0, rel_tol=0.0, abs_tol=1e-12):
                    invalid += 1
                for delta in (0.01, 0.05, 0.10):
                    requested += 1
                    rejection_probability = 0.0
                    for k, probability in enumerate(probabilities):
                        p_value = exp.hb_pvalue(k / n, n, alpha)
                        if not math.isfinite(p_value) or not 0.0 <= p_value <= 1.0:
                            invalid += 1
                        if p_value <= delta + 1e-15:
                            rejection_probability += probability
                    executed += 1
                    excess = rejection_probability - delta
                    if excess > worst_excess:
                        worst_excess = excess
                    if rejection_probability > worst_probability:
                        worst_probability = rejection_probability
                        worst_case = {"n": n, "alpha": alpha, "delta": delta}
                    if rejection_probability > delta + 1e-12:
                        failures.append({
                            "n": n,
                            "alpha": alpha,
                            "delta": delta,
                            "rejection_probability": rejection_probability,
                        })
        receipt = {
            "label": "Numerically checked; not a proof",
            "command": "python3 scripts/test_run_exp83.py",
            "sampler": "exact enumeration of the binomial boundary, not random sampling",
            "domain": "n=1..30; alpha={0.05,0.10,0.15,0.25,0.50}; delta={0.01,0.05,0.10}",
            "precision": "Python double precision with exact integer binomial coefficients",
            "tolerance": 1e-12,
            "tolerance_reason": "allow only floating-point summation error in exact enumeration",
            "requested": requested,
            "executed": executed,
            "failed": len(failures),
            "invalid": invalid,
            "skipped": requested - executed,
            "worst_excess_over_delta": worst_excess,
            "largest_rejection_probability": worst_probability,
            "largest_rejection_case": worst_case,
            "first_counterexamples": failures[:10],
            "source_sha256": exp.sha256_bytes(Path(exp.__file__).read_bytes()),
        }
        (exp.RES / "pvalue_check83.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        self.assertEqual(requested, 450)
        self.assertEqual(executed, 450)
        self.assertEqual(invalid, 0)
        self.assertEqual(failures, [])
        self.assertAlmostEqual(worst_excess, -0.001022635770835903, places=15)

    def test_hb_floor_counterexample(self):
        receipt = json.loads((exp.RES / "hb_floor_counterexample83.json").read_text())
        family = receipt["family"]
        n = family["n"]
        alpha = family["alpha"]
        high = Fraction(str(family["loss_values"][1]))
        mu = Fraction(str(family["mean_under_null_violation"]))
        probability_high = mu / high
        self.assertEqual(str(probability_high), family["probability_of_high_loss_exact"])
        probabilities = {}
        for method in ("floor", "ceil"):
            function = floor_reference_pvalue if method == "floor" else exp.hb_pvalue
            rejected = []
            rows = receipt["methods"][method]["rows"]
            self.assertEqual(len(rows), n + 1)
            for K, row in enumerate(rows):
                r_hat = high * K / n
                value = function(float(r_hat), n, alpha)
                self.assertEqual(row["K"], K)
                self.assertAlmostEqual(row["r_hat"], float(r_hat), places=15)
                self.assertAlmostEqual(value, row["p_value"], places=15)
                reject = value <= family["delta"] + 1e-15
                self.assertEqual(reject, row["reject"])
                if reject:
                    rejected.append(K)
            exact_probability = sum(
                probability_high**K * (1 - probability_high)**(n - K) * math.comb(n, K)
                for K in rejected
            )
            expected = receipt["methods"][method]
            self.assertEqual(rejected, expected["rejected_K"])
            self.assertEqual(str(exact_probability), expected["rejection_probability_exact_fraction"])
            self.assertAlmostEqual(float(exact_probability), expected["rejection_probability"], places=15)
            probabilities[method] = float(exact_probability)
        self.assertEqual(receipt["methods"]["floor"]["rejected_K"], [0, 1])
        self.assertEqual(receipt["methods"]["ceil"]["rejected_K"], [0])
        self.assertGreater(probabilities["floor"], 0.07)
        self.assertLessEqual(probabilities["ceil"], family["delta"])

    def test_hb_pvalue_fractional_families(self):
        requested = 0
        executed = 0
        invalid = 0
        failures = []
        worst_excess = -float("inf")
        worst_case = None
        largest_rejection = -1.0
        largest_case = None
        for n in range(1, 31):
            for alpha in (0.05, 0.10, 0.15, 0.25, 0.50):
                for high in (0.25, 0.50, 0.75, 0.95, 1.0):
                    if high <= alpha:
                        continue
                    for fraction in (0.01, 0.10, 0.50, 0.90):
                        mu = alpha + (high - alpha) * fraction
                        probability_high = mu / high
                        probabilities = [
                            math.comb(n, k) * probability_high**k * (1.0 - probability_high)**(n - k)
                            for k in range(n + 1)
                        ]
                        if not math.isclose(sum(probabilities), 1.0, rel_tol=0.0, abs_tol=1e-12):
                            invalid += 1
                        for delta in (0.01, 0.05, 0.10):
                            requested += 1
                            rejection_probability = 0.0
                            for k, probability in enumerate(probabilities):
                                value = exp.hb_pvalue(high * k / n, n, alpha)
                                if not math.isfinite(value) or not 0.0 <= value <= 1.0:
                                    invalid += 1
                                if value <= delta + 1e-15:
                                    rejection_probability += probability
                            executed += 1
                            case = {"n": n, "alpha": alpha, "high": high, "fraction": fraction, "delta": delta}
                            excess = rejection_probability - delta
                            if excess > worst_excess:
                                worst_excess = excess
                                worst_case = {**case, "rejection_probability": rejection_probability}
                            if rejection_probability > largest_rejection:
                                largest_rejection = rejection_probability
                                largest_case = case
                            if rejection_probability > delta + 1e-12:
                                failures.append({**case, "rejection_probability": rejection_probability})
        receipt = {
            "label": "Exact two-point fractional-family enumeration; numerical evidence, not a proof",
            "command": "python3 scripts/test_run_exp83.py",
            "sampler": "exact enumeration of independent {0,high} task-loss families",
            "domain": "n=1..30; alpha={0.05,0.10,0.15,0.25,0.50}; high={0.25,0.50,0.75,0.95,1.0} when above alpha; mean_fraction={0.01,0.10,0.50,0.90}; delta={0.01,0.05,0.10}",
            "precision": "Python double precision with exact integer binomial coefficients",
            "tolerance": 1e-12,
            "requested": requested,
            "executed": executed,
            "failed": len(failures),
            "invalid": invalid,
            "skipped": requested - executed,
            "worst_excess_over_delta": worst_excess,
            "worst_excess_case": worst_case,
            "largest_rejection_probability": largest_rejection,
            "largest_rejection_case": largest_case,
            "first_counterexamples": failures[:10],
            "source_sha256": exp.sha256_bytes(Path(exp.__file__).read_bytes()),
            "test_source_sha256": exp.sha256_bytes(Path(__file__).read_bytes()),
            "scope_limit": "These families do not prove arbitrary bounded-loss validity or independent real-panel sampling.",
        }
        (exp.RES / "pvalue_fractional_check83.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        self.assertEqual(requested, 7920)
        self.assertEqual(executed, 7920)
        self.assertEqual(invalid, 0)
        self.assertEqual(failures, [])
        self.assertAlmostEqual(worst_excess, -0.0027182394694766415, places=15)

    def test_hb_pvalue_boundaries_and_selection(self):
        self.assertEqual(exp.hb_pvalue(0.10, 100, 0.10), 1.0)
        self.assertEqual(exp.hb_pvalue(0.20, 100, 0.10), 1.0)
        self.assertTrue(0.0 <= exp.hb_pvalue(0.0, 100, 0.10) <= 1.0)
        reviewer_r_hat = (3 + 5e-13) / 15
        self.assertEqual(math.ceil(15 * reviewer_r_hat), 4)
        self.assertAlmostEqual(exp.hb_pvalue(reviewer_r_hat, 15, 0.5), 0.0555111512312964, places=15)
        self.assertGreater(exp.hb_pvalue(reviewer_r_hat, 15, 0.5), 0.05)
        with self.assertRaises(ValueError):
            exp.hb_pvalue(0.0, 0, 0.10)
        with self.assertRaises(ValueError):
            exp.hb_pvalue(-0.1, 100, 0.10)
        losses = {
            threshold: np.full(100, 0.0 if threshold > 0.50 else 0.20)
            for threshold in exp.LAMBDA_GRID
        }
        self.assertEqual(exp.select_threshold_fixed_seq(losses, 0.10), 0.55)
        none_losses = {threshold: np.full(100, 1.0) for threshold in exp.LAMBDA_GRID}
        self.assertIsNone(exp.select_threshold_fixed_seq(none_losses, 0.10))
        zero_losses = {threshold: np.zeros(100) for threshold in exp.LAMBDA_GRID}
        self.assertEqual(exp.select_threshold_fixed_seq(zero_losses, 0.10), 0.05)

    def test_wilson_and_mean_intervals(self):
        lower = exp.wilson_interval(0, 1000)
        self.assertEqual(lower[0], 0.0)
        z = NormalDist().inv_cdf(0.975)
        expected_upper = z * z / (1000.0 + z * z)
        self.assertAlmostEqual(lower[1], expected_upper, places=12)
        upper = exp.wilson_interval(1000, 1000)
        self.assertEqual(upper[1], 1.0)
        self.assertAlmostEqual(upper[0], 1.0 - lower[1], places=12)
        self.assertIsNone(exp.wilson_interval(0, 0))
        empty = exp.mean_summary([])
        self.assertIsNone(empty["mean"])
        self.assertEqual(empty["denominator"], 0)
        single = exp.mean_summary([0.25])
        self.assertEqual(single["mean"], 0.25)
        self.assertIsNone(single["ci95"])
        pair = exp.mean_summary([0.0, 1.0])
        self.assertEqual(pair["mean"], 0.5)
        self.assertEqual(pair["denominator"], 2)
        self.assertIsNotNone(pair["ci95"])

    def test_acceptance_and_event_denominators(self):
        accumulator = exp.new_accumulator(4)
        accumulator["event"] = 1
        accumulator["selected"] = 1
        accumulator["unconditional"][0] = 0.5
        accumulator["conditional"] = [0.5]
        accumulator["thresholds"]["0.55"] = 1
        accumulator["thresholds"]["none"] = 3
        metrics = exp.accumulator_metrics(accumulator, 4, "heldout_exceedance")
        self.assertEqual(metrics["heldout_exceedance_count"], 1)
        self.assertEqual(metrics["heldout_exceedance_rate"], 0.25)
        self.assertEqual(metrics["conditional_heldout_exceedance_rate"], 1.0)
        self.assertEqual(metrics["selected_count"], 1)
        self.assertEqual(metrics["non_selected_count"], 3)
        self.assertEqual(metrics["unconditional_acceptance"]["mean"], 0.125)
        self.assertEqual(metrics["unconditional_acceptance"]["denominator"], 4)
        self.assertEqual(metrics["conditional_acceptance"]["mean"], 0.5)
        self.assertEqual(metrics["conditional_acceptance"]["denominator"], 1)
        empty = exp.accumulator_metrics(exp.new_accumulator(4), 4, "heldout_exceedance")
        self.assertIsNone(empty["conditional_acceptance"]["mean"])
        self.assertIsNone(empty["conditional_heldout_exceedance_rate"])
        self.assertEqual(empty["unconditional_acceptance"]["mean"], 0.0)

    def test_task_disjoint_splits_and_small_panel(self):
        splits = exp.make_permutations(10, 12345, 25)
        self.assertEqual(splits.shape, (25, 10))
        self.assertTrue(exp.verify_task_disjoint(splits))
        np.testing.assert_array_equal(splits, exp.make_permutations(10, 12345, 25))
        self.assertFalse(np.array_equal(splits, exp.make_permutations(10, 12346, 25)))
        items = []
        for task in range(4):
            for artifact in range(2):
                items.append({
                    "item_id": f"t{task}a{artifact}",
                    "task_id": f"t{task}",
                    "score": 0.55 + 0.1 * artifact,
                    "defect": (task + artifact) % 2,
                })
        panel = exp.Panel(
            name="synthetic_unit_panel",
            role="secondary",
            seed=12345,
            items=items,
            sources={},
            expected_items=8,
            expected_tasks=4,
            missing_predictions=[],
            limitation="unit test",
        )
        result, saved = exp.evaluate_real_panel(panel, total=20)
        self.assertTrue(result["task_disjoint_verified"])
        np.testing.assert_array_equal(saved, exp.make_permutations(4, 12345, 20))
        for alpha in exp.ALPHAS:
            for method in ("clustered", "naive"):
                data = result["by_alpha"][f"{alpha:.2f}"][method]
                self.assertEqual(data["executed_splits"], 20)
                self.assertEqual(data["selected_count"] + data["non_selected_count"], 20)
                self.assertEqual(data["unconditional_acceptance"]["denominator"], 20)
                self.assertEqual(data["conditional_acceptance"]["denominator"], data["selected_count"])

    def test_finite_population_reference(self):
        total = 5
        n_cal = 4
        k_per_task = 2
        n_pop = 50
        result, indices = exp.evaluate_finite_population(
            total=total,
            n_cal_tasks=n_cal,
            k_per_task=k_per_task,
            n_pop=n_pop,
        )
        self.assertEqual(indices.shape, (total, n_cal))
        self.assertTrue(np.all(indices >= 0))
        self.assertTrue(np.all(indices < n_pop))
        expected_indices = np.random.default_rng(exp.SEEDS[exp.SYNTHETIC]).integers(
            0, n_pop, size=(total, n_cal), dtype=np.int64
        )
        np.testing.assert_array_equal(indices, expected_indices)

        rng = np.random.default_rng(exp.SEEDS[exp.SYNTHETIC] + 777)
        defects = (rng.random(n_pop) < 0.20).astype(np.int64)
        base = np.where(
            defects == 0,
            rng.normal(0.75, 0.18, n_pop),
            rng.normal(0.55, 0.18, n_pop),
        )
        scores = np.clip(base[:, None] + rng.normal(0.0, 0.03, (n_pop, k_per_task)), 0.0, 1.0)
        defect_matrix = defects[:, None] * np.ones((1, k_per_task), dtype=np.int64)
        for threshold in (0.95, 0.50, 0.05):
            accepted = scores >= threshold
            losses = (accepted & (defect_matrix == 1)).astype(float)
            exact_risk = float(losses.mean(axis=1).mean())
            self.assertEqual(result["population_risk_by_threshold"][f"{threshold:.2f}"], exp.r6(exact_risk))
            exact_acceptance = float(accepted.mean())
            self.assertEqual(result["population_acceptance_by_threshold"][f"{threshold:.2f}"], exp.r6(exact_acceptance))
        self.assertEqual(result["metric_type"], "finite_population_miscoverage_exact_for_declared_population")
        self.assertIsNone(result["task_disjoint_verified"])

    def fake_panels(self, clustered_count=0, naive_count=0):
        panels = {}
        for name in exp.PRIMARY:
            by_alpha = {}
            for alpha in exp.ALPHAS:
                by_alpha[f"{alpha:.2f}"] = {
                    method: {
                        "executed_splits": 1000,
                        "selected_count": 1000,
                        "heldout_exceedance_count": clustered_count if method == "clustered" else naive_count,
                        "conditional_heldout_exceedance_rate": (clustered_count if method == "clustered" else naive_count) / 1000,
                        "conditional_heldout_exceedance_denominator": 1000,
                    }
                    for method in ("clustered", "naive")
                }
            panels[name] = {"by_alpha": by_alpha, "limitation": "fake"}
        return panels

    def test_hypothesis_thresholds(self):
        verdict = exp.evaluate_hypotheses(self.fake_panels(clustered_count=70, naive_count=50))
        self.assertEqual(verdict["H83a"]["post_run_correction_sensitivity_verdict"], "PASS")
        self.assertEqual(verdict["H83b"]["post_run_correction_sensitivity_verdict"], "FAIL")
        self.assertEqual(verdict["H83a"]["original_literal_verdict"], "NOT_EVALUABLE_AS_WRITTEN")
        self.assertTrue(all(pair["pass"] for pair in verdict["H83a"]["pair_results"]))
        self.assertFalse(any(pair["naive_above_delta"] for pair in verdict["H83b"]["pair_results"]))
        self.assertTrue(all("pass" not in pair for pair in verdict["H83b"]["pair_results"]))
        self.assertTrue(all(pair["threshold"] == 0.05 for pair in verdict["H83b"]["pair_results"]))
        verdict = exp.evaluate_hypotheses(self.fake_panels(clustered_count=71, naive_count=51))
        self.assertEqual(verdict["H83a"]["post_run_correction_sensitivity_verdict"], "FAIL")
        self.assertEqual(verdict["H83b"]["post_run_correction_sensitivity_verdict"], "PASS")
        self.assertTrue(all(pair["naive_above_delta"] for pair in verdict["H83b"]["pair_results"]))
        self.assertTrue(all("pass" not in pair for pair in verdict["H83b"]["pair_results"]))

    def test_hypothesis_uses_method_specific_denominators(self):
        panels = self.fake_panels(clustered_count=70, naive_count=26)
        for panel in panels.values():
            for by_alpha in panel["by_alpha"].values():
                naive = by_alpha["naive"]
                naive["executed_splits"] = 500
                naive["selected_count"] = 500
                naive["conditional_heldout_exceedance_denominator"] = 500
                naive["conditional_heldout_exceedance_rate"] = 26 / 500
        verdict = exp.evaluate_hypotheses(panels)
        pair = verdict["H83a"]["pair_results"][0]
        self.assertEqual(pair["clustered_denominator"], 1000)
        self.assertEqual(pair["naive_denominator"], 500)
        self.assertNotIn("denominator", pair)
        self.assertEqual(pair["clustered_exceedance_rate"], 0.07)
        self.assertEqual(pair["naive_exceedance_rate"], 0.052)
        self.assertEqual(verdict["H83a"]["post_run_correction_sensitivity_verdict"], "PASS")
        self.assertEqual(verdict["H83b"]["post_run_correction_sensitivity_verdict"], "PASS")

    def test_runner_has_no_forbidden_write_target(self):
        source = Path(exp.__file__).read_text()
        self.assertNotIn("paper_latex", source)
        self.assertNotIn("FIG_OUT", source)
        self.assertIn("math.ceil(n * r_hat)", source)
        self.assertNotIn("math.ceil(n * r_hat - 1e-12)", source)
        self.assertEqual(exp.RES, exp.E83 / "results")

    def test_invalid_floor_scripts_are_execution_disabled(self):
        scripts = exp.E83 / "scripts"
        names = (
            "run_exp83_amendment02_floor_invalid.py",
            "test_run_exp83_amendment02_floor_invalid.py",
        )
        before = {
            path.name: exp.sha256_bytes(path.read_bytes())
            for path in exp.RES.iterdir()
            if path.is_file()
        }
        for name in names:
            executable = scripts / name
            audit_copy = scripts / f"{name}.txt"
            self.assertFalse(executable.exists())
            self.assertTrue(audit_copy.exists())
            completed = subprocess.run(
                [sys.executable, str(audit_copy)],
                cwd=exp.E83,
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("EXECUTION DISABLED", completed.stderr)
        after = {
            path.name: exp.sha256_bytes(path.read_bytes())
            for path in exp.RES.iterdir()
            if path.is_file()
        }
        self.assertEqual(before, after)

    def test_saved_summary_when_present(self):
        summary_path = exp.RES / "summary83.json"
        if not summary_path.exists():
            self.skipTest("full summary has not been generated")
        summary = json.loads(summary_path.read_text())
        protocol = summary.get("protocol", {})
        if protocol.get("name") != "Experiment 83 post-run HB ceiling correction sensitivity":
            self.skipTest("historical summary is present")
        self.assertIn("AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md", protocol["amendment"])
        self.assertIn("ceil(n*r_hat)", protocol["p_value"])
        self.assertEqual(protocol["base_head"], exp.BASE_HEAD)
        self.assertEqual(protocol["prior_worker_base"], exp.PRIOR_WORKER_BASE)
        self.assertEqual(summary["completion"]["primary_split_evaluations_requested_per_method"], 12000)
        self.assertEqual(summary["completion"]["primary_split_evaluations_executed_per_method"], 12000)
        self.assertEqual(summary["completion"]["primary_split_evaluations_executed_by_method"], {"clustered": 12000, "naive": 12000})
        self.assertEqual(summary["completion"]["invalid_split_count"], 0)
        self.assertEqual(summary["completion"]["skipped_split_count"], 0)
        self.assertFalse(summary["completion"]["amendment02_floor_valid_for_general_fractional_losses"])
        self.assertTrue(summary["completion"]["post_run_correction_sensitivity_only"])
        self.assertFalse(summary["completion"]["independent_loss_assumption_proved"])
        self.assertFalse(summary["completion"]["original_protocol_closed"])
        self.assertFalse(summary["completion"]["probability_proof_closed"])
        splits_path = exp.RES / "splits83.json"
        self.assertEqual(exp.sha256_bytes(splits_path.read_bytes()), summary["artifacts"]["splits_sha256"])
        self.assertEqual(summary["artifacts"]["splits_sha256"], "dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501")
        self.assertEqual(
            exp.sha256_bytes((exp.RES / "summary83_amendment02_floor_invalid.json").read_bytes()),
            "09ccff3b32ad4667627de2c3074bae84705b80247892afb814d0e1e564774389",
        )
        self.assertIn("INVALID FOR GENERAL FRACTIONAL BOUNDED LOSSES", (exp.RES / "generated_results83_amendment02_floor_invalid.md").read_text())
        provenance = json.loads((exp.RES / "provenance83_amendment03.json").read_text())
        self.assertTrue(provenance["worker_base"]["all_match"])
        self.assertEqual(provenance["worker_base"]["campaign_input_hashes_passed"], 6)
        self.assertFalse(provenance["correction_parent"]["all_match"])
        self.assertEqual(provenance["correction_parent"]["campaign_input_hashes_passed"], 5)
        self.assertTrue(provenance["all_numerical_panel_sources_match_amendment02"])
        self.assertTrue(provenance["finite_population"]["match"])
        self.assertEqual(provenance["splits_sha256"], summary["artifacts"]["splits_sha256"])
        splits = json.loads(splits_path.read_text())
        for name in exp.PRIMARY + (exp.EXP79, exp.SYNTHETIC):
            panel = summary["panels"][name]
            event_name = "population_miscoverage" if name == exp.SYNTHETIC else "heldout_exceedance"
            if name == exp.SYNTHETIC:
                indices = np.asarray(splits["panels"][name]["calibration_indices"], dtype=np.int64)
                self.assertEqual(indices.shape, (1000, panel["n_cal_tasks"]))
                self.assertEqual(exp.sha256_array(indices), panel["split_sha256"])
            else:
                permutations = np.asarray(splits["panels"][name]["permutations"], dtype=np.int64)
                self.assertEqual(permutations.shape, (1000, panel["n_tasks"]))
                self.assertTrue(exp.verify_task_disjoint(permutations))
                self.assertEqual(exp.sha256_array(permutations), panel["split_sha256"])
            for alpha in exp.ALPHAS:
                alpha_key = f"{alpha:.2f}"
                for method in ("clustered", "naive"):
                    data = panel["by_alpha"][alpha_key][method]
                    total = data["executed_splits"]
                    selected = data["selected_count"]
                    event_count = data[f"{event_name}_count"]
                    self.assertEqual(data["requested_splits"], 1000)
                    self.assertEqual(total, 1000)
                    self.assertEqual(selected + data["non_selected_count"], 1000)
                    self.assertEqual(data[f"{event_name}_rate"], exp.r6(event_count / total))
                    self.assertEqual(data[f"{event_name}_wilson95"], exp.r6_list(exp.wilson_interval(event_count, total)))
                    self.assertEqual(data[f"conditional_{event_name}_count"], event_count)
                    self.assertEqual(data[f"conditional_{event_name}_denominator"], selected)
                    expected_conditional = exp.r6(event_count / selected) if selected else None
                    self.assertEqual(data[f"conditional_{event_name}_rate"], expected_conditional)
                    self.assertEqual(data[f"conditional_{event_name}_wilson95"], exp.r6_list(exp.wilson_interval(event_count, selected)))
                    self.assertEqual(data["selection_rate"], exp.r6(selected / total))
                    self.assertEqual(data["selection_wilson95"], exp.r6_list(exp.wilson_interval(selected, total)))
                    self.assertEqual(data["unconditional_acceptance"]["denominator"], 1000)
                    self.assertEqual(data["conditional_acceptance"]["denominator"], selected)
                    for acceptance_key in ("unconditional_acceptance", "conditional_acceptance"):
                        acceptance = data[acceptance_key]
                        denominator = acceptance["denominator"]
                        if acceptance["mean"] is None:
                            self.assertEqual(denominator, 0)
                            self.assertIsNone(acceptance["ci95"])
                        elif denominator < 2:
                            self.assertIsNone(acceptance["ci95"])
                        else:
                            critical = float(exp.student_t.ppf(0.975, denominator - 1))
                            half = critical * acceptance["sd"] / math.sqrt(denominator)
                            expected_interval = [
                                exp.r6(max(0.0, acceptance["mean"] - half)),
                                exp.r6(min(1.0, acceptance["mean"] + half)),
                            ]
                            for actual, expected in zip(acceptance["ci95"], expected_interval):
                                self.assertAlmostEqual(actual, expected, delta=2e-6)
        pairs = summary["hypotheses"]["H83a"]["pair_results"]
        self.assertEqual(len(pairs), 12)
        self.assertEqual(summary["hypotheses"]["H83a"]["pairs_total"], 12)
        for pair in pairs:
            panel = summary["panels"][pair["benchmark"]]
            alpha_key = f"{pair['alpha']:.2f}"
            clustered = panel["by_alpha"][alpha_key]["clustered"]
            naive = panel["by_alpha"][alpha_key]["naive"]
            self.assertEqual(pair["clustered_denominator"], clustered["executed_splits"])
            self.assertEqual(pair["naive_denominator"], naive["executed_splits"])
            self.assertNotIn("denominator", pair)
            self.assertEqual(pair["conditional_clustered_exceedance_rate"], clustered["conditional_heldout_exceedance_rate"])
            self.assertEqual(pair["conditional_naive_exceedance_rate"], naive["conditional_heldout_exceedance_rate"])
        diagnostic = summary["hypotheses"]["H83a"]["selection_diagnostic"]
        self.assertEqual(diagnostic["pairs_total"], 12)
        self.assertEqual(diagnostic["pairs_with_zero_clustered_selection"], sum(pair["clustered_selected_count"] == 0 for pair in pairs))
        self.assertEqual(diagnostic["pairs_with_zero_clustered_selection"] + diagnostic["pairs_with_any_clustered_selection"], 12)
        self.assertFalse(diagnostic["decision_rule_changed"])
        expected_conditional_above = sum(
            pair["conditional_clustered_denominator"] > 0
            and pair["conditional_clustered_exceedance_rate"] > 0.07 + 1e-12
            for pair in pairs
        )
        self.assertEqual(diagnostic["pairs_with_selection_and_conditional_rate_above_0_07"], expected_conditional_above)
        self.assertEqual(diagnostic["conditional_rate_threshold"], 0.07)
        self.assertEqual(summary["hypotheses"]["H83b"]["panels_total"], 4)
        h83b_pairs = summary["hypotheses"]["H83b"]["pair_results"]
        self.assertEqual(len(h83b_pairs), 12)
        self.assertNotEqual(h83b_pairs, pairs)
        self.assertEqual(sum(pair["naive_above_delta"] for pair in h83b_pairs), 3)
        self.assertEqual(summary["hypotheses"]["H83b"]["panels_passed"], 1)
        self.assertEqual(summary["hypotheses"]["H83b"]["post_run_correction_sensitivity_verdict"], "FAIL")
        for pair in h83b_pairs:
            self.assertNotIn("pass", pair)
            self.assertEqual(pair["threshold"], 0.05)
            self.assertEqual(pair["criterion"], "unconditional naive held-out exceedance > 0.05")
            self.assertEqual(pair["naive_above_delta"], pair["naive_exceedance_rate"] > 0.05)
        for hypothesis in ("H83a", "H83b"):
            self.assertEqual(
                summary["hypotheses"][hypothesis]["verdict_scope"],
                "POST_RUN_AMENDMENT_03_SENSITIVITY_NOT_PROSPECTIVE_OR_ORIGINAL_CLOSURE",
            )
            self.assertIn("post_run_correction_sensitivity_verdict", summary["hypotheses"][hypothesis])


def main() -> None:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Experiment83Tests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    run_timestamp = exp.RUN_TIMESTAMP
    summary_path = exp.RES / "summary83.json"
    if summary_path.exists():
        protocol = json.loads(summary_path.read_text()).get("protocol", {})
        run_timestamp = protocol.get("run_timestamp", run_timestamp)
    receipt = {
        "run_timestamp": run_timestamp,
        "command": "python3 scripts/test_run_exp83.py",
        "outcome": "passed" if result.wasSuccessful() else "failed",
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
        "failure_details": [str(value) for value in result.failures],
        "error_details": [str(value) for value in result.errors],
        "source_sha256": exp.sha256_bytes(Path(exp.__file__).read_bytes()),
        "test_source_sha256": exp.sha256_bytes(Path(__file__).read_bytes()),
    }
    (exp.RES / "test83_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    if not result.wasSuccessful():
        raise SystemExit(1)
    print(f"EXP83_TESTS_PASS tests_run={result.testsRun} skipped={len(result.skipped)}")


if __name__ == "__main__":
    main()

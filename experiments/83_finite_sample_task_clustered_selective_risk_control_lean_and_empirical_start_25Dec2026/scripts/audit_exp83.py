#!/usr/bin/env python3
"""Independently recompute every Experiment 83 method-alpha cell from saved splits.

The frozen loaders, threshold grid, and seeds are shared with the runner. Split
traversal, threshold selection, the published ceiling p-value implementation, risk
evaluation, and acceptance accumulation are implemented separately here. This is
numerical verification, not a proof of independence or mathematical validity.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.stats import binom

import run_exp83 as exp


def reference_pvalue(r_hat: float, n: int, alpha: float) -> float:
    """Separate implementation of LTT Proposition 1 Equation 6 using ceiling."""
    if n <= 0:
        raise ValueError("n must be positive")
    if not math.isfinite(r_hat) or not 0.0 <= r_hat <= 1.0:
        raise ValueError("r_hat must lie in [0,1]")
    if not 0.0 < alpha < 1.0:
        raise ValueError("alpha must lie strictly between 0 and 1")
    if r_hat >= alpha:
        return 1.0
    eps = 1e-12
    r = min(1.0 - eps, max(eps, r_hat))
    a = min(1.0 - eps, max(eps, alpha))
    divergence = r * math.log(r / a) + (1.0 - r) * math.log((1.0 - r) / (1.0 - a))
    hoeffding = math.exp(-n * max(0.0, divergence))
    k = min(n, max(0, math.ceil(n * r_hat)))
    bentkus = math.e * float(binom.cdf(k, n, alpha))
    return min(1.0, hoeffding, bentkus)


def reference_select(calibration: dict[float, list[float]], alpha: float):
    selected = None
    for threshold in exp.LAMBDA_GRID:
        values = calibration[threshold]
        mean = sum(values) / len(values)
        if reference_pvalue(mean, len(values), alpha) <= exp.DELTA:
            selected = threshold
        else:
            break
    return selected


def empty_cells(event_name: str) -> dict:
    return {
        f"{alpha:.2f}": {
            method: {"event": 0, "selected": 0, "unconditional_sum": 0.0, "conditional_sum": 0.0}
            for method in ("clustered", "naive")
        }
        for alpha in exp.ALPHAS
    }


def reference_real_panel(panel: exp.Panel, permutations: list[list[int]]) -> dict:
    tasks = sorted({item["task_id"] for item in panel.items})
    by_task = {
        task: [index for index, item in enumerate(panel.items) if item["task_id"] == task]
        for task in tasks
    }
    accepted = {}
    losses = {}
    task_losses = {}
    for threshold in exp.LAMBDA_GRID:
        accepted[threshold] = [item["score"] >= threshold for item in panel.items]
        losses[threshold] = [
            float(accepted[threshold][index] and item["defect"] == 1)
            for index, item in enumerate(panel.items)
        ]
        task_losses[threshold] = [
            sum(losses[threshold][index] for index in by_task[task]) / len(by_task[task])
            for task in tasks
        ]
    task_index = {task: index for index, task in enumerate(tasks)}
    n_cal = len(tasks) // 2
    cells = empty_cells("heldout_exceedance")
    for permutation in permutations:
        cal_tasks = [task_index[tasks[int(index)]] for index in permutation[:n_cal]]
        test_tasks = [task_index[tasks[int(index)]] for index in permutation[n_cal:]]
        cal_items = [index for task in cal_tasks for index in by_task[tasks[task]]]
        test_items = [index for task in test_tasks for index in by_task[tasks[task]]]
        calibration = {
            "clustered": {
                threshold: [task_losses[threshold][task] for task in cal_tasks]
                for threshold in exp.LAMBDA_GRID
            },
            "naive": {
                threshold: [losses[threshold][index] for index in cal_items]
                for threshold in exp.LAMBDA_GRID
            },
        }
        for alpha in exp.ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                threshold = reference_select(calibration[method], alpha)
                if threshold is None:
                    continue
                cell = cells[alpha_key][method]
                cell["selected"] += 1
                test_risk = sum(task_losses[threshold][task] for task in test_tasks) / len(test_tasks)
                if test_risk > alpha + 1e-12:
                    cell["event"] += 1
                acceptance = sum(accepted[threshold][index] for index in test_items) / len(test_items)
                cell["unconditional_sum"] += acceptance
                cell["conditional_sum"] += acceptance
    return cells


def compare_cell(mismatches: list[dict], name: str, alpha: str, method: str, event_name: str, expected: dict, actual: dict, total: int) -> None:
    conditional_rate = actual["event"] / actual["selected"] if actual["selected"] else None
    comparisons = {
        f"{event_name}_count": actual["event"],
        f"{event_name}_rate": exp.r6(actual["event"] / total),
        f"conditional_{event_name}_count": actual["event"],
        f"conditional_{event_name}_denominator": actual["selected"],
        f"conditional_{event_name}_rate": exp.r6(conditional_rate),
        "selected_count": actual["selected"],
        "selection_rate": exp.r6(actual["selected"] / total),
        "unconditional_acceptance_mean": exp.r6(actual["unconditional_sum"] / total),
        "conditional_acceptance_mean": (
            exp.r6(actual["conditional_sum"] / actual["selected"]) if actual["selected"] else None
        ),
    }
    expected_values = {
        f"{event_name}_count": expected[f"{event_name}_count"],
        f"{event_name}_rate": expected[f"{event_name}_rate"],
        f"conditional_{event_name}_count": expected[f"conditional_{event_name}_count"],
        f"conditional_{event_name}_denominator": expected[f"conditional_{event_name}_denominator"],
        f"conditional_{event_name}_rate": expected[f"conditional_{event_name}_rate"],
        "selected_count": expected["selected_count"],
        "selection_rate": expected["selection_rate"],
        "unconditional_acceptance_mean": expected["unconditional_acceptance"]["mean"],
        "conditional_acceptance_mean": expected["conditional_acceptance"]["mean"],
    }
    for field, actual_value in comparisons.items():
        expected_value = expected_values[field]
        if actual_value != expected_value:
            mismatches.append({
                "panel": name,
                "alpha": alpha,
                "method": method,
                "field": field,
                "expected": expected_value,
                "actual": actual_value,
            })


def reference_finite_population(summary_panel: dict, calibration_indices: list[list[int]]) -> tuple[dict, dict, dict]:
    n_pop = summary_panel["n_population_tasks"]
    n_cal = summary_panel["n_cal_tasks"]
    k_per_task = summary_panel["k_per_task"]
    seed = summary_panel["split_seed"]
    rng = np.random.default_rng(seed + 777)
    defects = (rng.random(n_pop) < 0.20).astype(np.int64)
    base = np.where(
        defects == 0,
        rng.normal(0.75, 0.18, n_pop),
        rng.normal(0.55, 0.18, n_pop),
    )
    scores = np.clip(base[:, None] + rng.normal(0.0, 0.03, (n_pop, k_per_task)), 0.0, 1.0)
    defect_matrix = defects[:, None] * np.ones((1, k_per_task), dtype=np.int64)
    accepted = {}
    losses = {}
    task_losses = {}
    risks = {}
    acceptances = {}
    for threshold in exp.LAMBDA_GRID:
        accepted[threshold] = scores >= threshold
        losses[threshold] = (accepted[threshold] & (defect_matrix == 1)).astype(float)
        task_losses[threshold] = losses[threshold].mean(axis=1)
        risks[threshold] = float(task_losses[threshold].mean())
        acceptances[threshold] = float(accepted[threshold].mean())
    cells = empty_cells("population_miscoverage")
    for indices in calibration_indices:
        calibration = {
            "clustered": {
                threshold: [float(task_losses[threshold][int(index)]) for index in indices]
                for threshold in exp.LAMBDA_GRID
            },
            "naive": {
                threshold: [float(value) for index in indices for value in losses[threshold][int(index)]]
                for threshold in exp.LAMBDA_GRID
            },
        }
        for alpha in exp.ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                threshold = reference_select(calibration[method], alpha)
                if threshold is None:
                    continue
                cell = cells[alpha_key][method]
                cell["selected"] += 1
                if risks[threshold] > alpha + 1e-12:
                    cell["event"] += 1
                acceptance = acceptances[threshold]
                cell["unconditional_sum"] += acceptance
                cell["conditional_sum"] += acceptance
    return cells, risks, acceptances


def reference_h83b_records(summary: dict) -> tuple[list[dict], list[dict], str]:
    pairs = []
    panels = []
    for name in exp.PRIMARY:
        panel = summary["panels"][name]
        any_alpha = False
        for alpha in exp.ALPHAS:
            naive = panel["by_alpha"][f"{alpha:.2f}"]["naive"]
            total = naive["executed_splits"]
            rate = naive["heldout_exceedance_count"] / total
            above = rate > exp.DELTA
            any_alpha = any_alpha or above
            pairs.append({
                "benchmark": name,
                "alpha": alpha,
                "naive_exceedance_count": naive["heldout_exceedance_count"],
                "naive_selected_count": naive["selected_count"],
                "naive_denominator": total,
                "naive_exceedance_rate": exp.r6(rate),
                "conditional_naive_exceedance_rate": naive["conditional_heldout_exceedance_rate"],
                "conditional_naive_denominator": naive["conditional_heldout_exceedance_denominator"],
                "threshold": exp.DELTA,
                "criterion": "unconditional naive held-out exceedance > 0.05",
                "naive_above_delta": above,
            })
        panels.append({
            "benchmark": name,
            "any_alpha_naive_above_delta": any_alpha,
            "limitation": panel["limitation"],
        })
    verdict = "PASS" if all(panel["any_alpha_naive_above_delta"] for panel in panels) else "FAIL"
    return pairs, panels, verdict


def main() -> None:
    summary_path = exp.RES / "summary83.json"
    splits_path = exp.RES / "splits83.json"
    summary = json.loads(summary_path.read_text())
    splits = json.loads(splits_path.read_text())
    mismatches = []
    cells_checked = 0
    split_method_evaluations = 0
    panels = {panel.name: panel for panel in exp.load_panels()}
    for name, panel in panels.items():
        actual = reference_real_panel(panel, splits["panels"][name]["permutations"])
        for alpha in exp.ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                compare_cell(
                    mismatches,
                    name,
                    alpha_key,
                    method,
                    "heldout_exceedance",
                    summary["panels"][name]["by_alpha"][alpha_key][method],
                    actual[alpha_key][method],
                    exp.B_SPLITS,
                )
                cells_checked += 1
                split_method_evaluations += exp.B_SPLITS
        print(f"EXP83_INDEPENDENT_REAL_DONE {name}")

    name = exp.SYNTHETIC
    actual, risks, acceptances = reference_finite_population(
        summary["panels"][name],
        splits["panels"][name]["calibration_indices"],
    )
    for threshold in exp.LAMBDA_GRID:
        threshold_key = f"{threshold:.2f}"
        if exp.r6(risks[threshold]) != summary["panels"][name]["population_risk_by_threshold"][threshold_key]:
            mismatches.append({"panel": name, "field": "population_risk", "threshold": threshold_key})
        if exp.r6(acceptances[threshold]) != summary["panels"][name]["population_acceptance_by_threshold"][threshold_key]:
            mismatches.append({"panel": name, "field": "population_acceptance", "threshold": threshold_key})
    for alpha in exp.ALPHAS:
        alpha_key = f"{alpha:.2f}"
        for method in ("clustered", "naive"):
            compare_cell(
                mismatches,
                name,
                alpha_key,
                method,
                "population_miscoverage",
                summary["panels"][name]["by_alpha"][alpha_key][method],
                actual[alpha_key][method],
                exp.B_SPLITS,
            )
            cells_checked += 1
            split_method_evaluations += exp.B_SPLITS
    print(f"EXP83_INDEPENDENT_SYNTHETIC_DONE {name}")

    expected_pairs, expected_panels, expected_verdict = reference_h83b_records(summary)
    actual_h83b = summary["hypotheses"]["H83b"]
    if actual_h83b["pair_results"] != expected_pairs:
        mismatches.append({"field": "H83b.pair_results", "expected": expected_pairs, "actual": actual_h83b["pair_results"]})
    if any("pass" in row for row in actual_h83b["pair_results"]):
        mismatches.append({"field": "H83b.pair_results", "error": "ambiguous generic pass field"})
    if actual_h83b["panel_results"] != expected_panels:
        mismatches.append({"field": "H83b.panel_results", "expected": expected_panels, "actual": actual_h83b["panel_results"]})
    if actual_h83b["post_run_correction_sensitivity_verdict"] != expected_verdict:
        mismatches.append({"field": "H83b.verdict", "expected": expected_verdict, "actual": actual_h83b["post_run_correction_sensitivity_verdict"]})

    receipt = {
        "label": "Independent numerical recomputation; not a proof",
        "command": "python3 scripts/audit_exp83.py",
        "run_timestamp": summary["protocol"]["run_timestamp"],
        "method": "separate split traversal, threshold selection, risk evaluation, and acceptance accumulation over saved split indices",
        "shared_components": "frozen loaders, threshold grid, and seeds; the published ceiling p-value is implemented separately here",
        "p_value_formula": "ceil(n*r_hat) per Learn then Test Proposition 1 Equation 6; Amendment 02 floor is invalid for general fractional losses",
        "independent_random_draws": 6000,
        "evaluation_count_scope": "each saved draw is reused across three alphas and two methods; 36,000 split-method evaluations are not 36,000 independent observations",
        "cells_checked": cells_checked,
        "split_method_evaluations_checked": split_method_evaluations,
        "hypothesis_records_checked": {"H83b_pairs": len(expected_pairs), "H83b_panels": len(expected_panels)},
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "outcome": "passed" if not mismatches else "failed",
        "scope": "all 24 primary, 6 Exp79, and 6 finite-population method-alpha cells; event counts/rates, conditional counts/rates, selection counts/rates, unconditional and conditional acceptance means, all finite-population threshold risks, and 12 H83b-specific pair records plus four panel records and the panel-level verdict",
        "not_covered": "interval formulas are checked against saved rounded summaries by scripts/test_run_exp83.py; raw split-level coverage, shared loaders, real-panel independence, and general mathematical validity are not proved",
        "summary_sha256": exp.sha256_bytes(summary_path.read_bytes()),
        "splits_sha256": exp.sha256_bytes(splits_path.read_bytes()),
        "runner_sha256": exp.sha256_bytes(Path(exp.__file__).read_bytes()),
        "audit_sha256": exp.sha256_bytes(Path(__file__).read_bytes()),
    }
    receipt_path = exp.RES / "independent_audit83.json"
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n")
    if mismatches:
        print(f"EXP83_INDEPENDENT_AUDIT_FAIL mismatches={len(mismatches)}")
        raise SystemExit(1)
    print(f"EXP83_INDEPENDENT_AUDIT_PASS cells={cells_checked} split_method_evaluations={split_method_evaluations}")


if __name__ == "__main__":
    main()

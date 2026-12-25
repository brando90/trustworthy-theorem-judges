#!/usr/bin/env python3
"""Experiment 83 post-run Hoeffding-Bentkus ceiling-correction sensitivity.

Protocol: AMENDMENT_02 is preserved as invalid floor-based history and
AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md governs this post-run
sensitivity. The original preregistration is preserved separately. This runner
uses frozen CPU receipts only, writes only inside Experiment 83, and does not
claim independent real-panel losses, original-protocol closure, or a Lean
probability proof.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import os
import platform
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import scipy
from scipy.stats import binom, t as student_t

E83 = Path(__file__).resolve().parents[1]
ROOT = E83.parents[1]
RES = E83 / "results"
BASE_HEAD = "5af8e3f3b65fd0bb23406bed60d81965163d2eea"
PRIOR_WORKER_BASE = "82ed00c5ff4087557fb887746c9f0e4d2846459c"
SEED = 2026122583
B_SPLITS = 1000
DELTA = 0.05
ALPHAS = (0.05, 0.10, 0.15)
LAMBDA_GRID = tuple(round(0.95 - 0.05 * k, 2) for k in range(19))
FLOOR = 1e-3
RUN_TIMESTAMP = os.environ.get("EXP83_RUN_TIMESTAMP", "12-25-2026 15:44 CST")

EXP50 = "Exp50_Human449_Astra"
EXP68 = "Exp68_DefaultM1L_Astra"
EXP70 = "Exp70_DefaultM1L_Astra_AvailableCase"
EXP81 = "Exp81_M1Equiv_Astra"
EXP79 = "Exp79_VB256_M1equiv_Opus_Secondary"
SYNTHETIC = "FinitePopulation_Clustered_100x6_Secondary"
PRIMARY = (EXP50, EXP68, EXP70, EXP81)
SECONDARY = (EXP79, SYNTHETIC)
SEEDS = {
    EXP50: 2026122583,
    EXP68: 2026125583,
    EXP70: 2026126583,
    EXP81: 2026127583,
    EXP79: 2026123583,
    SYNTHETIC: 2026124583,
}
EXP70_MISSING = "default_m1l__T3_state_interval_01_contains__A__S_B"


@dataclass
class Panel:
    name: str
    role: str
    seed: int
    items: list[dict]
    sources: dict
    expected_items: int
    expected_tasks: int
    missing_predictions: list[str]
    limitation: str
    n_ratings: int | None = None


def r6(value):
    if value is None:
        return None
    result = round(float(value), 6)
    return 0.0 if result == -0.0 else result


def r6_list(values):
    if values is None:
        return None
    return [r6(value) for value in values]


def sha256_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha256_array(value: np.ndarray) -> str:
    return sha256_bytes(np.ascontiguousarray(value).tobytes())


def source_records(sources: dict[str, Path]) -> dict:
    return {
        name: {
            "path": str(path.relative_to(ROOT)),
            "sha256": sha256_bytes(path.read_bytes()),
        }
        for name, path in sources.items()
    }


def read_jsonl(path: Path):
    with path.open() as handle:
        for line_number, line in enumerate(handle, 1):
            if line.strip():
                record = json.loads(line)
                if not isinstance(record, dict):
                    raise ValueError(f"{path}:{line_number}: expected a JSON object")
                yield record


def norm_prob(values) -> np.ndarray:
    probabilities = np.maximum(np.asarray(values, dtype=float), FLOOR)
    if probabilities.shape != (6,) or not np.all(np.isfinite(probabilities)):
        raise ValueError("expected six finite forecast probabilities")
    total = float(probabilities.sum())
    if total <= 0:
        raise ValueError("forecast probabilities have zero mass")
    return probabilities / total


def validate_items(items: list[dict]) -> None:
    identifiers = [item["item_id"] for item in items]
    if len(identifiers) != len(set(identifiers)):
        raise ValueError("duplicate item identifiers")
    for item in items:
        if not item["task_id"]:
            raise ValueError(f"empty task identifier for {item['item_id']}")
        if not math.isfinite(item["score"]) or not 0.0 <= item["score"] <= 1.0:
            raise ValueError(f"invalid score for {item['item_id']}")
        if item["defect"] not in (0, 1):
            raise ValueError(f"invalid defect for {item['item_id']}")


def load_exp50() -> Panel:
    ratings_dir = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026"
    predictions_dir = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results"
    paths = {
        "exp50_ratings_old": ratings_dir / "human_ratings_old_11-24-2026.csv",
        "exp50_ratings_new": ratings_dir / "human_ratings_new_11-24-2026.csv",
        "exp50_astra_predictions": predictions_dir / "h4_codex_astra_11-26-2026.jsonl",
    }
    rated = {}
    for key in ("exp50_ratings_old", "exp50_ratings_new"):
        with paths[key].open(newline="") as handle:
            for row in csv.DictReader(handle):
                rated[row["item"]] = {
                    "task_id": row["task"],
                    "ratings": [int(value) for value in row["ratings_sorted_0to5_rater_identity_removed"].split()],
                }
    predictions = {}
    for row in read_jsonl(paths["exp50_astra_predictions"]):
        if row.get("status") == "ok" and row.get("id") in rated:
            predictions[row["id"]] = norm_prob(row["parsed"]["probs"])
    items = []
    missing = []
    for item_id in sorted(rated):
        if item_id not in predictions:
            missing.append(item_id)
            continue
        ratings = rated[item_id]["ratings"]
        mean_rating = float(np.mean(ratings))
        probability = predictions[item_id]
        items.append({
            "item_id": item_id,
            "task_id": rated[item_id]["task_id"],
            "score": float(probability[4] + probability[5]),
            "defect": int(mean_rating <= 3.0),
        })
    validate_items(items)
    return Panel(
        name=EXP50,
        role="primary",
        seed=SEEDS[EXP50],
        items=items,
        sources=source_records(paths),
        expected_items=len(rated),
        expected_tasks=len({value["task_id"] for value in rated.values()}),
        missing_predictions=missing,
        limitation="None found; all 175 Astra predictions and 449 ratings load.",
        n_ratings=sum(len(value["ratings"]) for value in rated.values()),
    )


def load_m1l_panel(name: str, experiment: int, folder: str) -> Panel:
    result_dir = ROOT / "experiments" / folder / "results"
    paths = {
        f"exp{experiment}_bank_m1l": result_dir / f"bank{experiment}_m1l.json",
        f"exp{experiment}_astra_predictions": result_dir / f"preds{experiment}_gpt-6-astra.jsonl",
    }
    bank = json.loads(paths[f"exp{experiment}_bank_m1l"].read_text())
    predictions = {}
    for row in read_jsonl(paths[f"exp{experiment}_astra_predictions"]):
        request_id = row.get("req_id")
        if row.get("status") == "ok" and row.get("p") is not None and request_id not in predictions:
            predictions[request_id] = float(row["p"])
    items = []
    missing = []
    for row in bank:
        request_id = f"default_m1l__{row['id']}"
        if request_id not in predictions:
            missing.append(request_id)
            continue
        items.append({
            "item_id": row["id"],
            "task_id": row["task_id"],
            "score": predictions[request_id],
            "defect": 1 - int(row["y"]),
        })
    validate_items(items)
    limitation = "None found; all 96 Astra default_m1l predictions load."
    if experiment == 70:
        limitation = (
            "Available-case post-run correction panel: 63/64 predictions load; missing "
            f"{EXP70_MISSING}. No score is imputed; the original full-panel cell is unresolved. "
            "Experiment 70's branch-literal overlap and unmet original cue-gate caveats also apply."
        )
    return Panel(
        name=name,
        role="primary",
        seed=SEEDS[name],
        items=items,
        sources=source_records(paths),
        expected_items=len(bank),
        expected_tasks=len({row["task_id"] for row in bank}),
        missing_predictions=missing,
        limitation=limitation,
    )


def load_m1_equiv_panel(name: str, experiment: int, folder: str, model_file: str, role: str) -> Panel:
    result_dir = ROOT / "experiments" / folder / "results"
    paths = {
        f"exp{experiment}_bank": result_dir / f"bank{experiment}.json",
        f"exp{experiment}_predictions": result_dir / model_file,
    }
    bank = json.loads(paths[f"exp{experiment}_bank"].read_text())
    predictions = {}
    for row in read_jsonl(paths[f"exp{experiment}_predictions"]):
        if row.get("status") == "ok" and row.get("mode") == "M1_equiv" and row.get("p_sound") is not None:
            predictions[row["item_id"]] = float(row["p_sound"])
    items = []
    missing = []
    for row in bank:
        if row["id"] not in predictions:
            missing.append(row["id"])
            continue
        items.append({
            "item_id": row["id"],
            "task_id": row["task_id"],
            "score": predictions[row["id"]],
            "defect": 1 - int(row["y"]),
        })
    validate_items(items)
    limitation = f"All {len(bank)} frozen M1_equiv predictions load."
    if role == "secondary":
        limitation += " Secondary diagnostic only; excluded from primary H83a/H83b denominators."
    return Panel(
        name=name,
        role=role,
        seed=SEEDS[name],
        items=items,
        sources=source_records(paths),
        expected_items=len(bank),
        expected_tasks=len({row["task_id"] for row in bank}),
        missing_predictions=missing,
        limitation=limitation,
    )


def load_panels() -> list[Panel]:
    return [
        load_exp50(),
        load_m1l_panel(
            EXP68,
            68,
            "68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026",
        ),
        load_m1l_panel(
            EXP70,
            70,
            "70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026",
        ),
        load_m1_equiv_panel(
            EXP81,
            81,
            "81_ref_free_executable_oracle_and_dual_witness_40_multidomain_vb256_start_25Dec2026",
            "preds81_gpt-6-astra.jsonl",
            "primary",
        ),
        load_m1_equiv_panel(
            EXP79,
            79,
            "79_vb256_cue_free_wrong_program_certified_completeness_start_25Dec2026",
            "preds79_claude-opus-5-5.jsonl",
            "secondary",
        ),
    ]


def hb_pvalue(r_hat: float, n: int, alpha: float) -> float:
    """Hybrid Hoeffding-Bentkus p-value for independent [0,1] losses.

    The binomial tail uses literal ceil(n * r_hat), as in Learn then Test
    Proposition 1 Equation 6 (https://arxiv.org/html/2110.01052v3). No epsilon
    subtraction is applied because it can round a legitimate value just above an
    integer down to that integer. Floating-point input remains a numerical
    approximation, not exact real arithmetic. Amendment 02's floor rule is invalid
    for general fractional losses. Independence is an assumption, not something
    established by task-disjoint fixed-panel splits.
    """
    if n <= 0:
        raise ValueError("n must be positive")
    if not math.isfinite(r_hat) or not 0.0 <= r_hat <= 1.0:
        raise ValueError("r_hat must lie in [0,1]")
    if not 0.0 < alpha < 1.0:
        raise ValueError("alpha must lie strictly between 0 and 1")
    if r_hat >= alpha:
        return 1.0
    eps = 1e-12
    r = max(eps, min(1.0 - eps, r_hat))
    a = max(eps, min(1.0 - eps, alpha))
    kl = r * math.log(r / a) + (1.0 - r) * math.log((1.0 - r) / (1.0 - a))
    p_hoeffding = math.exp(-n * max(0.0, kl))
    k = min(n, max(0, int(math.ceil(n * r_hat))))
    p_bentkus = math.e * float(binom.cdf(k, n, alpha))
    return min(1.0, p_hoeffding, p_bentkus)


def select_threshold_fixed_seq(cal_losses: dict[float, np.ndarray], alpha: float, delta: float = DELTA):
    """Traverse descending thresholds and stop at the first non-rejection."""
    best = None
    for threshold in LAMBDA_GRID:
        values = np.asarray(cal_losses[threshold], dtype=float)
        if values.size == 0:
            raise ValueError("empty calibration losses")
        if hb_pvalue(float(values.mean()), len(values), alpha) <= delta:
            best = threshold
        else:
            break
    return best


def wilson_interval(successes: int, total: int) -> list[float] | None:
    if total == 0:
        return None
    if successes < 0 or successes > total:
        raise ValueError("invalid binomial count")
    z = 1.959963984540054
    proportion = successes / total
    denominator = 1.0 + z * z / total
    center = (proportion + z * z / (2.0 * total)) / denominator
    half = z * math.sqrt(proportion * (1.0 - proportion) / total + z * z / (4.0 * total * total)) / denominator
    lower = 0.0 if successes == 0 else max(0.0, center - half)
    upper = 1.0 if successes == total else min(1.0, center + half)
    return [lower, upper]


def mean_summary(values) -> dict:
    array = np.asarray(values, dtype=float)
    total = int(array.size)
    if total == 0:
        return {
            "denominator": 0,
            "mean": None,
            "sd": None,
            "ci95": None,
            "method": "undefined: no selected splits",
        }
    mean = float(array.mean())
    if total < 2:
        return {
            "denominator": total,
            "mean": r6(mean),
            "sd": None,
            "ci95": None,
            "method": "interval unavailable: fewer than two split draws",
        }
    sd = float(array.std(ddof=1))
    critical = float(student_t.ppf(0.975, total - 1))
    half = critical * sd / math.sqrt(total)
    return {
        "denominator": total,
        "mean": r6(mean),
        "sd": r6(sd),
        "ci95": [r6(max(0.0, mean - half)), r6(min(1.0, mean + half))],
        "method": "two-sided 95% Student-t interval across independent split draws, clipped to [0,1]",
    }


def new_accumulator(total: int) -> dict:
    return {
        "event": 0,
        "selected": 0,
        "unconditional": np.zeros(total, dtype=float),
        "conditional": [],
        "thresholds": Counter(),
    }


def accumulator_metrics(accumulator: dict, total: int, event_name: str) -> dict:
    event = accumulator["event"]
    selected = accumulator["selected"]
    conditional_event_rate = event / selected if selected else None
    return {
        "requested_splits": total,
        "executed_splits": total,
        f"{event_name}_count": event,
        f"{event_name}_rate": r6(event / total),
        f"{event_name}_wilson95": r6_list(wilson_interval(event, total)),
        f"conditional_{event_name}_count": event,
        f"conditional_{event_name}_denominator": selected,
        f"conditional_{event_name}_rate": r6(conditional_event_rate),
        f"conditional_{event_name}_wilson95": r6_list(wilson_interval(event, selected)),
        "selected_count": selected,
        "non_selected_count": total - selected,
        "selection_rate": r6(selected / total),
        "selection_wilson95": r6_list(wilson_interval(selected, total)),
        "unconditional_acceptance": mean_summary(accumulator["unconditional"]),
        "conditional_acceptance": mean_summary(accumulator["conditional"]),
        "selected_threshold_counts": dict(sorted(accumulator["thresholds"].items())),
    }


def make_permutations(n_tasks: int, seed: int, total: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    return np.asarray([rng.permutation(n_tasks) for _ in range(total)], dtype=np.int64)


def verify_task_disjoint(splits: np.ndarray) -> bool:
    n_tasks = splits.shape[1]
    n_cal = n_tasks // 2
    for row in splits:
        if len(set(int(value) for value in row)) != n_tasks:
            return False
        if not set(int(value) for value in row[:n_cal]).isdisjoint(int(value) for value in row[n_cal:]):
            return False
    return True


def evaluate_real_panel(panel: Panel, total: int = B_SPLITS) -> tuple[dict, np.ndarray]:
    tasks = sorted({item["task_id"] for item in panel.items})
    n_tasks = len(tasks)
    if n_tasks < 2:
        raise ValueError(f"{panel.name}: at least two tasks are required")
    task_items = [
        np.asarray([index for index, item in enumerate(panel.items) if item["task_id"] == task], dtype=np.int64)
        for task in tasks
    ]
    scores = np.asarray([item["score"] for item in panel.items], dtype=float)
    defects = np.asarray([item["defect"] for item in panel.items], dtype=np.int64)
    accepted = {}
    losses = {}
    task_losses = {}
    for threshold in LAMBDA_GRID:
        accepted[threshold] = scores >= threshold
        losses[threshold] = (accepted[threshold] & (defects == 1)).astype(float)
        task_losses[threshold] = np.asarray([float(losses[threshold][indices].mean()) for indices in task_items])

    splits = make_permutations(n_tasks, panel.seed, total)
    if not verify_task_disjoint(splits):
        raise AssertionError(f"{panel.name}: task-disjoint split validation failed")
    n_cal = n_tasks // 2
    accumulators = {
        f"{alpha:.2f}": {method: new_accumulator(total) for method in ("clustered", "naive")}
        for alpha in ALPHAS
    }
    for split_index, permutation in enumerate(splits):
        cal_tasks = permutation[:n_cal]
        test_tasks = permutation[n_cal:]
        cal_items = np.concatenate([task_items[index] for index in cal_tasks])
        test_items = np.concatenate([task_items[index] for index in test_tasks])
        calibration_losses = {
            "clustered": {threshold: task_losses[threshold][cal_tasks] for threshold in LAMBDA_GRID},
            "naive": {threshold: losses[threshold][cal_items] for threshold in LAMBDA_GRID},
        }
        for alpha in ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                accumulator = accumulators[alpha_key][method]
                threshold = select_threshold_fixed_seq(calibration_losses[method], alpha)
                if threshold is None:
                    accumulator["thresholds"]["none"] += 1
                    continue
                accumulator["selected"] += 1
                accumulator["thresholds"][f"{threshold:.2f}"] += 1
                test_risk = float(task_losses[threshold][test_tasks].mean())
                if test_risk > alpha + 1e-12:
                    accumulator["event"] += 1
                acceptance = float(accepted[threshold][test_items].mean())
                accumulator["unconditional"][split_index] = acceptance
                accumulator["conditional"].append(acceptance)

    by_alpha = {}
    for alpha in ALPHAS:
        alpha_key = f"{alpha:.2f}"
        by_alpha[alpha_key] = {
            method: accumulator_metrics(accumulators[alpha_key][method], total, "heldout_exceedance")
            for method in ("clustered", "naive")
        }
    result = {
        "role": panel.role,
        "metric_type": "finite_heldout_exceedance",
        "event_definition": "selected split has unweighted mean test-task loss > alpha; non-selected splits are non-events and remain in the denominator",
        "n_tasks": n_tasks,
        "n_tasks_expected": panel.expected_tasks,
        "n_cal_tasks": n_cal,
        "n_test_tasks": n_tasks - n_cal,
        "n_items": len(panel.items),
        "n_items_expected": panel.expected_items,
        "n_defective_items": int(sum(item["defect"] for item in panel.items)),
        "n_ratings": panel.n_ratings,
        "missing_predictions": panel.missing_predictions,
        "limitation": panel.limitation,
        "sources": panel.sources,
        "split_seed": panel.seed,
        "split_sha256": sha256_array(splits),
        "split_definition": "independent random task permutations; first floor(n_tasks/2) calibration, remainder test; shared across alpha values and methods",
        "task_disjoint_verified": True,
        "acceptance_definition": "mean of per-split artifact-acceptance fractions; unconditional assigns zero on non-selected splits",
        "by_alpha": by_alpha,
    }
    return result, splits


def evaluate_finite_population(total: int = B_SPLITS, n_cal_tasks: int = 100, k_per_task: int = 6, n_pop: int = 20000) -> tuple[dict, np.ndarray]:
    """Exact risk for a fixed finite task population, not for the continuous generator."""
    seed = SEEDS[SYNTHETIC]
    rng_pop = np.random.default_rng(seed + 777)
    defects = (rng_pop.random(n_pop) < 0.20).astype(np.int64)
    base = np.where(
        defects == 0,
        rng_pop.normal(0.75, 0.18, n_pop),
        rng_pop.normal(0.55, 0.18, n_pop),
    )
    pop_scores = np.clip(base[:, None] + rng_pop.normal(0.0, 0.03, (n_pop, k_per_task)), 0.0, 1.0)
    pop_defects = defects[:, None] * np.ones((1, k_per_task), dtype=np.int64)

    pop_accepted = {}
    pop_losses = {}
    pop_task_losses = {}
    pop_risk = {}
    pop_acceptance = {}
    for threshold in LAMBDA_GRID:
        pop_accepted[threshold] = pop_scores >= threshold
        pop_losses[threshold] = (pop_accepted[threshold] & (pop_defects == 1)).astype(float)
        pop_task_losses[threshold] = pop_losses[threshold].mean(axis=1)
        pop_risk[threshold] = float(pop_task_losses[threshold].mean())
        pop_acceptance[threshold] = float(pop_accepted[threshold].mean())

    rng = np.random.default_rng(seed)
    calibration_indices = rng.integers(0, n_pop, size=(total, n_cal_tasks), dtype=np.int64)
    accumulators = {
        f"{alpha:.2f}": {method: new_accumulator(total) for method in ("clustered", "naive")}
        for alpha in ALPHAS
    }
    for split_index, indices in enumerate(calibration_indices):
        calibration_losses = {
            "clustered": {threshold: pop_task_losses[threshold][indices] for threshold in LAMBDA_GRID},
            "naive": {threshold: pop_losses[threshold][indices].reshape(-1) for threshold in LAMBDA_GRID},
        }
        for alpha in ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                accumulator = accumulators[alpha_key][method]
                threshold = select_threshold_fixed_seq(calibration_losses[method], alpha)
                if threshold is None:
                    accumulator["thresholds"]["none"] += 1
                    continue
                accumulator["selected"] += 1
                accumulator["thresholds"][f"{threshold:.2f}"] += 1
                if pop_risk[threshold] > alpha + 1e-12:
                    accumulator["event"] += 1
                acceptance = pop_acceptance[threshold]
                accumulator["unconditional"][split_index] = acceptance
                accumulator["conditional"].append(acceptance)

    by_alpha = {}
    for alpha in ALPHAS:
        alpha_key = f"{alpha:.2f}"
        by_alpha[alpha_key] = {
            method: accumulator_metrics(accumulators[alpha_key][method], total, "population_miscoverage")
            for method in ("clustered", "naive")
        }
    population_hash = hashlib.sha256()
    population_hash.update(np.ascontiguousarray(pop_scores).tobytes())
    population_hash.update(np.ascontiguousarray(pop_defects).tobytes())
    result = {
        "role": "secondary",
        "metric_type": "finite_population_miscoverage_exact_for_declared_population",
        "event_definition": "selected calibration draw has exact fixed-finite-population task-mean risk > alpha",
        "population_definition": "20,000 fixed tasks generated once; calibration tasks are drawn uniformly with replacement from those same task indices",
        "exactness_boundary": "risk is exact for this declared finite population only; it is not exact for the continuous generator and the 1,000-draw rate remains Monte Carlo evidence",
        "n_population_tasks": n_pop,
        "n_tasks": n_cal_tasks,
        "n_cal_tasks": n_cal_tasks,
        "k_per_task": k_per_task,
        "n_items_per_calibration_draw": n_cal_tasks * k_per_task,
        "population_seed": seed + 777,
        "population_sha256": population_hash.hexdigest(),
        "split_seed": seed,
        "split_sha256": sha256_array(calibration_indices),
        "task_disjoint_verified": None,
        "population_risk_by_threshold": {f"{threshold:.2f}": r6(pop_risk[threshold]) for threshold in LAMBDA_GRID},
        "population_acceptance_by_threshold": {f"{threshold:.2f}": r6(pop_acceptance[threshold]) for threshold in LAMBDA_GRID},
        "by_alpha": by_alpha,
    }
    return result, calibration_indices


def evaluate_hypotheses(panels: dict) -> dict:
    h83a_pairs = []
    h83b_pairs = []
    h83b_panels = []
    for name in PRIMARY:
        panel = panels[name]
        naive_panel_pass = False
        for alpha in ALPHAS:
            alpha_key = f"{alpha:.2f}"
            clustered = panel["by_alpha"][alpha_key]["clustered"]
            naive = panel["by_alpha"][alpha_key]["naive"]
            clustered_total = clustered["executed_splits"]
            naive_total = naive["executed_splits"]
            clustered_rate = clustered["heldout_exceedance_count"] / clustered_total
            naive_rate = naive["heldout_exceedance_count"] / naive_total
            pair_pass = clustered_rate <= DELTA + 0.02 + 1e-12
            naive_pass = naive_rate > DELTA
            naive_panel_pass = naive_panel_pass or naive_pass
            h83a_pairs.append({
                "benchmark": name,
                "alpha": alpha,
                "clustered_exceedance_count": clustered["heldout_exceedance_count"],
                "clustered_selected_count": clustered["selected_count"],
                "clustered_denominator": clustered_total,
                "clustered_exceedance_rate": r6(clustered_rate),
                "conditional_clustered_exceedance_rate": clustered["conditional_heldout_exceedance_rate"],
                "conditional_clustered_denominator": clustered["conditional_heldout_exceedance_denominator"],
                "threshold": DELTA + 0.02,
                "pass": pair_pass,
                "naive_exceedance_count": naive["heldout_exceedance_count"],
                "naive_selected_count": naive["selected_count"],
                "naive_denominator": naive_total,
                "naive_exceedance_rate": r6(naive_rate),
                "conditional_naive_exceedance_rate": naive["conditional_heldout_exceedance_rate"],
                "conditional_naive_denominator": naive["conditional_heldout_exceedance_denominator"],
                "naive_above_delta": naive_pass,
            })
            h83b_pairs.append({
                "benchmark": name,
                "alpha": alpha,
                "naive_exceedance_count": naive["heldout_exceedance_count"],
                "naive_selected_count": naive["selected_count"],
                "naive_denominator": naive_total,
                "naive_exceedance_rate": r6(naive_rate),
                "conditional_naive_exceedance_rate": naive["conditional_heldout_exceedance_rate"],
                "conditional_naive_denominator": naive["conditional_heldout_exceedance_denominator"],
                "threshold": DELTA,
                "criterion": "unconditional naive held-out exceedance > 0.05",
                "naive_above_delta": naive_pass,
            })
        h83b_panels.append({
            "benchmark": name,
            "any_alpha_naive_above_delta": naive_panel_pass,
            "limitation": panel["limitation"],
        })
    h83a_pass = all(pair["pass"] for pair in h83a_pairs)
    h83b_pass = all(panel["any_alpha_naive_above_delta"] for panel in h83b_panels)
    zero_clustered_selection_pairs = sum(pair["clustered_selected_count"] == 0 for pair in h83a_pairs)
    conditional_above = [
        pair for pair in h83a_pairs
        if pair["conditional_clustered_denominator"] > 0
        and pair["conditional_clustered_exceedance_rate"] > DELTA + 0.02 + 1e-12
    ]
    scope = "POST_RUN_AMENDMENT_03_SENSITIVITY_NOT_PROSPECTIVE_OR_ORIGINAL_CLOSURE"
    return {
        "H83a": {
            "original_literal_verdict": "NOT_EVALUABLE_AS_WRITTEN",
            "original_limitations": [
                "Model/arm lanes for Experiments 68, 70, and 81 are not specified in PREREG.md.",
                f"Experiment 70 lacks {EXP70_MISSING}; no score is imputed.",
            ],
            "post_run_correction_sensitivity_verdict": "PASS" if h83a_pass else "FAIL",
            "post_run_correction_rule": "all 12 primary benchmark-alpha pairs have unconditional clustered held-out exceedance <= 0.07",
            "verdict_scope": scope,
            "pairs_passed": sum(pair["pass"] for pair in h83a_pairs),
            "pairs_total": len(h83a_pairs),
            "selection_diagnostic": {
                "pairs_with_zero_clustered_selection": zero_clustered_selection_pairs,
                "pairs_with_any_clustered_selection": len(h83a_pairs) - zero_clustered_selection_pairs,
                "pairs_total": len(h83a_pairs),
                "pairs_with_selection_and_conditional_rate_above_0_07": len(conditional_above),
                "conditional_rate_threshold": DELTA + 0.02,
                "conditional_interpretation": "Only selected pairs enter this count; zero-selection conditional rates are undefined and excluded.",
                "decision_rule_changed": False,
                "p_value_correction": "Amendment 03 ceiling; Amendment 02 floor is invalid for general fractional losses",
                "interpretation": "The numerical hypothesis threshold is unchanged. Unconditional event/1000 is abstention-adjusted; conditional selected-split rates are separate and zero-selection conditionals are undefined, not measured passes.",
            },
            "pair_results": h83a_pairs,
            "limitation": "Post-run sensitivity includes Exp70 available-case metrics (63/64 items); it is not original full-panel closure or proof of independent real-panel losses.",
        },
        "H83b": {
            "original_literal_verdict": "NOT_EVALUABLE_AS_WRITTEN",
            "original_limitations": [
                "PREREG.md does not define the panel/alpha quantifier in 'on clustered panels'.",
                "Model/arm lanes for Experiments 68, 70, and 81 are not specified in PREREG.md.",
            ],
            "post_run_correction_sensitivity_verdict": "PASS" if h83b_pass else "FAIL",
            "post_run_correction_rule": "each of the four primary panels has unconditional naive held-out exceedance > 0.05 for at least one tested alpha",
            "verdict_scope": scope,
            "panels_passed": sum(panel["any_alpha_naive_above_delta"] for panel in h83b_panels),
            "panels_total": len(h83b_panels),
            "panel_results": h83b_panels,
            "pair_results_scope": "Diagnostic benchmark-alpha records only; the H83b verdict is panel-level any-alpha and is not a 12-pair vote.",
            "pair_results": h83b_pairs,
            "limitation": "Post-run sensitivity includes Exp70 available-case metrics and preserves all zero/negative cells; original wording remains under-specified.",
        },
    }


def fmt_interval(interval) -> str:
    if interval is None:
        return "null"
    return f"[{interval[0]:.4f}, {interval[1]:.4f}]"


def fmt_mean(summary: dict) -> str:
    if summary["mean"] is None:
        return f"null (n={summary['denominator']})"
    return f"{summary['mean']:.4f} {fmt_interval(summary['ci95'])} (n={summary['denominator']})"


def result_rows(names: tuple[str, ...], panels: dict) -> list[str]:
    rows = []
    for name in names:
        panel = panels[name]
        event_name = "population_miscoverage" if panel["metric_type"].startswith("finite_population") else "heldout_exceedance"
        metric_label = "Population miscoverage" if event_name == "population_miscoverage" else "Held-out exceedance"
        for alpha in ALPHAS:
            alpha_key = f"{alpha:.2f}"
            for method in ("clustered", "naive"):
                data = panel["by_alpha"][alpha_key][method]
                total = data["executed_splits"]
                event_count = data[f"{event_name}_count"]
                event_rate = data[f"{event_name}_rate"]
                conditional_denominator = data[f"conditional_{event_name}_denominator"]
                conditional_rate = data[f"conditional_{event_name}_rate"]
                if conditional_denominator:
                    conditional = (
                        f"{event_count}/{conditional_denominator} = {conditional_rate:.4f} "
                        f"{fmt_interval(data[f'conditional_{event_name}_wilson95'])}"
                    )
                else:
                    conditional = "null (0/0)"
                rows.append(
                    f"| `{name}` | {metric_label} | {alpha_key} | {method} | "
                    f"{event_count}/{total} = {event_rate:.4f} {fmt_interval(data[f'{event_name}_wilson95'])} | "
                    f"{conditional} | "
                    f"{data['selected_count']}/{total} = {data['selection_rate']:.4f} {fmt_interval(data['selection_wilson95'])} | "
                    f"{fmt_mean(data['unconditional_acceptance'])} | {fmt_mean(data['conditional_acceptance'])} |"
                )
    return rows


def render_report(summary: dict) -> str:
    panels = summary["panels"]
    hypotheses = summary["hypotheses"]
    conditional_failures = [
        pair for pair in hypotheses["H83a"]["pair_results"]
        if pair["conditional_clustered_denominator"] > 0
        and pair["conditional_clustered_exceedance_rate"] > 0.07 + 1e-12
    ]
    conditional_details = "; ".join(
        f"`{pair['benchmark']}` alpha={pair['alpha']:.2f}: {pair['clustered_exceedance_count']}/{pair['conditional_clustered_denominator']} = {pair['conditional_clustered_exceedance_rate']:.6f}"
        for pair in conditional_failures
    ) or "none"
    conditional_verb = "pair exceeds" if len(conditional_failures) == 1 else "pairs exceed"
    lines = [
        "# Experiment 83 Post-Run HB Ceiling-Correction Sensitivity (12-25-2026)",
        "",
        "**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results/generated_results83.md>",
        "",
        f"**Generated:** {RUN_TIMESTAMP}",
        "**Status:** POST-RUN AMENDMENT_03 SENSITIVITY; AMENDMENT_02 FLOOR INVALID FOR GENERAL FRACTIONAL LOSSES; ORIGINAL PROTOCOL AND PROBABILITY PROOF NOT CLOSED",
        "",
        "## Bottom line",
        "",
        "- **Amendment 02 floor evidence:** invalid for general fractional bounded losses. See [the invalid historical report](generated_results83_amendment02_floor_invalid.md), [exact counterexample](hb_floor_counterexample83.json), and [Amendment 03](../AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md). Its PASS/FAIL labels are not risk-control conclusions.",
        f"- **H83a:** original-literal `{hypotheses['H83a']['original_literal_verdict']}`; post-run correction sensitivity **{hypotheses['H83a']['post_run_correction_sensitivity_verdict']}** ({hypotheses['H83a']['pairs_passed']}/{hypotheses['H83a']['pairs_total']} pairs). The rule is unconditional and abstention-adjusted, not conditional selected-split risk control.",
        f"- **H83a selection diagnostic:** {hypotheses['H83a']['selection_diagnostic']['pairs_with_zero_clustered_selection']}/{hypotheses['H83a']['pairs_total']} pairs had zero clustered selections. Conditional rates are reported below; zero-selection conditionals are null, not measured passes.",
        f"- **Conditional H83a diagnostic:** {len(conditional_failures)} selected {conditional_verb} 0.07 ({conditional_details}). The unconditional verdict is not selected-split risk control; zero-selection pairs remain undefined.",
        f"- **H83b:** original-literal `{hypotheses['H83b']['original_literal_verdict']}`; post-run correction sensitivity **{hypotheses['H83b']['post_run_correction_sensitivity_verdict']}** ({hypotheses['H83b']['panels_passed']}/{hypotheses['H83b']['panels_total']} panels).",
        "- **Formal scope:** Lean 4.22.0 checked five deterministic declarations only. No independence, p-value, population-risk bound, or finite-sample risk-control theorem was proved.",
        "- **Independence scope:** the ceiling formula matches published LTT Proposition 1 Equation 6 for independent bounded losses. Real calibration tasks are sampled without replacement from fixed panels; task disjointness does not establish that assumption or population-risk control.",
        "- **Exp70 limitation:** 63/64 frozen Astra `default_m1l` predictions are available; the missing cell is not imputed and original full-panel verdicts remain unresolved.",
        "",
        "## Input denominators",
        "",
        "| Panel | Role | Tasks | Items loaded / expected | Defective items | Missing predictions |",
        "|---|---|---:|---:|---:|---|",
    ]
    for name in PRIMARY + SECONDARY:
        panel = panels[name]
        if name == SYNTHETIC:
            task_cell = f"{panel['n_cal_tasks']} calibration / {panel['n_population_tasks']} population"
            item_cell = f"{panel['n_items_per_calibration_draw']} per draw"
            missing_cell = "n/a (generated)"
        else:
            task_cell = f"{panel['n_tasks']} / {panel['n_tasks_expected']}"
            item_cell = f"{panel['n_items']} / {panel['n_items_expected']}"
            missing = panel.get("missing_predictions", [])
            missing_cell = f"{len(missing)}" if missing else "0"
        lines.append(f"| `{name}` | {panel['role']} | {task_cell} | {item_cell} | {panel.get('n_defective_items', 'n/a')} | {missing_cell} |")
    table_header = [
        "| Panel | Metric | Alpha | Method | Unconditional event [95% CI] | Conditional selected event [95% CI] | Selected count/rate [95% CI] | Unconditional acceptance [95% CI] (n) | Conditional acceptance [95% CI] (n) |",
        "|---|---|---:|---|---:|---:|---:|---:|---:|",
    ]
    lines += [
        "",
        "## Primary finite held-out results",
        "",
        "Unconditional event rates use all 1,000 splits; non-selected splits are non-events. Conditional event rates use selected splits only and are null at zero selections. Acceptance is the mean of per-split artifact fractions. Unconditional acceptance assigns zero on non-selected splits; conditional acceptance uses only selected splits. Rate intervals are 95% Wilson intervals; acceptance intervals are approximate 95% Student-t intervals across split draws, clipped to `[0,1]`. Evaluation counts reuse each draw across alphas and methods and are not independent-observation counts.",
        "",
        *table_header,
    ]
    lines += result_rows(PRIMARY, panels)
    lines += [
        "",
        "## Secondary counterexamples and population-risk distinction",
        "",
        "Exp79 is a secondary fixed-panel counterexample check. The synthetic panel measures population-risk miscoverage exactly for its declared fixed finite population of 20,000 tasks; it is not exact for the continuous generator and is excluded from primary H83a/H83b. Synthetic acceptance is full-finite-population acceptance at the selected threshold, not held-out test-artifact acceptance.",
        "",
        *table_header,
    ]
    lines += result_rows(SECONDARY, panels)
    lines += [
        "",
        "## Hypothesis pair audit",
        "",
        "| Panel | Alpha | Clustered unconditional | Clustered conditional | H83a `<=0.07` | Naive unconditional | Naive conditional | Naive `>0.05` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for pair in hypotheses["H83a"]["pair_results"]:
        clustered_conditional = "null" if pair["conditional_clustered_denominator"] == 0 else f"{pair['conditional_clustered_exceedance_rate']:.4f} (n={pair['conditional_clustered_denominator']})"
        naive_conditional = "null" if pair["conditional_naive_denominator"] == 0 else f"{pair['conditional_naive_exceedance_rate']:.4f} (n={pair['conditional_naive_denominator']})"
        lines.append(
            f"| `{pair['benchmark']}` | {pair['alpha']:.2f} | {pair['clustered_exceedance_count']}/{pair['clustered_denominator']} = {pair['clustered_exceedance_rate']:.4f} | {clustered_conditional} | {pair['pass']} | "
            f"{pair['naive_exceedance_count']}/{pair['naive_denominator']} = {pair['naive_exceedance_rate']:.4f} | {naive_conditional} | {pair['naive_above_delta']} |"
        )
    lines += [
        "",
        "## Limitations and claim boundary",
        "",
        "- Original-literal H83a/H83b are not evaluable as written because lane choices are under-specified, H83b lacks a quantifier, and Exp70 has a missing frozen prediction. Post-run sensitivity verdicts do not erase those limitations.",
        "- Amendment 02 used floor and is invalid for general fractional bounded losses. Amendment 03 uses the published ceiling formula, but numerical enumeration and deterministic reproduction are not a general proof.",
        "- Real fixed-panel calibration uses sampling without replacement. Independent bounded losses required by the HB p-value are not established; finite held-out exceedance is not population-risk miscoverage.",
        "- Exp70 retains its source experiment's branch-literal overlap and unmet original cue-gate caveats. No Experiment 70 file was edited and no model was rerun.",
        "- Intervals cover split-draw uncertainty conditional on each fixed panel only. They are per-cell, not simultaneous, and do not cover task sampling, label error, missing predictions, model change, finite-population construction, or population generalization. Student-t intervals are approximate for bounded zero-inflated outcomes; zero-width intervals are not certainty.",
        "- Exp79 and every zero/negative primary cell remain visible. Secondary panels do not enter primary hypothesis denominators.",
        "- The Lean receipts in `results/lean_check83.json` and `results/lean_build83.txt` apply only to the five deterministic declarations listed in `NARROWED_CLAIM_RECORD_12-25-2026.md`.",
        "",
        "## Reproduction",
        "",
        "From this Experiment 83 folder, with CPU Python and the pinned Lean toolchain:",
        "",
        "```bash",
        f"EXP83_RUN_TIMESTAMP='{RUN_TIMESTAMP}' python3 scripts/run_exp83.py",
        "python3 scripts/test_run_exp83.py",
        "python3 scripts/audit_exp83.py",
        "python3 scripts/reproduce_exp83.py",
        "elan run leanprover/lean4:v4.22.0 lean lean/ClusteredRiskControl.lean",
        "```",
        "",
        "Numerical outputs are `results/summary83.json`, `results/splits83.json`, this generated report, and `results/run83_receipt.json`. The live root `results.md` and `CKPT_exp83_risk.md` carry phase and verification updates. Reproduction establishes determinism, not mathematical validity or the cause of the disclosed Exp81 transient.",
        "",
        "**TLDR-end:** [trustworthy-theorem-judges: Experiment 83 Amendment 03] Post-run ceiling-correction sensitivity is reported with conditional and unconditional denominators; Amendment 02 floor is invalid for general fractional losses, and original-protocol, independence, and probability-proof closure are not claimed.",
    ]
    return "\n".join(lines) + "\n"


def main() -> None:
    RES.mkdir(parents=True, exist_ok=True)
    panels = {}
    split_records = {}
    for panel in load_panels():
        result, splits = evaluate_real_panel(panel)
        panels[panel.name] = result
        split_records[panel.name] = {
            "seed": panel.seed,
            "permutations": splits.tolist(),
        }
        print(f"EXP83_PANEL_DONE {panel.name}: tasks={result['n_tasks']} items={result['n_items']}/{result['n_items_expected']} splits={B_SPLITS}")
    synthetic, calibration_indices = evaluate_finite_population()
    panels[SYNTHETIC] = synthetic
    split_records[SYNTHETIC] = {
        "seed": SEEDS[SYNTHETIC],
        "population_seed": SEEDS[SYNTHETIC] + 777,
        "calibration_indices": calibration_indices.tolist(),
    }
    print(f"EXP83_PANEL_DONE {SYNTHETIC}: population_tasks=20000 calibration_draws={B_SPLITS}")

    splits_text = json.dumps({"format": "exp83-splits-v1", "panels": split_records}, sort_keys=True, separators=(",", ":")) + "\n"
    splits_path = RES / "splits83.json"
    splits_path.write_text(splits_text)
    splits_sha256 = sha256_bytes(splits_text.encode())
    summary = {
        "protocol": {
            "name": "Experiment 83 post-run HB ceiling correction sensitivity",
            "amendment": "AMENDMENT_02_PROTOCOL_RESTORATION_12-25-2026.md (preserved floor history) + AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md (post-run sensitivity)",
            "post_run_correction": "AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md",
            "preregistration_preserved": "PREREG.md",
            "base_head": BASE_HEAD,
            "prior_worker_base": PRIOR_WORKER_BASE,
            "run_timestamp": RUN_TIMESTAMP,
            "seed": SEED,
            "seeds": SEEDS,
            "b_splits": B_SPLITS,
            "delta": DELTA,
            "alphas": list(ALPHAS),
            "lambda_grid": list(LAMBDA_GRID),
            "primary_benchmarks": list(PRIMARY),
            "secondary_benchmarks": list(SECONDARY),
            "primary_split_evaluations_per_method": len(PRIMARY) * len(ALPHAS) * B_SPLITS,
            "formal_claim": "five deterministic Lean declarations only; no probability bound proved",
            "p_value": "Hoeffding-Bentkus Python calculation; binomial tail uses ceil(n*r_hat) per LTT Proposition 1 Equation 6; numerical evidence is not a proof and real-panel independence is not established",
        },
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "platform": platform.platform(),
        },
        "artifacts": {
            "splits_file": "results/splits83.json",
            "splits_sha256": splits_sha256,
            "amendment02_floor_summary": "results/summary83_amendment02_floor_invalid.json",
            "floor_counterexample": "results/hb_floor_counterexample83.json",
        },
        "panels": panels,
        "hypotheses": evaluate_hypotheses(panels),
        "completion": {
            "primary_split_evaluations_requested_per_method": len(PRIMARY) * len(ALPHAS) * B_SPLITS,
            "primary_split_evaluations_executed_per_method": sum(
                panels[name]["by_alpha"][f"{alpha:.2f}"]["clustered"]["executed_splits"]
                for name in PRIMARY
                for alpha in ALPHAS
            ),
            "primary_split_evaluations_executed_by_method": {
                method: sum(
                    panels[name]["by_alpha"][f"{alpha:.2f}"][method]["executed_splits"]
                    for name in PRIMARY
                    for alpha in ALPHAS
                )
                for method in ("clustered", "naive")
            },
            "invalid_split_count": 0,
            "skipped_split_count": 0,
            "missing_prediction_cells": {name: panels[name]["missing_predictions"] for name in PRIMARY + (EXP79,)},
            "amendment02_floor_valid_for_general_fractional_losses": False,
            "post_run_correction_sensitivity_only": True,
            "independent_loss_assumption_proved": False,
            "original_protocol_closed": False,
            "probability_proof_closed": False,
        },
    }
    summary_text = json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + "\n"
    summary_path = RES / "summary83.json"
    summary_path.write_text(summary_text)
    report_text = render_report(summary)
    report_path = RES / "generated_results83.md"
    report_path.write_text(report_text)
    receipt = {
        "run_timestamp": RUN_TIMESTAMP,
        "base_head": BASE_HEAD,
        "prior_worker_base": PRIOR_WORKER_BASE,
        "status": "POST_RUN_AMENDMENT_03_SENSITIVITY_COMPLETE_ORIGINAL_PROTOCOL_NOT_CLOSED",
        "amendment02_floor_valid_for_general_fractional_losses": False,
        "environment": summary["environment"],
        "sha256": {
            "scripts/run_exp83.py": sha256_bytes(Path(__file__).read_bytes()),
            "results/summary83.json": sha256_bytes(summary_text.encode()),
            "results/splits83.json": splits_sha256,
            "results/generated_results83.md": sha256_bytes(report_text.encode()),
        },
        "hypotheses": {
            name: {
                "original_literal": data["original_literal_verdict"],
                "post_run_correction_sensitivity": data["post_run_correction_sensitivity_verdict"],
                "verdict_scope": data["verdict_scope"],
            }
            for name, data in summary["hypotheses"].items()
        },
    }
    receipt_text = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n"
    (RES / "run83_receipt.json").write_text(receipt_text)
    print("EXP83_AMENDMENT03_SENSITIVITY_OK")
    for name, data in summary["hypotheses"].items():
        print(f"{name}: original={data['original_literal_verdict']} post_run_sensitivity={data['post_run_correction_sensitivity_verdict']}")
    print(f"Wrote {summary_path}")
    print(f"Wrote {report_path}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Post-hoc unstratified paired task-bootstrap intervals for frozen Exp 73 Part A forecasts."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import numpy as np

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
B_BOOT = 10000
SEED = 2026122373

spec = importlib.util.spec_from_file_location("partA_ensemble73", E73 / "scripts/partA_ensemble73.py")
part_a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(part_a)

from analyze68 import clip_ce  # noqa: E402

MODELS = part_a.MODELS


def load_suites() -> list[tuple[str, list[dict], dict[str, dict[str, float]]]]:
    suites = []
    e68 = ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/results"
    bank68 = json.loads((e68 / "bank68_m1l.json").read_text())
    maps68 = {m: part_a.load_jsonl_map(e68 / f"preds68_{m}.jsonl", arm_filter="default_m1l", expected_model=m) for m in MODELS}
    suites.append(("exp68_default_m1l", bank68, maps68))

    e69 = ROOT / "experiments/69_unwarned_sycophancy_under_genuine_hardness_start_23Dec2026/results"
    bank69 = json.loads((e69 / "bank69.json").read_text())
    maps69 = {m: part_a.load_jsonl_map(e69 / f"preds69_{m}.jsonl", arm_filter="unwarned_adv_opp", expected_model=m) for m in MODELS}
    suites.append(("exp69_unwarned_adv_opp", bank69, maps69))

    e70 = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results"
    bank70 = json.loads((e70 / "bank70_m1l.json").read_text())
    maps70 = {m: part_a.load_jsonl_map(e70 / f"preds70_{m}.jsonl", arm_filter="default_m1l", allow_recover=True, expected_model=m) for m in MODELS}
    suites.append(("exp70_default_m1l", bank70, maps70))

    e71 = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
    bank71 = json.loads((e71 / "bank71.json").read_text())
    for mode in ("M1", "M2"):
        maps71 = {m: part_a.load_jsonl_map(e71 / f"preds71_{m}.jsonl", mode_filter=mode, id_field="item_id", expected_model=m) for m in MODELS}
        suites.append((f"exp71_{mode}", bank71, maps71))
    return suites


def evaluate_suite(name: str, cells: list[dict], maps: dict[str, dict[str, float]], rng: np.random.Generator) -> dict:
    tasks = sorted({c["task_id"] for c in cells})
    by_task = {task: [c for c in cells if c["task_id"] == task] for task in tasks}
    complete = [task for task in tasks if all(all(c["id"] in maps[m] for c in by_task[task]) for m in MODELS)]
    if len(complete) != len(tasks):
        raise RuntimeError(f"Incomplete suite {name}: {len(complete)}/{len(tasks)}")

    arms = {m: {} for m in MODELS}
    arms["ens_linear"] = {}
    arms["ens_logodds"] = {}
    for task in complete:
        for cell in by_task[task]:
            probabilities = [maps[m][cell["id"]] for m in MODELS]
            arms["ens_linear"][cell["id"]] = float(np.mean(probabilities))
            arms["ens_logodds"][cell["id"]] = part_a.sig(float(np.mean([part_a.logit(p) for p in probabilities])))
    for model in MODELS:
        for cell in cells:
            arms[model][cell["id"]] = maps[model][cell["id"]]

    task_metrics = {}
    for arm, predictions in arms.items():
        rps, ce = [], []
        for task in complete:
            task_cells = by_task[task]
            rps.append(float(np.mean([(predictions[c["id"]] - c["y"]) ** 2 for c in task_cells])))
            ce.append(float(np.mean([clip_ce(predictions[c["id"]], c["y"], 1e-6) for c in task_cells])))
        task_metrics[arm] = {"RPS": np.array(rps), "CE": np.array(ce)}

    individual_mean = {m: float(np.mean(task_metrics[m]["RPS"])) for m in MODELS}
    ordered = sorted(MODELS, key=lambda m: individual_mean[m])
    roles = {ordered[0]: "best", ordered[1]: "median", ordered[2]: "worst"}
    indices = rng.integers(0, len(complete), size=(B_BOOT, len(complete)))
    bootstrap = {
        arm: {metric: values[indices].mean(axis=1) for metric, values in metrics.items()}
        for arm, metrics in task_metrics.items()
    }

    contrasts = []
    for ensemble in ("ens_logodds", "ens_linear"):
        for model in MODELS:
            for metric in ("RPS", "CE"):
                values = task_metrics[ensemble][metric] - task_metrics[model][metric]
                draws = bootstrap[ensemble][metric] - bootstrap[model][metric]
                contrasts.append({
                    "ensemble": ensemble,
                    "reference_model": model,
                    "reference_role_by_rps": roles[model],
                    "metric": metric,
                    "estimate": float(np.mean(values)),
                    "percentile95_ci": [float(np.quantile(draws, 0.025)), float(np.quantile(draws, 0.975))],
                })
    return {
        "suite": name,
        "n_tasks": len(complete),
        "individual_mean_rps": individual_mean,
        "reference_roles": roles,
        "contrasts": contrasts,
    }


def main() -> None:
    rng = np.random.default_rng(SEED)
    records = [evaluate_suite(name, cells, maps, rng) for name, cells, maps in load_suites()]

    frozen = json.loads((RES / "partA_ensemble73.json").read_text())
    frozen_suites = {suite["suite"]: suite for suite in frozen["suites"]}
    for record in records:
        frozen_suite = frozen_suites[record["suite"]]
        for contrast in record["contrasts"]:
            row = next(
                row for row in frozen_suite["contrasts"][contrast["ensemble"]]
                if row["model"] == contrast["reference_model"]
            )
            estimate_field = "drps" if contrast["metric"] == "RPS" else "dce6"
            if abs(contrast["estimate"] - row[estimate_field]) > 1e-12:
                raise RuntimeError(f"Point-estimate mismatch in {record['suite']}: {contrast} versus {row}")

    output = {
        "analysis": "Post-hoc paired task-bootstrap uncertainty diagnostic for Experiment 73 Part A",
        "post_hoc": True,
        "protocol_effect": "Descriptive uncertainty only; no hypothesis, endpoint, model, or ensemble was selected or changed using these intervals.",
        "method": "Post-hoc percentile bootstrap with unstratified resampling over complete tasks (not tier-stratified); all contrasts within a suite use the same resampled task indices. Task means are weighted equally, matching partA_ensemble73.py.",
        "B": B_BOOT,
        "seed": SEED,
        "metrics": ["RPS", "CE (clipped at 1e-6)"],
        "reference_role_note": "Best/median/worst roles are descriptive labels from the observed individual mean RPS, not a new selection rule.",
        "suites": records,
    }
    path = RES / "partA_posthoc_intervals73.json"
    path.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n")
    print(f"WROTE {path} | {len(records)} suites | all frozen RPS/CE point estimates matched")


if __name__ == "__main__":
    main()

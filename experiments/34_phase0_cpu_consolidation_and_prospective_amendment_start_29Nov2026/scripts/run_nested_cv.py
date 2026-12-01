#!/usr/bin/env python3
"""Capped H3-free 5-fold nested-CV check on the frozen 445-rating snapshot.

Phase 0, CPU only. No model, API, or prover calls. No tuning to Experiment 32
residuals. Outer fold ids are the Experiment 28/29 cv5_fold draw.

Architectures tested (the only two new candidates):
  1. h4_struct — cumulative logit on the 3 H4 expected scores plus the four
     structural counts used by candidate-fsc-v1, dropping all 6 legacy H2 calls
     (3 repeats of H2 Astra and 3 of H2 Opus). Inner-fold hyperparameter
     search matches Experiment 29's nested menu (alpha in {0,1}, mix in
     {0,0.25}, temperature in {1,1.5}, objective in {ce,rps}).
  2. FG8_3fam_struct + thm_ratio — Experiment 28 MK calibrator with the FG8
     distribution/feature set plus thm_ratio. Inner-fold search matches
     Experiment 28's HP grid.

Comparators, also scored on the same folds:
  - fold-wise set-aware constant (train marginal of each cohort inside each fold)
  - candidate-fsc-v1 (Experiment 29 published out-of-fold forecasts)
  - FG8_3fam_struct (re-fit on these folds with the Experiment 28 protocol;
    should recover the published nested_frontier_global numbers)

Primary metrics: RPS, CE, TVD with 10,000-draw paired task-cluster bootstrap
95% CIs (seed 20261127). Old/new cohort breakdown and signed bias are
reported. Spearman and Pearson are secondary.

    python3 run_nested_cv.py
    python3 run_nested_cv.py --output-dir /path/to/results
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parents[1]
EXP28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29 = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP29_SCRIPTS = EXP29 / "scripts"
EXP28_SCRIPTS = EXP28 / "scripts"

sys.path.insert(0, str(EXP29_SCRIPTS))
sys.path.insert(0, str(EXP28_SCRIPTS))

from lib29 import (  # noqa: E402
    Ordinal,
    ce,
    corr_means,
    level_stats,
    marginal,
    rps,
    score_rows,
    smooth,
    task_bootstrap,
    tvd,
)

import data_exp28 as de  # noqa: E402
import distlib as dl  # noqa: E402
from search_inner_cv import build_lp_and_x, make_4fold_inner_tasks  # noqa: E402

DRAWS = 10000
SEED = 20261127
H4_STRUCT_FEATURES = [
    "h4_astra", "h4_argon", "h4_opus",
    "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
]
# Six legacy H2 calls: H2_astra x 3 repeats + H2_opus x 3 repeats. Also drop H3.
FORBIDDEN_FEATURES = (
    "astra", "opus", "h2_astra", "h2_opus", "h3_score", "h3_expected",
    "h3_e", "h3_s", "h3_astra", "is_new", "isnew",
)
FG8_DKEYS = ["h4_astra", "h4_argon", "h4_opus"]
FG8_FKEYS = [
    "e_astra", "e_argon", "e_opus", "judge_std3",
    "excess_thm_log", "cand_sorry_count", "ident_jaccard", "edit",
]
FG8_THM_FKEYS = FG8_FKEYS + ["thm_ratio"]
FG8_HP_GRID = {
    "objective": ("ce", "rps"),
    "alpha": (0.3, 1.0, 3.0, 10.0),
    "dirichlet_eta": (0.0, 0.05, 0.12),
    "use_quad": (True, False),
}
ORDINAL_HP = {
    "objective": ("ce", "rps"),
    "alpha": (0.0, 1.0),
    "mix": (0.0, 0.25),
    "temperature": (1.0, 1.5),
}
CANDIDATE_RPS_PUBLISHED = 0.0684
CONSTANT_RPS_PUBLISHED = 0.1186
FG8_RPS_PUBLISHED = 0.0685


def load_exp29():
    with (EXP29 / "data_11-27-2026/artifacts_11-27-2026.csv").open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    if len(rows) != 175:
        raise RuntimeError(f"expected 175 artifacts, got {len(rows)}")
    n = len(rows)
    D = {
        "item": np.array([r["item"] for r in rows]),
        "task": np.array([r["task"] for r in rows]),
        "set": np.array([r["set"] for r in rows]),
        "split": np.array([r["split"] for r in rows]),
        "cv5_fold": np.array([int(r["cv5_fold"]) for r in rows]),
        "P": np.zeros((n, 6)),
        "C": np.zeros((n, 6)),
        "n": n,
    }
    n_ratings = 0
    for i, row in enumerate(rows):
        ratings = [int(x) for x in row["ratings_all"].split()]
        D["C"][i] = np.bincount(ratings, minlength=6)
        D["P"][i] = D["C"][i] / D["C"][i].sum()
        n_ratings += len(ratings)
    if n_ratings != 445:
        raise RuntimeError(f"expected 445 ratings, got {n_ratings}")
    for col in (
        "astra", "opus", "h3_score", "h3_expected", "h4_astra", "h4_argon", "h4_opus",
        "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
    ):
        D[col] = np.array([float(r[col]) for r in rows])
    D["isnew"] = (D["set"] == "new").astype(float)
    return D


def load_candidate_q(items: np.ndarray) -> np.ndarray:
    path = EXP29 / "candidate_judge_v1/per_artifact_predictions.csv"
    by_item = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle):
            by_item[row["item"]] = np.array([float(row[f"judge_p{k}"]) for k in range(6)])
    if set(items) != set(by_item):
        raise RuntimeError("candidate-fsc-v1 item set does not match the 175-artifact snapshot")
    Q = np.stack([by_item[it] for it in items])
    if np.any(Q < 0) or np.any(np.abs(Q.sum(axis=1) - 1.0) > 1e-8):
        raise RuntimeError("candidate-fsc-v1 rows are not valid probabilities")
    return Q


def foldwise_set_aware_constant(D: dict) -> np.ndarray:
    Q = np.zeros((D["n"], 6))
    for fold in range(5):
        te = np.where(D["cv5_fold"] == fold)[0]
        fit = np.where(D["cv5_fold"] != fold)[0]
        if set(D["task"][te]).intersection(D["task"][fit]):
            raise RuntimeError(f"task leakage in fold {fold}")
        per = {s: marginal(D["C"][fit][D["set"][fit] == s]) for s in ("old", "new")}
        Q[te] = np.stack([per[s] for s in D["set"][te]])
    return Q


def better_val(a: dict, b: dict | None) -> bool:
    if b is None:
        return True
    ka = (a["val_rps"], a["val_ce"], a["alpha"], abs(np.log(a["temperature"])), a["mix"])
    kb = (b["val_rps"], b["val_ce"], b["alpha"], abs(np.log(b["temperature"])), b["mix"])
    return ka < kb


def assert_h2_free(cols: list[str]) -> None:
    banned = [c for c in cols if c in FORBIDDEN_FEATURES or c.startswith("h2") or c.startswith("h3")]
    if banned:
        raise RuntimeError(f"H2/H3 or cohort feature leaked into a capped model: {banned}")


def fit_h4_struct(D: dict) -> tuple[np.ndarray, list[dict]]:
    assert_h2_free(H4_STRUCT_FEATURES)
    Q = np.zeros((D["n"], 6))
    chosen = []
    for fold in range(5):
        te = np.where(D["cv5_fold"] == fold)[0]
        train_mask = D["cv5_fold"] != fold
        train_tasks = sorted(set(D["task"][train_mask].tolist()))
        rng = np.random.default_rng(SEED + fold)
        old_tasks = [t for t in train_tasks if np.any((D["task"] == t) & (D["set"] == "old"))]
        new_tasks = [t for t in train_tasks if np.any((D["task"] == t) & (D["set"] == "new"))]
        rng.shuffle(old_tasks)
        rng.shuffle(new_tasks)
        inner = {task: i % 4 for i, task in enumerate(old_tasks)}
        inner.update({task: i % 4 for i, task in enumerate(new_tasks)})
        task_inner = np.array([inner.get(t, -1) for t in D["task"]])
        best = None
        best_hp = None
        for objective in ORDINAL_HP["objective"]:
            for alpha in ORDINAL_HP["alpha"]:
                for mix in ORDINAL_HP["mix"]:
                    fitted = []
                    for inner_fold in range(4):
                        fit_idx = np.where(train_mask & (task_inner != inner_fold) & (task_inner >= 0))[0]
                        score_idx = np.where(task_inner == inner_fold)[0]
                        model = Ordinal(H4_STRUCT_FEATURES, alpha=alpha, m=mix, objective=objective, const_mode="pooled")
                        model.fit(D, fit_idx)
                        fitted.append((model, score_idx))
                    for temperature in ORDINAL_HP["temperature"]:
                        scores = [
                            score_rows(D["P"][idx], model.predict(D, idx, temperature))
                            for model, idx in fitted
                        ]
                        rec = {
                            "val_rps": float(np.mean([s["RPS"] for s in scores])),
                            "val_ce": float(np.mean([s["CE"] for s in scores])),
                            "temperature": temperature,
                            "alpha": alpha,
                            "mix": mix,
                            "objective": objective,
                        }
                        if better_val(rec, best):
                            best = rec
                            best_hp = rec
        fit_idx = np.where(train_mask)[0]
        model = Ordinal(
            H4_STRUCT_FEATURES, alpha=best_hp["alpha"], m=best_hp["mix"],
            objective=best_hp["objective"], const_mode="pooled",
        ).fit(D, fit_idx)
        Q[te] = model.predict(D, te, best_hp["temperature"])
        chosen.append({"fold": fold, "n_test": int(len(te)), **best_hp, "optimizer_success": bool(model.optimizer_success)})
        print(
            f"h4_struct fold {fold} {best_hp['objective']} a={best_hp['alpha']} m={best_hp['mix']} "
            f"T={best_hp['temperature']} inner RPS {best_hp['val_rps']:.4f} conv={model.optimizer_success}",
            flush=True,
        )
    return Q, chosen


def slice_bundle(D: dict, mask: np.ndarray) -> dict:
    idx = np.where(mask)[0]
    return {
        "rows": [D["rows"][i] for i in idx],
        "n": int(len(idx)),
        "item": D["item"][idx],
        "task": D["task"][idx],
        "set": D["set"][idx],
        "exp27_split": D["exp27_split"][idx],
        "cv5_fold": D["cv5_fold"][idx],
        "is_new": D["is_new"][idx],
        "P": D["P"][idx],
        "C": D["C"][idx],
        "feats": {k: v[idx] for k, v in D["feats"].items()},
        "dists": {k: v[idx] for k, v in D["dists"].items()},
    }


def add_thm_ratio(D28: dict) -> None:
    path = EXP28 / "data_11-26-2026/structural_features_11-26-2026.csv"
    with path.open(newline="") as handle:
        by_item = {r["item"]: float(r["thm_ratio"]) for r in csv.DictReader(handle)}
    D28["feats"]["thm_ratio"] = np.array([by_item[it] for it in D28["item"]], dtype=np.float64)
    if D28["feats"]["thm_ratio"].shape[0] != D28["n"]:
        raise RuntimeError("thm_ratio failed to join")


def fit_fg8_family(D28: dict, feat_keys: list[str], label: str) -> tuple[dict[str, np.ndarray], list[dict]]:
    assert_h2_free(FG8_DKEYS + feat_keys)
    item_to_q = {}
    chosen = []
    for fold in range(5):
        train_mask = D28["cv5_fold"] != fold
        test_mask = D28["cv5_fold"] == fold
        D_sub = slice_bundle(D28, train_mask)
        inner_f = make_4fold_inner_tasks(D_sub)
        lp, x = build_lp_and_x(D_sub, FG8_DKEYS, feat_keys)
        best = None
        for objective in FG8_HP_GRID["objective"]:
            for alpha in FG8_HP_GRID["alpha"]:
                for eta in FG8_HP_GRID["dirichlet_eta"]:
                    for uq in FG8_HP_GRID["use_quad"]:
                        q_oof = np.zeros((D_sub["n"], 6), dtype=np.float64)
                        for f in range(4):
                            itr = inner_f != f
                            iva = inner_f == f
                            cal = dl.MKCalibrator(
                                objective=objective, alpha=alpha, alpha_a=0.05,
                                dirichlet_eta=eta, use_quad=uq, set_aware_prior=False,
                            ).fit(lp[itr], x[itr], D_sub["is_new"][itr], D_sub["P"][itr])
                            q_oof[iva] = cal.predict(lp[iva], x[iva], D_sub["is_new"][iva])
                        sc = float(dl.rps_items(D_sub["P"], q_oof).mean())
                        rec = {
                            "inner_rps": sc, "objective": objective, "alpha": alpha,
                            "dirichlet_eta": eta, "use_quad": uq,
                        }
                        if best is None or sc < best["inner_rps"]:
                            best = rec
        lp_all, x_all = build_lp_and_x(D28, FG8_DKEYS, feat_keys)
        tr = np.where(train_mask)[0]
        te = np.where(test_mask)[0]
        cal = dl.MKCalibrator(
            objective=best["objective"], alpha=best["alpha"], alpha_a=0.05,
            dirichlet_eta=best["dirichlet_eta"], use_quad=best["use_quad"], set_aware_prior=False,
        ).fit(lp_all[tr], x_all[tr], D28["is_new"][tr], D28["P"][tr])
        Qte = cal.predict(lp_all[te], x_all[te], D28["is_new"][te])
        for item, q in zip(D28["item"][te], Qte):
            item_to_q[str(item)] = q
        chosen.append({"fold": fold, "n_test": int(len(te)), "candidate": label, **best})
        print(
            f"{label} fold {fold} {best['objective']} a={best['alpha']} eta={best['dirichlet_eta']} "
            f"quad={best['use_quad']} inner RPS {best['inner_rps']:.4f}",
            flush=True,
        )
    return item_to_q, chosen


def q_from_item_map(items: np.ndarray, item_to_q: dict) -> np.ndarray:
    missing = [it for it in items if it not in item_to_q]
    if missing:
        raise RuntimeError(f"missing forecasts for {len(missing)} items, e.g. {missing[:3]}")
    return np.stack([item_to_q[it] for it in items])


def pack_metrics(P, Q, tasks, sets, draws=DRAWS, seed=SEED):
    per = {"RPS": rps(P, Q), "CE": ce(P, Q), "TVD": tvd(P, Q)}
    out = {"n_artifacts": int(len(P)), "n_tasks": int(len(set(tasks.tolist()))), "cohorts": {}}
    for cohort in ("pooled", "old", "new"):
        mask = np.ones(len(P), dtype=bool) if cohort == "pooled" else sets == cohort
        cols = {m: per[m][mask] for m in per}
        point, ci, p_ge0, _ = task_bootstrap(tasks[mask], cols, draws, seed)
        sc = score_rows(P[mask], Q[mask])
        block = {m: {"point": point[m], "ci95": ci[m]} for m in per}
        block.update({
            "bias_judge_minus_human": sc["bias_judge_minus_human"],
            "mean_judge": sc["mean_judge"],
            "mean_human": sc["mean_human"],
            "mae": sc["mae"],
            "spearman": sc["spearman"],
            "pearson": sc["pearson"],
            "rps_floor": sc["rps_floor"],
            "n_artifacts": int(mask.sum()),
            "n_tasks": int(len(set(tasks[mask].tolist()))),
        })
        out["cohorts"][cohort] = block
    return out


def paired(P, Qa, Qb, tasks, sets, prefix="d", draws=DRAWS, seed=SEED):
    cols_all = {
        f"{prefix}RPS": rps(P, Qa) - rps(P, Qb),
        f"{prefix}CE": ce(P, Qa) - ce(P, Qb),
        f"{prefix}TVD": tvd(P, Qa) - tvd(P, Qb),
    }
    out = {}
    for cohort in ("pooled", "old", "new"):
        mask = np.ones(len(P), dtype=bool) if cohort == "pooled" else sets == cohort
        cols = {k: v[mask] for k, v in cols_all.items()}
        point, ci, p_ge0, _ = task_bootstrap(tasks[mask], cols, draws, seed)
        out[cohort] = {m: {"point": point[m], "ci95": ci[m], "p_ge0": p_ge0[m]} for m in cols}
    return out


def works_vs(paired_block: dict, prim: dict, other: dict) -> str:
    """Exp 29/33-style bar: RPS 95% CI entirely < 0 and point CE, TVD not worse."""
    d = paired_block["dRPS"]
    ce_ok = prim["CE"]["point"] <= other["CE"]["point"]
    tvd_ok = prim["TVD"]["point"] <= other["TVD"]["point"]
    point_ok = d["point"] < 0 and ce_ok and tvd_ok
    if d["ci95"][1] < 0 and point_ok:
        return "works"
    if point_ok:
        return "promising"
    return "not_found"


def bool_beats_rps(paired_block: dict) -> bool:
    """Strict: 95% task-cluster CI of dRPS entirely below 0 (and point < 0)."""
    d = paired_block["dRPS"]
    return bool(d["point"] < 0 and d["ci95"][1] < 0)


def fmt_ci(block: dict, digits: int = 4) -> str:
    lo, hi = block["ci95"]
    return f"{block['point']:.{digits}f} [{lo:.{digits}f}, {hi:.{digits}f}]"


def fmt_d(block: dict, digits: int = 4) -> str:
    lo, hi = block["ci95"]
    return f"{block['point']:+.{digits}f} [{lo:+.{digits}f}, {hi:+.{digits}f}] (p_ge0={block['p_ge0']:.4f})"


def verdicts(models: dict) -> dict:
    """Brutally critical TRUE/FALSE calls. CI that includes 0 is FALSE for 'beats'."""
    const = models["constant_set"]["cohorts"]["pooled"]
    cand = models["candidate-fsc-v1"]["cohorts"]["pooled"]
    fg8 = models["FG8_3fam_struct"]["cohorts"]["pooled"]
    out = {}
    for name in ("h4_struct", "FG8_3fam_struct_plus_thm_ratio", "candidate-fsc-v1", "FG8_3fam_struct"):
        m = models[name]
        vs_c = m["paired_vs_constant_set"]["pooled"]
        out[name] = {
            "clears_constant_bar_works_rule": works_vs(vs_c, m["cohorts"]["pooled"], const) == "works",
            "clears_constant_bar_verdict": works_vs(vs_c, m["cohorts"]["pooled"], const),
            "rps_ci_entirely_below_constant": bool_beats_rps(vs_c),
            "point_ce_not_worse_than_constant": m["cohorts"]["pooled"]["CE"]["point"] <= const["CE"]["point"],
            "point_tvd_not_worse_than_constant": m["cohorts"]["pooled"]["TVD"]["point"] <= const["TVD"]["point"],
        }
        if name in ("h4_struct", "FG8_3fam_struct_plus_thm_ratio"):
            vs_cand = m["paired_vs_candidate-fsc-v1"]["pooled"]
            vs_fg8 = m["paired_vs_FG8_3fam_struct"]["pooled"]
            out[name]["beats_candidate_fsc_v1_rps_ci"] = bool_beats_rps(vs_cand)
            out[name]["beats_candidate_fsc_v1_works_rule"] = works_vs(vs_cand, m["cohorts"]["pooled"], cand) == "works"
            out[name]["beats_FG8_3fam_struct_rps_ci"] = bool_beats_rps(vs_fg8)
            out[name]["beats_FG8_3fam_struct_works_rule"] = works_vs(vs_fg8, m["cohorts"]["pooled"], fg8) == "works"
            # Explicit TRUE/FALSE strings for the report.
            out[name]["TRUE_FALSE"] = {
                "clears_constant_bar": "TRUE" if out[name]["clears_constant_bar_works_rule"] else "FALSE",
                "beats_candidate-fsc-v1": "TRUE" if out[name]["beats_candidate_fsc_v1_rps_ci"] else "FALSE",
                "beats_FG8_3fam_struct": "TRUE" if out[name]["beats_FG8_3fam_struct_rps_ci"] else "FALSE",
            }
    return out


def render_markdown(report: dict) -> str:
    models = report["models"]
    order = [
        ("constant_set", "Fold-wise set-aware constant"),
        ("candidate-fsc-v1", "candidate-fsc-v1 (Exp 29)"),
        ("FG8_3fam_struct", "FG8_3fam_struct (Exp 28 protocol)"),
        ("h4_struct", "h4_struct (H2-free)"),
        ("FG8_3fam_struct_plus_thm_ratio", "FG8_3fam_struct + thm_ratio"),
    ]
    lines = [
        "# Capped H3-free 5-fold nested-CV check on the frozen 445 ratings (11-29-2026)",
        "",
        "**Status:** Phase 0 CPU only. $0. No model, API, or prover calls. No tuning to Experiment 32 residuals. Outer folds are the Experiment 28/29 `cv5_fold` ids. Intervals are 10,000-draw paired task-cluster bootstraps, seed 20261127. Lower is better for RPS, CE and TVD. Spearman and Pearson are secondary.",
        "",
        f"**Snapshot:** {report['n_ratings']} ratings, {report['n_artifacts']} artifacts, {report['n_tasks']} tasks. H3 excluded. The 445-rating panel is exposed development history, not a sealed test.",
        "",
        "## Primary metrics (RPS, CE, TVD first)",
        "",
        "| Forecast | Cohort | RPS [95%] | CE [95%] | TVD [95%] | Bias (judge vs human) | Spearman | Pearson |",
        "| --- | --- | --- | --- | --- | --- | ---: | ---: |",
    ]
    for key, label in order:
        for cohort in ("pooled", "old", "new"):
            b = models[key]["cohorts"][cohort]
            lines.append(
                f"| {label} | {cohort} | {fmt_ci(b['RPS'])} | {fmt_ci(b['CE'], 3)} | {fmt_ci(b['TVD'], 3)} | "
                f"{b['bias_judge_minus_human']:+.3f} ({b['mean_judge']:.3f} vs {b['mean_human']:.3f}) | "
                f"{b['spearman']:.3f} | {b['pearson']:.3f} |"
            )
    lines += [
        "",
        "## Paired differences (row minus column; negative means the row is better)",
        "",
        "| Model | vs fold-wise set-aware constant (dRPS, dCE, dTVD) | vs candidate-fsc-v1 (dRPS) | vs FG8_3fam_struct (dRPS) |",
        "| --- | --- | --- | --- |",
    ]
    for key, label in order:
        vs_c = models[key].get("paired_vs_constant_set", {}).get("pooled")
        if vs_c is None:
            lines.append(f"| {label} | reference | — | — |")
            continue
        vs_cand = models[key].get("paired_vs_candidate-fsc-v1", {}).get("pooled")
        vs_fg8 = models[key].get("paired_vs_FG8_3fam_struct", {}).get("pooled")
        cand_s = fmt_d(vs_cand["dRPS"]) if vs_cand else "— (same model or not applicable)"
        fg8_s = fmt_d(vs_fg8["dRPS"]) if vs_fg8 else "— (same model or not applicable)"
        lines.append(
            f"| {label} | {fmt_d(vs_c['dRPS'])}; CE {fmt_d(vs_c['dCE'], 3)}; TVD {fmt_d(vs_c['dTVD'], 3)} | {cand_s} | {fg8_s} |"
        )
    lines += [
        "",
        "## TRUE/FALSE verdicts (strict)",
        "",
        "A model **clears the constant bar** only if the pooled paired RPS 95% CI lies entirely below 0 and point CE and TVD are not worse (the Experiment 29 `works` rule). A model **beats** `candidate-fsc-v1` or `FG8_3fam_struct` only if the pooled paired RPS 95% CI versus that baseline lies entirely below 0. A better point estimate whose interval includes 0 is **FALSE** for 'beats'. This panel is already exposed, so even a TRUE is not a sealed confirmation.",
        "",
        "| Hypothesis | Verdict |",
        "| --- | --- |",
    ]
    v = report["verdicts"]
    lines.append(f"| `candidate-fsc-v1` clears the fold-wise set-aware constant bar on this opened panel | {'TRUE' if v['candidate-fsc-v1']['clears_constant_bar_works_rule'] else 'FALSE'} ({v['candidate-fsc-v1']['clears_constant_bar_verdict']}) |")
    lines.append(f"| `FG8_3fam_struct` clears the fold-wise set-aware constant bar on this opened panel | {'TRUE' if v['FG8_3fam_struct']['clears_constant_bar_works_rule'] else 'FALSE'} ({v['FG8_3fam_struct']['clears_constant_bar_verdict']}) |")
    for name, label in (
        ("h4_struct", "h4_struct (drop all 6 H2 calls)"),
        ("FG8_3fam_struct_plus_thm_ratio", "FG8_3fam_struct + thm_ratio"),
    ):
        tf = v[name]["TRUE_FALSE"]
        lines.append(f"| `{label}` clears the constant bar | **{tf['clears_constant_bar']}** ({v[name]['clears_constant_bar_verdict']}) |")
        lines.append(f"| `{label}` beats `candidate-fsc-v1` (RPS CI entirely < 0) | **{tf['beats_candidate-fsc-v1']}** |")
        lines.append(f"| `{label}` beats `FG8_3fam_struct` (RPS CI entirely < 0) | **{tf['beats_FG8_3fam_struct']}** |")
    lines += [
        "",
        "## Alignment checks",
        "",
    ]
    for row in report["alignment_checks"]:
        lines.append(f"- {row}")
    lines += [
        "",
        "Per-artifact forecasts written for the five models contain only item/task/set/fold identifiers and model probabilities. They do not contain rater names, rater ids, or raw private ratings.",
        "",
        "**TLDR-end:** [ttj: exp 34 phase 0 nested CV] Capped H3-free 5-fold check of `h4_struct` and `FG8_3fam_struct + thm_ratio` against the fold-wise set-aware constant, `candidate-fsc-v1`, and `FG8_3fam_struct` on the frozen 445-rating snapshot.",
        "",
    ]
    return "\n".join(lines)


def run(output_dir: Path) -> dict:
    t0 = time.time()
    D = load_exp29()
    Qconst = foldwise_set_aware_constant(D)
    Qcand = load_candidate_q(D["item"])
    print("fitting h4_struct", flush=True)
    Qh4, h4_chosen = fit_h4_struct(D)
    print("loading Experiment 28 bundle", flush=True)
    D28 = de.load_bundle(include_test=True, require_complete=True)
    add_thm_ratio(D28)
    if set(D28["item"]) != set(D["item"]):
        raise RuntimeError("Experiment 28 and 29 item sets differ")
    print("fitting FG8_3fam_struct", flush=True)
    fg8_map, fg8_chosen = fit_fg8_family(D28, FG8_FKEYS, "FG8_3fam_struct")
    print("fitting FG8_3fam_struct + thm_ratio", flush=True)
    fg8t_map, fg8t_chosen = fit_fg8_family(D28, FG8_THM_FKEYS, "FG8_3fam_struct_plus_thm_ratio")
    Qfg8 = q_from_item_map(D["item"], fg8_map)
    Qfg8t = q_from_item_map(D["item"], fg8t_map)

    forecasts = {
        "constant_set": Qconst,
        "candidate-fsc-v1": Qcand,
        "FG8_3fam_struct": Qfg8,
        "h4_struct": Qh4,
        "FG8_3fam_struct_plus_thm_ratio": Qfg8t,
    }
    P, tasks, sets = D["P"], D["task"], D["set"]
    models = {name: pack_metrics(P, Q, tasks, sets) for name, Q in forecasts.items()}
    for name, Q in forecasts.items():
        if name != "constant_set":
            models[name]["paired_vs_constant_set"] = paired(P, Q, Qconst, tasks, sets)
        if name not in ("candidate-fsc-v1", "constant_set"):
            models[name]["paired_vs_candidate-fsc-v1"] = paired(P, Q, Qcand, tasks, sets)
        if name not in ("FG8_3fam_struct", "constant_set"):
            models[name]["paired_vs_FG8_3fam_struct"] = paired(P, Q, Qfg8, tasks, sets)

    cand_rps = models["candidate-fsc-v1"]["cohorts"]["pooled"]["RPS"]["point"]
    const_rps = models["constant_set"]["cohorts"]["pooled"]["RPS"]["point"]
    fg8_rps = models["FG8_3fam_struct"]["cohorts"]["pooled"]["RPS"]["point"]
    alignment = [
        f"candidate-fsc-v1 pooled RPS {cand_rps:.6f} versus published 0.0684 (abs diff {abs(cand_rps - CANDIDATE_RPS_PUBLISHED):.6f}).",
        f"fold-wise set-aware constant pooled RPS {const_rps:.6f} versus published 0.1186 (abs diff {abs(const_rps - CONSTANT_RPS_PUBLISHED):.6f}).",
        f"FG8_3fam_struct pooled RPS {fg8_rps:.6f} versus published nested_frontier_global 0.0685 (abs diff {abs(fg8_rps - FG8_RPS_PUBLISHED):.6f}); Experiment 28 selected FG8 in all five frontier-global folds.",
        "No H2, H3, or is_new feature entered h4_struct or either FG8 model.",
        "Outer folds are the Experiment 28/29 cv5_fold ids. h4_struct inner folds use seed 20261127+fold, matching Experiment 29. FG8 models use make_4fold_inner_tasks, matching Experiment 28.",
        f"Runtime {time.time() - t0:.1f} seconds. CPU only.",
    ]
    report = {
        "experiment_id": 34,
        "date": "11-29-2026",
        "status": "phase0_cpu_only_diagnostic_on_exposed_445",
        "description": (
            "Capped H3-free 5-fold nested CV of h4_struct and FG8_3fam_struct+thm_ratio "
            "on the frozen 445-rating snapshot, compared with the fold-wise set-aware "
            "constant, candidate-fsc-v1, and FG8_3fam_struct. Not a sealed test."
        ),
        "n_ratings": 445,
        "n_artifacts": 175,
        "n_tasks": 50,
        "h3_excluded": True,
        "h2_excluded_from_new_models": True,
        "tuned_to_exp32_residuals": False,
        "bootstrap": {"draws": DRAWS, "seed": SEED, "unit": "task", "point": "mean over artifacts"},
        "features": {
            "h4_struct": H4_STRUCT_FEATURES,
            "FG8_3fam_struct_dist_keys": FG8_DKEYS,
            "FG8_3fam_struct_feat_keys": FG8_FKEYS,
            "FG8_3fam_struct_plus_thm_ratio_feat_keys": FG8_THM_FKEYS,
        },
        "chosen_per_fold": {
            "h4_struct": h4_chosen,
            "FG8_3fam_struct": fg8_chosen,
            "FG8_3fam_struct_plus_thm_ratio": fg8t_chosen,
        },
        "models": models,
        "alignment_checks": alignment,
    }
    report["verdicts"] = verdicts(models)

    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "nested_cv_445_11-29-2026.json").write_text(json.dumps(report, indent=2) + "\n")
    (output_dir / "nested_cv_445_11-29-2026.md").write_text(render_markdown(report))
    # Per-artifact forecasts: identifiers + model probabilities only.
    pred_path = output_dir / "nested_cv_445_per_artifact_forecasts_11-29-2026.csv"
    fieldnames = ["item", "task", "set", "cv5_fold", "model", *[f"q{k}" for k in range(6)]]
    with pred_path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        for name, Q in forecasts.items():
            for i, item in enumerate(D["item"]):
                writer.writerow({
                    "item": item,
                    "task": D["task"][i],
                    "set": D["set"][i],
                    "cv5_fold": int(D["cv5_fold"][i]),
                    "model": name,
                    **{f"q{k}": float(Q[i, k]) for k in range(6)},
                })
    print("VERDICTS", json.dumps(report["verdicts"], indent=2))
    for name in ("constant_set", "candidate-fsc-v1", "FG8_3fam_struct", "h4_struct", "FG8_3fam_struct_plus_thm_ratio"):
        b = models[name]["cohorts"]["pooled"]
        print(name, "RPS", round(b["RPS"]["point"], 4), "CE", round(b["CE"]["point"], 3), "TVD", round(b["TVD"]["point"], 3))
    return report


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=EXP / "results")
    args = parser.parse_args(argv)
    run(args.output_dir)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

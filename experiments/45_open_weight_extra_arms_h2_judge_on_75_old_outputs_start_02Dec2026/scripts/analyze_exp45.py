#!/usr/bin/env python3
"""Experiment 45 pure-CPU deterministic scorer & plotter (zero model calls).

Computes exact Experiment 38 Old-75 metrics (RPS, CE, TVD primary with 10,000 task-cluster bootstrap draws,
seed = 20261127, vs leave-one-task-out human marginal constant; signed bias, ICC(A,1), Spearman, Pearson secondary)
plus 5-fold task-CV cumulative-logit post-calibration on cv5_fold, labelling every open-weight model
"open-weight extra arm".
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import stats

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import Ordinal  # noqa: E402

RATINGS_CSV = EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv"
CACHED_H2_CSV = EXP28_DIR / "data_11-26-2026/judge_scores_h2_11-26-2026.csv"
PINNED_SHAS = {
    "artifacts_445": (RATINGS_CSV, "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e"),
    "cached_h2_scores": (CACHED_H2_CSV, "1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3"),
}

EPS = 1e-6
DRAWS = 10000
SEED = 20261127
COMPLETE_MIN = 214  # 95% of 225
SCORES = np.arange(6, dtype=np.float64)

OPEN_WEIGHT_ARMS = [
    ("kimi_k3", "Kimi K3 (open-weight extra arm)"),
    ("glm_5_3", "GLM 5.3 (open-weight extra arm)"),
    ("deepseek_v4_1_flash", "DeepSeek V4.1 Flash 1017 (open-weight extra arm)"),
]


def verify_pins() -> dict[str, str]:
    out = {}
    for k, (p, exp_h) in PINNED_SHAS.items():
        act = hashlib.sha256(p.read_bytes()).hexdigest()
        if act != exp_h:
            raise RuntimeError(f"SHA-256 mismatch on {k}: expected {exp_h}, got {act}")
        out[k] = act
    return out


def hist_pmf(v: list[int]) -> np.ndarray:
    return np.bincount(np.asarray(v, dtype=int), minlength=6) / len(v)


def smooth_pmf(p: np.ndarray) -> np.ndarray:
    p = np.maximum(np.asarray(p, dtype=np.float64), EPS)
    return p / p.sum(axis=-1, keepdims=True)


def rps_art(P: np.ndarray, Q: np.ndarray) -> np.ndarray:
    pc = np.cumsum(P, axis=-1)[..., :5]
    qc = np.cumsum(Q, axis=-1)[..., :5]
    return np.mean((qc - pc) ** 2 + pc * (1.0 - pc), axis=-1)


def ce_art(P: np.ndarray, Q: np.ndarray) -> np.ndarray:
    return -np.sum(np.where(P > 0, P * np.log(np.where(Q > 0, Q, 1.0)), 0.0), axis=-1)


def tvd_art(P: np.ndarray, Q: np.ndarray) -> np.ndarray:
    return 0.5 * np.abs(P - Q).sum(axis=-1)


def loto_constant_old(C: np.ndarray, tasks: np.ndarray) -> np.ndarray:
    Q = np.zeros_like(C, dtype=np.float64)
    for t in set(tasks.tolist()):
        m = tasks == t
        c = C[~m].sum(axis=0)
        Q[m] = smooth_pmf(c / c.sum())
    return Q


def pearson_corr(a: np.ndarray, b: np.ndarray) -> float:
    a = a - a.mean()
    b = b - b.mean()
    d = float(np.sqrt((a * a).sum() * (b * b).sum()))
    return float((a * b).sum() / d) if d > 0 else float("nan")


def spearman_corr(a: np.ndarray, b: np.ndarray) -> float:
    if float(np.max(a) - np.min(a)) <= 1e-12 or float(np.max(b) - np.min(b)) <= 1e-12:
        return float("nan")
    return pearson_corr(stats.rankdata(a), stats.rankdata(b))


def icc_a1(x: np.ndarray, y: np.ndarray) -> float:
    Y = np.column_stack([x, y]).astype(np.float64)
    n, k = Y.shape
    gm = Y.mean()
    ssr = k * ((Y.mean(axis=1) - gm) ** 2).sum()
    ssc = n * ((Y.mean(axis=0) - gm) ** 2).sum()
    sse = ((Y - gm) ** 2).sum() - ssr - ssc
    msr = ssr / (n - 1)
    msc = ssc / (k - 1)
    mse = sse / ((n - 1) * (k - 1))
    den = msr + (k - 1) * mse + k * (msc - mse) / n
    return float((msr - mse) / den) if den > 0 else float("nan")


def load_old75_ratings() -> list[dict]:
    with RATINGS_CSV.open(newline="") as fh:
        rows = [r for r in csv.DictReader(fh) if r["set"] == "old"]
    rows.sort(key=lambda r: r["item"])
    if len(rows) != 75:
        raise RuntimeError(f"Expected 75 old rows, got {len(rows)}")
    out = []
    for r in rows:
        rats = [int(x) for x in r["ratings_all"].split()]
        out.append({
            "item": r["item"],
            "task": r["task"],
            "cv5_fold": int(r["cv5_fold"]),
            "ratings": rats,
            "astra_mean": float(r["astra"]),
            "opus_mean": float(r["opus"]),
        })
    return out


def load_cached_frontier_old75() -> dict[str, dict[str, list[int]]]:
    by_j: dict[str, dict[str, dict[int, int]]] = {}
    with CACHED_H2_CSV.open(newline="") as fh:
        for r in csv.DictReader(fh):
            if r["set"] != "old":
                continue
            by_j.setdefault(r["judge"], {}).setdefault(r["item"], {})[int(r["repeat"])] = int(r["score_0to5"])
    out: dict[str, dict[str, list[int]]] = {}
    for j, imap in by_j.items():
        out[j] = {it: [imap[it][rep] for rep in sorted(imap[it])] for it in imap}
    return out


def load_gateway_arm_jsonl(jsonl_path: Path, expected_items: list[str]) -> dict:
    expected_req_ids = [f"{it}#r{rep}" for it in expected_items for rep in (1, 2, 3)]
    ok_by_id: dict[str, dict] = {}
    all_attempts: list[dict] = []
    if jsonl_path.exists():
        for line in jsonl_path.read_text().splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            all_attempts.append(rec)
            if rec.get("status") == "ok" and rec.get("parsed_score_0_5") in (0, 1, 2, 3, 4, 5):
                ok_by_id[str(rec["id"])] = rec

    missing_ids = [rid for rid in expected_req_ids if rid not in ok_by_id]
    failed_attempts = [
        {
            "id": a.get("id"),
            "attempt": a.get("attempt"),
            "http_status": a.get("http_status"),
            "parse_method": a.get("parse_method"),
            "elapsed_seconds": a.get("elapsed_seconds"),
            "detail": str(a.get("error") or a.get("raw_response") or "")[:200],
        }
        for a in all_attempts
        if a.get("status") != "ok"
    ]
    repeats_by_item: dict[str, list[int]] = {}
    partial_items: list[str] = []
    zero_repeat_items: list[str] = []
    for it in expected_items:
        vals = [int(ok_by_id[f"{it}#r{rep}"]["parsed_score_0_5"]) for rep in (1, 2, 3) if f"{it}#r{rep}" in ok_by_id]
        repeats_by_item[it] = vals
        if len(vals) == 0:
            zero_repeat_items.append(it)
        elif len(vals) < 3:
            partial_items.append(it)

    elaps = [float(r["elapsed_seconds"]) for r in ok_by_id.values() if r.get("elapsed_seconds") is not None]
    resp_models = sorted({str(r.get("response_model", "")) for r in ok_by_id.values()})
    parse_methods: dict[str, int] = {}
    for r in ok_by_id.values():
        pm = str(r.get("parse_method", "unknown"))
        parse_methods[pm] = parse_methods.get(pm, 0) + 1

    return {
        "n_ok_requests": len(ok_by_id),
        "n_expected_requests": 225,
        "n_total_attempts": len(all_attempts),
        "missing_request_ids": missing_ids,
        "failed_attempts": failed_attempts,
        "partial_items": partial_items,
        "zero_repeat_items": zero_repeat_items,
        "repeats_by_item": repeats_by_item,
        "ok_records_by_id": ok_by_id,
        "response_models": resp_models,
        "parse_methods": parse_methods,
        "median_elapsed_s": float(np.median(elaps)) if elaps else None,
        "mean_elapsed_s": float(np.mean(elaps)) if elaps else None,
    }


def eval_old75_judge(
    ratings: list[dict],
    repeats_by_item: dict[str, list[int]],
    q_override: np.ndarray | None = None,
) -> dict:
    """Exact Experiment 38 Old-75 evaluation (10,000 task-cluster bootstrap draws, seed = 20261127)."""
    n = len(ratings)
    tasks = np.array([r["task"] for r in ratings])
    C = np.stack([np.bincount(r["ratings"], minlength=6).astype(np.float64) for r in ratings])
    P = C / C.sum(axis=1, keepdims=True)
    Q_const = loto_constant_old(C, tasks)

    if q_override is not None:
        Q = q_override
        j_mean = Q @ SCORES
    else:
        Q = np.zeros((n, 6), dtype=np.float64)
        j_mean = np.zeros(n, dtype=np.float64)
        for i, r in enumerate(ratings):
            vals = repeats_by_item.get(r["item"], [])
            if len(vals) > 0:
                Q[i] = smooth_pmf(hist_pmf(vals))
                j_mean[i] = float(np.mean(vals))
            else:
                # PREREG missingness imputation: preserve 75/75 denominator using LOTO constant
                Q[i] = Q_const[i]
                j_mean[i] = float(Q_const[i] @ SCORES)

    h_mean = P @ SCORES
    rv, cv, tv = rps_art(P, Q), ce_art(P, Q), tvd_art(P, Q)
    rc, cc, tc = rps_art(P, Q_const), ce_art(P, Q_const), tvd_art(P, Q_const)

    def metric_fn(ix: np.ndarray) -> dict[str, float]:
        return {
            "RPS": float(rv[ix].mean()),
            "CE": float(cv[ix].mean()),
            "TVD": float(tv[ix].mean()),
            "const_RPS": float(rc[ix].mean()),
            "const_CE": float(cc[ix].mean()),
            "const_TVD": float(tc[ix].mean()),
            "dRPS": float((rv[ix] - rc[ix]).mean()),
            "dCE": float((cv[ix] - cc[ix]).mean()),
            "dTVD": float((tv[ix] - tc[ix]).mean()),
            "mean_judge": float(j_mean[ix].mean()),
            "mean_human": float(h_mean[ix].mean()),
            "bias": float((j_mean[ix] - h_mean[ix]).mean()),
            "ICC_A1": icc_a1(j_mean[ix], h_mean[ix]),
            "Spearman": spearman_corr(j_mean[ix], h_mean[ix]),
            "Pearson": pearson_corr(j_mean[ix], h_mean[ix]),
        }

    point = metric_fn(np.arange(n))
    ut = sorted(set(tasks.tolist()))
    by_t = {t: np.where(tasks == t)[0] for t in ut}
    rng = np.random.default_rng(SEED)
    acc: dict[str, list[float]] = {k: [] for k in point}
    for _ in range(DRAWS):
        picks = rng.integers(0, len(ut), len(ut))
        ix = np.concatenate([by_t[ut[i]] for i in picks])
        m = metric_fn(ix)
        for k, v in m.items():
            acc[k].append(v)

    out = {
        k: {
            "est": float(point[k]),
            "lo": float(np.nanpercentile(acc[k], 2.5)),
            "hi": float(np.nanpercentile(acc[k], 97.5)),
        }
        for k in point
    }
    out["beats_constant"] = bool(out["dRPS"]["hi"] < 0.0 and out["dCE"]["est"] <= 0.0 and out["dTVD"]["est"] <= 0.0)
    return out


def eval_post_calibrated_cv5(ratings: list[dict], score_cols: dict[str, np.ndarray]) -> dict[str, dict]:
    """Secondary 5-fold task-CV cumulative-logit post-calibration on the 25 old tasks (75 items)."""
    n = len(ratings)
    C = np.stack([np.bincount(r["ratings"], minlength=6).astype(np.float64) for r in ratings])
    P = C / C.sum(axis=1, keepdims=True)
    folds = np.array([r["cv5_fold"] for r in ratings])
    D_base = {"C": C, "P": P, "set": np.array(["old"] * n), "n": n}
    for k, arr in score_cols.items():
        D_base[k] = arr

    specs: list[tuple[str, list[str]]] = [(k, [k]) for k in score_cols]
    ow_keys = [k for k in score_cols if k.startswith("ow_")]
    if len(ow_keys) >= 2:
        specs.append(("ow_ensemble_ordinal (open-weight extra arm)", ow_keys))

    out = {}
    for label, cols in specs:
        Q_oof = np.zeros((n, 6), dtype=np.float64)
        for f in range(5):
            te = np.where(folds == f)[0]
            tr = np.where(folds != f)[0]
            mod = Ordinal(cols, alpha=0.1, m=0.0, objective="rps", const_mode="pooled").fit(D_base, tr)
            Q_oof[te] = mod.predict(D_base, te, 1.0)
        out[label] = eval_old75_judge(ratings, {}, q_override=Q_oof)
    return out


def make_figure(raw_eval: dict[str, dict], cal_eval: dict[str, dict], out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(12.8, 4.9), dpi=180)

    # Panel A: Old-75 Signed Bias (Judge - Human on 0..5) [95% CI], matching Exp 38
    ax = axes[0]
    keys_a = list(raw_eval.keys())
    yp = np.arange(len(keys_a))
    for i, k in enumerate(keys_a):
        b = raw_eval[k]["bias"]
        col = "#d95f02" if "open-weight extra arm" in k else "#1b9e77"
        ax.plot([b["lo"], b["hi"]], [i, i], color=col, linewidth=3.0)
        ax.scatter([b["est"]], [i], color=col, s=42, zorder=3)
    ax.axvline(0.0, color="#222222", linestyle="--", linewidth=1.1)
    ax.set_yticks(yp)
    ax.set_yticklabels(keys_a, fontsize=8.2)
    ax.invert_yaxis()
    ax.set_xlabel("Signed Bias on Old 75 (Judge - Human, 0..5 scale)")
    ax.set_title("A. Old-75 Leniency Bias: Frontier vs Open-Weight Extra Arms", fontsize=9.8)
    ax.grid(True, linestyle="--", alpha=0.5)

    # Panel B: Old-75 RPS [95% CI] — Uncalibrated 3-Repeat vs 5-Fold Post-Calibrated Ordinal
    ax2 = axes[1]
    rows_b: list[tuple[str, dict, str]] = [
        ("LOTO Constant (Old 75)", next(iter(raw_eval.values()))["const_RPS"], "#666666"),
    ]
    for k, v in raw_eval.items():
        short = k.replace(" (open-weight extra arm)", " [OW extra, raw3]")
        col = "#d95f02" if "open-weight" in k else "#1b9e77"
        rows_b.append((short, v["RPS"], col))
    for k, v in cal_eval.items():
        short = k.replace(" (open-weight extra arm)", "").replace("ow_", "OW extra cal: ").replace("frontier_", "Frontier cal: ")
        col = "#e7298a" if ("OW" in short or "open-weight" in k) else "#2b5c8f"
        rows_b.append((short, v["RPS"], col))

    yp2 = np.arange(len(rows_b))
    for i, (_, rdict, col) in enumerate(rows_b):
        ax2.plot([rdict["lo"], rdict["hi"]], [i, i], color=col, linewidth=2.6)
        ax2.scatter([rdict["est"]], [i], color=col, s=34, zorder=3)
    ax2.axvline(next(iter(raw_eval.values()))["const_RPS"]["est"], color="#444444", linestyle="--", linewidth=1.1)
    ax2.set_yticks(yp2)
    ax2.set_yticklabels([lbl for lbl, _, _ in rows_b], fontsize=7.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Old-75 RPS (25 tasks, 75 items; lower = better)")
    ax2.set_title("B. Old-75 RPS: Raw 3-Repeat vs 5-Fold Calibrated", fontsize=9.4)
    ax2.grid(True, linestyle="--", alpha=0.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_analysis(raw_dir: Path, out_dir: Path) -> dict:
    verified_hashes = verify_pins()
    ratings = load_old75_ratings()
    items_sorted = [r["item"] for r in ratings]
    cached_frontier = load_cached_frontier_old75()
    out_dir.mkdir(parents=True, exist_ok=True)

    raw_eval: dict[str, dict] = {
        "GPT-6 Astra (frontier cached API)": eval_old75_judge(ratings, cached_frontier["H2_astra"]),
        "Claude Opus 5.5 (frontier cached gateway)": eval_old75_judge(ratings, cached_frontier["H2_opus"]),
    }
    harness_map: dict[str, str] = {
        "GPT-6 Astra (frontier cached API)": "OpenAI Responses API, high (cached Exp 21/25)",
        "Claude Opus 5.5 (frontier cached gateway)": "Vals gateway, max (cached Exp 21/25)",
    }

    score_cols_for_cal: dict[str, np.ndarray] = {
        "frontier_H2_astra": np.array([r["astra_mean"] for r in ratings], dtype=np.float64),
        "frontier_H2_opus": np.array([r["opus_mean"] for r in ratings], dtype=np.float64),
    }

    arm_completeness: dict[str, dict] = {}
    parsed_csv_rows: list[list[object]] = []

    for slug, display_name in OPEN_WEIGHT_ARMS:
        jpath = raw_dir / f"raw_old75_gw_{slug}.jsonl"
        loaded = load_gateway_arm_jsonl(jpath, items_sorted)
        arm_completeness[slug] = {
            "display_name": display_name,
            "arm_label": "open-weight extra arm",
            "n_ok_requests": loaded["n_ok_requests"],
            "n_expected_requests": loaded["n_expected_requests"],
            "n_total_attempts": loaded["n_total_attempts"],
            "passes_completeness_214": loaded["n_ok_requests"] >= COMPLETE_MIN,
            "missing_request_ids": loaded["missing_request_ids"],
            "failed_attempts": loaded["failed_attempts"],
            "partial_items": loaded["partial_items"],
            "zero_repeat_items": loaded["zero_repeat_items"],
            "response_models": loaded["response_models"],
            "parse_methods": loaded["parse_methods"],
            "median_elapsed_s": loaded["median_elapsed_s"],
            "mean_elapsed_s": loaded["mean_elapsed_s"],
        }
        for rid in sorted(loaded["ok_records_by_id"]):
            rec = loaded["ok_records_by_id"][rid]
            parsed_csv_rows.append([
                slug,
                rec["requested_model"],
                rec["response_model"],
                "open-weight extra arm",
                rec["item"],
                rec["task"],
                rec["split"],
                rec["repeat"],
                rec["parsed_score_0_5"],
                rec["parse_method"],
                rec["http_status"],
                rec["elapsed_seconds"],
            ])

        if loaded["n_ok_requests"] >= COMPLETE_MIN:
            ev = eval_old75_judge(ratings, loaded["repeats_by_item"])
            raw_eval[display_name] = ev
            harness_map[display_name] = "Stanford AI Gateway /v1/chat/completions, temp=0 (open-weight extra arm)"
            means = []
            for r in ratings:
                vals = loaded["repeats_by_item"][r["item"]]
                means.append(float(np.mean(vals)) if vals else float(np.mean(r["ratings"])))
            score_cols_for_cal[f"ow_{slug} (open-weight extra arm)"] = np.array(means, dtype=np.float64)

    cal_eval = eval_post_calibrated_cv5(ratings, score_cols_for_cal)

    # Write parsed scores CSV
    with (out_dir / "exp45_old75_open_weight_scores_12-02-2026.csv").open("w", newline="") as f_sc:
        w_sc = csv.writer(f_sc, lineterminator="\n")
        w_sc.writerow([
            "arm_slug", "requested_model", "response_model", "arm_label",
            "item", "task", "split", "repeat", "score_0to5", "parse_method", "http_status", "elapsed_seconds",
        ])
        w_sc.writerows(parsed_csv_rows)

    # Write Exp-38-compatible summary CSV
    with (out_dir / "exp45_exp38_table_12-02-2026.csv").open("w", newline="") as f_tb:
        w_tb = csv.writer(f_tb, lineterminator="\n")
        w_tb.writerow([
            "judge", "old_set_harness",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_const", "dRPS_lo", "dRPS_hi",
            "dCE_vs_const", "dTVD_vs_const", "beats_constant",
            "mean_judge", "mean_human",
            "bias_J_minus_H", "bias_lo", "bias_hi",
            "ICC_A1", "Spearman", "Pearson",
        ])
        for jname, ev in raw_eval.items():
            w_tb.writerow([
                jname, harness_map[jname],
                f"{ev['RPS']['est']:.6f}", f"{ev['RPS']['lo']:.6f}", f"{ev['RPS']['hi']:.6f}",
                f"{ev['CE']['est']:.6f}", f"{ev['CE']['lo']:.6f}", f"{ev['CE']['hi']:.6f}",
                f"{ev['TVD']['est']:.6f}", f"{ev['TVD']['lo']:.6f}", f"{ev['TVD']['hi']:.6f}",
                f"{ev['dRPS']['est']:.6f}", f"{ev['dRPS']['lo']:.6f}", f"{ev['dRPS']['hi']:.6f}",
                f"{ev['dCE']['est']:.6f}", f"{ev['dTVD']['est']:.6f}", ev["beats_constant"],
                f"{ev['mean_judge']['est']:.6f}", f"{ev['mean_human']['est']:.6f}",
                f"{ev['bias']['est']:.6f}", f"{ev['bias']['lo']:.6f}", f"{ev['bias']['hi']:.6f}",
                f"{ev['ICC_A1']['est']:.6f}", f"{ev['Spearman']['est']:.6f}", f"{ev['Pearson']['est']:.6f}",
            ])

    completed_ow = [disp for _, disp in OPEN_WEIGHT_ARMS if disp in raw_eval]
    if len(completed_ow) == 0:
        verdict = "SKIPPED — GATEWAY_OR_COMPLETENESS_FAILURE"
        h1_pass = False
        h2_pass = False
    else:
        h1_pass = all(raw_eval[d]["bias"]["lo"] > 0.0 for d in completed_ow)
        any_ow_beats_const = any(raw_eval[d]["beats_constant"] for d in completed_ow)
        opus_rps = raw_eval["Claude Opus 5.5 (frontier cached gateway)"]["RPS"]["est"]
        opus_leads_all_ow = all(opus_rps <= raw_eval[d]["RPS"]["est"] for d in completed_ow)
        h2_pass = (not any_ow_beats_const) and opus_leads_all_ow
        if any_ow_beats_const:
            verdict = "OPEN-WEIGHT EXTRA ARM BEATS CONSTANT (diagnostic)"
        elif h1_pass and h2_pass:
            verdict = "PASS — POSITIVE BIAS GENERALIZES TO OPEN-WEIGHT EXTRA ARMS; FRONTIER OPUS LEADS RPS (diagnostic)"
        else:
            verdict = "MIXED — OPEN-WEIGHT EXTRA ARM BIAS OR RANKING DIVERGES FROM FRONTIER (diagnostic)"

    make_figure(raw_eval, cal_eval, out_dir / "fig_exp45_open_weight_old75.png")

    payload = {
        "experiment": "45_open_weight_extra_arms_h2_judge_on_75_old_outputs_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs": True,
        "arm_policy": "All open-weight models explicitly labelled 'open-weight extra arm'; headline judges remain frontier models only; zero Llama 4.",
        "harness_and_model": {
            "gateway": "Stanford AI Gateway (https://aiapi-prod.stanford.edu/v1, OpenAI-compatible)",
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "extra_cost_usd": 0.0,
        },
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "pinned_sha256": verified_hashes,
        "completeness": arm_completeness,
        "hypotheses": {
            "completed_open_weight_arms": completed_ow,
            "H1_all_completed_ow_arms_have_bias_lower95_gt_0": h1_pass,
            "H2_no_ow_arm_beats_const_and_frontier_opus_leads_rps": h2_pass,
            "overall_verdict": verdict,
        },
        "exp38_format_old75_evaluation": raw_eval,
        "cv5_ordinal_post_calibrated_old75_evaluation": cal_eval,
    }
    (out_dir / "exp45_metrics_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--raw-dir", type=Path, default=EXP_DIR / "results")
    ap.add_argument("--output-dir", type=Path, default=EXP_DIR / "results")
    args = ap.parse_args()
    res = run_analysis(args.raw_dir, args.output_dir)
    print("Overall verdict:", res["hypotheses"]["overall_verdict"])
    print("Hypotheses:", json.dumps(res["hypotheses"], indent=2))


if __name__ == "__main__":
    main()

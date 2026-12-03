#!/usr/bin/env python3
"""Experiment 38 analysis (dated 12-02-2026). CPU only, no model calls. Diagnostic, not confirmation.

Inputs (SHA-256 pinned in PREREG.md):
  - DEV_HISTORY_445 per-artifact ratings: Exp 29 artifacts_11-27-2026.csv (column ratings_all, 445 ratings, 175 artifacts).
  - Cached H2 scores: Exp 28 judge_scores_h2_11-26-2026.csv (old = API/gateway, new = CLI).
  - New old-75 CLI scores: results/raw_old75_cli_{astra,opus}.jsonl from scripts/run_h2_cli.py.
Outputs (aggregates only, no rater names or rater-level rows):
  - results/h2_old75_cli_scores_12-02-2026.csv, results/metrics_12-02-2026.json, results/old_bias_and_pooled_drps_12-02-2026.png
Definitions follow Exp 25 evalcore.py: judge distribution = histogram of 3 repeat scores, floored at 1e-6 and renormalised;
human distribution = empirical rating histogram; normalised RPS over 5 thresholds; CE = -sum p_H log q; TVD = 0.5 L1.
Every metric is averaged per artifact, equal weight over artifacts. Constant = leave-one-task-out human marginal computed
inside each set (set-aware). Task-cluster bootstrap: 10,000 draws, seed 20261127, whole tasks resampled.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy import stats

ROOT = Path(__file__).resolve().parents[3]
EXP = Path(__file__).resolve().parents[1]
RATINGS = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv"
CACHED = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/judge_scores_h2_11-26-2026.csv"
SHA = {RATINGS: "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
       CACHED: "1cb28d7fa293625a5c720d9566bd84c795206b89a396926a908b68e1faee02b3"}
REQ_SHA = "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483"
EPS = 1e-6
DRAWS, SEED = 10000, 20261127
JUDGES = {"astra": "H2_astra", "opus": "H2_opus"}
LABEL = {"astra": "GPT-6 Astra", "opus": "Claude Opus 5.5"}
MARGIN = 0.02
COMPLETE_MIN = 214


# ------------------------------------------------------------------ metric primitives
def hist(v):
    return np.bincount(np.asarray(v, int), minlength=6) / len(v)


def smooth(p):
    p = np.maximum(np.asarray(p, float), EPS)
    return p / p.sum(-1, keepdims=True)


def rps_art(P, Q):
    pc, qc = np.cumsum(P, -1)[..., :5], np.cumsum(Q, -1)[..., :5]
    return np.mean((qc - pc) ** 2 + pc * (1 - pc), -1)


def ce_art(P, Q):
    return -np.sum(np.where(P > 0, P * np.log(np.where(Q > 0, Q, 1)), 0.0), -1)


def tvd_art(P, Q):
    return 0.5 * np.abs(P - Q).sum(-1)


def loto_constant(C, tasks, setid):
    """Set-aware constant: per artifact, the human marginal of all OTHER tasks in the SAME set."""
    Q = np.zeros_like(C)
    for t in set(tasks):
        m = tasks == t
        other = (~m) & (setid == setid[m][0])
        c = C[other].sum(0)
        Q[m] = smooth(c / c.sum())
    return Q


def pearson(a, b):
    a, b = a - a.mean(), b - b.mean()
    d = np.sqrt((a * a).sum() * (b * b).sum())
    return float((a * b).sum() / d) if d > 0 else float("nan")


def spearman(a, b):
    return pearson(stats.rankdata(a), stats.rankdata(b))


def within_set_spearman(j, h, setid):
    js, hs = [], []
    for s in np.unique(setid):
        m = setid == s
        if m.sum() < 3:
            continue
        js.append(stats.rankdata(j[m]) / m.sum()); hs.append(stats.rankdata(h[m]) / m.sum())
    return pearson(np.concatenate(js), np.concatenate(hs))


def icc_a1(x, y):
    """ICC(A,1), two-way random effects, absolute agreement, single measure (McGraw & Wong), 2 'raters' = judge, human."""
    Y = np.column_stack([x, y]).astype(float)
    n, k = Y.shape
    gm = Y.mean()
    ssr = k * ((Y.mean(1) - gm) ** 2).sum(); ssc = n * ((Y.mean(0) - gm) ** 2).sum()
    sse = ((Y - gm) ** 2).sum() - ssr - ssc
    msr, msc, mse = ssr / (n - 1), ssc / (k - 1), sse / ((n - 1) * (k - 1))
    den = msr + (k - 1) * mse + k * (msc - mse) / n
    return float((msr - mse) / den) if den > 0 else float("nan")


# ------------------------------------------------------------------ loading
def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load_ratings():
    rows = list(csv.DictReader(open(RATINGS)))
    return {r["item"]: {"task": r["task"], "set": r["set"], "ratings": [int(x) for x in r["ratings_all"].split()]} for r in rows}


def load_cached():
    out = {}
    for r in csv.DictReader(open(CACHED)):
        out.setdefault((r["judge"], r["set"], r["item"]), {})[int(r["repeat"])] = int(r["score_0to5"])
    return out


def load_cli(raw_path: Path, request_ids: list[str]):
    """Latest ok record per id; also every non-ok attempt (failed cells are listed, never dropped)."""
    ok, attempts, quota = {}, [], []
    if raw_path.exists():
        for l in raw_path.read_text().splitlines():
            if not l.strip():
                continue
            r = json.loads(l)
            if r["id"] == "__quota__":
                quota.append(r); continue
            attempts.append(r)
            if r["status"] == "ok":
                ok[r["id"]] = r
    missing = [i for i in request_ids if i not in ok]
    failed_attempts = [{k: a.get(k) for k in ("id", "status", "route", "attempt", "parse_method", "returncode", "elapsed_seconds")}
                       | {"detail": (a.get("error") or a.get("stderr_tail") or a.get("raw_response") or "")[:200]}
                       for a in attempts if a["status"] != "ok"]
    return ok, missing, failed_attempts, attempts, quota


# ------------------------------------------------------------------ bootstrap
def boot_indices(tasks, rng):
    ut = sorted(set(tasks)); by = {t: np.where(tasks == t)[0] for t in ut}
    for _ in range(DRAWS):
        pick = rng.integers(0, len(ut), len(ut))
        yield np.concatenate([by[ut[i]] for i in pick])


def summarize(fn, tasks):
    point = fn(np.arange(len(tasks)))
    acc = {k: [] for k in point}
    for ix in boot_indices(tasks, np.random.default_rng(SEED)):
        for k, v in fn(ix).items():
            acc[k].append(v)
    return {k: {"est": float(point[k]), "lo": float(np.nanpercentile(acc[k], 2.5)), "hi": float(np.nanpercentile(acc[k], 97.5))} for k in point}


def build(items, ratings, scores):
    P = np.array([hist(ratings[i]["ratings"]) for i in items]); C = np.array([np.bincount(ratings[i]["ratings"], minlength=6) for i in items], float)
    Q = smooth(np.array([hist(scores[i]) for i in items]))
    tasks = np.array([ratings[i]["task"] for i in items]); setid = np.array([0 if ratings[i]["set"] == "old" else 1 for i in items])
    jm = np.array([np.mean(scores[i]) for i in items]); hm = np.array([np.mean(ratings[i]["ratings"]) for i in items])
    Qc = loto_constant(C, tasks, setid)
    pa = {"RPS": rps_art(P, Q), "CE": ce_art(P, Q), "TVD": tvd_art(P, Q)}
    pc = {"RPS": rps_art(P, Qc), "CE": ce_art(P, Qc), "TVD": tvd_art(P, Qc)}
    return dict(P=P, C=C, Q=Q, tasks=tasks, setid=setid, jm=jm, hm=hm, pa=pa, pc=pc)


def metric_fn(d):
    def fn(ix):
        o = {}
        for m in ("RPS", "CE", "TVD"):
            o[m] = d["pa"][m][ix].mean(); o[f"constant_{m}"] = d["pc"][m][ix].mean(); o[f"d{m}_vs_setaware_constant"] = o[m] - o[f"constant_{m}"]
        o["mean_judge_0_5"] = d["jm"][ix].mean(); o["mean_human_0_5"] = d["hm"][ix].mean()
        o["bias_judge_minus_human_0_5"] = (d["jm"][ix] - d["hm"][ix]).mean()
        o["ICC_A1"] = icc_a1(d["jm"][ix], d["hm"][ix])
        o["Spearman"] = spearman(d["jm"][ix], d["hm"][ix]) if np.ptp(d["jm"][ix]) and np.ptp(d["hm"][ix]) else float("nan")
        o["Spearman_within_set_ranks"] = within_set_spearman(d["jm"][ix], d["hm"][ix], d["setid"][ix])
        o["Pearson"] = pearson(d["jm"][ix], d["hm"][ix])
        return o
    return fn


def paired_fn(a, b):
    """b minus a on the same artifacts (e.g. CLI minus cached on old 75)."""
    def fn(ix):
        o = {f"d{m}": b["pa"][m][ix].mean() - a["pa"][m][ix].mean() for m in ("RPS", "CE", "TVD")}
        o["d_mean_judge_0_5"] = b["jm"][ix].mean() - a["jm"][ix].mean()
        return o
    return fn


def ddrps_fn(a, b):
    def fn(ix):
        da = a["pa"]["RPS"][ix].mean() - a["pc"]["RPS"][ix].mean(); db = b["pa"]["RPS"][ix].mean() - b["pc"]["RPS"][ix].mean()
        return {"dRPS_cli_minus_dRPS_mixed": db - da}
    return fn


def verdict(h1, h2, complete):
    if not complete:
        return "INCOMPLETE_BLOCKED"
    if h1 and h2:
        return "PASS — BIAS_INTRINSIC (diagnostic)"
    return "FAIL — HARNESS_SHIFT_FOUND (diagnostic)"


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--requests", default="/tmp/requests_h2_old75_r3.jsonl")
    ap.add_argument("--date", default="12-02-2026"); a = ap.parse_args()
    for p, s in SHA.items():
        assert sha256(p) == s, f"sha256 mismatch for {p}"
    req_ids, req_items = [], []
    if Path(a.requests).exists():
        assert sha256(Path(a.requests)) == REQ_SHA
        for l in open(a.requests):
            r = json.loads(l); req_ids.append(r["id"]); req_items.append(r["item"])
    ratings = load_ratings(); cached = load_cached()
    old_items = sorted(i for i, r in ratings.items() if r["set"] == "old"); new_items = sorted(i for i, r in ratings.items() if r["set"] == "new")
    if not req_ids:
        req_ids = [f"{i}#r{k}" for i in old_items for k in (1, 2, 3)]
    assert sorted(set(i.split("#r")[0] for i in req_ids)) == old_items and len(req_ids) == 225
    res = {"dated": a.date, "status_line": "Diagnostic, not confirmation (DEV_HISTORY_445); no DT; not Lean-checked proofs.",
           "inputs": {str(p.relative_to(ROOT)): s for p, s in SHA.items()} | {"/tmp/requests_h2_old75_r3.jsonl": REQ_SHA},
           "bootstrap": {"draws": DRAWS, "seed": SEED, "unit": "task"}, "n_ratings_total": int(sum(len(r["ratings"]) for r in ratings.values())),
           "judges": {}}
    csv_rows = []
    for j, jname in JUDGES.items():
        ok, missing, failed, attempts, quota = load_cli(EXP / f"results/raw_old75_cli_{j}.jsonl", req_ids)
        for rid in req_ids:
            it, rep = rid.split("#r")
            r = ok.get(rid)
            csv_rows.append({"item": it, "task": ratings[it]["task"], "set": "old", "judge": jname + "_cli", "repeat": int(rep),
                             "score_0to5": r["final_score_0_5"] if r else "", "status": "ok" if r else "missing",
                             "route": r["route"] if r else "", "model": r["model"] if r else "", "effort": r["effort"] if r else "",
                             "harness": r["harness"] if r else "", "parse_method": r["parse_method"] if r else "",
                             "elapsed_seconds": r["elapsed_seconds"] if r else ""})
        n_ok = len(req_ids) - len(missing)
        complete = n_ok >= COMPLETE_MIN
        info = {"label": LABEL[j], "calls_ok": n_ok, "calls_total": len(req_ids), "missing_cells": missing,
                "attempts_total": len(attempts), "failed_attempts": failed,
                "routes_used_for_ok": sorted({r["route"] for r in ok.values()}),
                "models_reported": sorted({str(r.get("model_reported") or r["model"]) for r in ok.values()}),
                "parse_methods": {m: sum(1 for r in ok.values() if r["parse_method"] == m) for m in {r["parse_method"] for r in ok.values()}},
                "non_message_items_total": int(sum(r.get("non_message_items") or 0 for r in ok.values())),
                "elapsed_seconds_median": float(np.median([r["elapsed_seconds"] for r in ok.values()])) if ok else None,
                "quota_reads": [{k: q.get(k) for k in ("route", "ok", "observed_utc", "usage")} for q in quota],
                "complete_gate_ge_214": complete}
        # only artifacts with all 3 CLI repeats can be compared like-for-like; the complete-case set is reported
        cli_scores = {}
        for it in old_items:
            reps = [ok[f"{it}#r{k}"]["final_score_0_5"] for k in (1, 2, 3) if f"{it}#r{k}" in ok]
            if len(reps) == 3:
                cli_scores[it] = reps
        info["old_artifacts_with_3_cli_repeats"] = len(cli_scores)
        cached_old = {it: [cached[(jname, "old", it)][k] for k in (1, 2, 3)] for it in old_items}
        cached_new = {it: [cached[(jname, "new", it)][k] for k in (1, 2, 3)] for it in new_items}
        old_cc = [it for it in old_items if it in cli_scores]
        sets = {"old_cached_api_gateway": (old_items, cached_old), "old_cli": (old_cc, cli_scores),
                "new_cli": (new_items, cached_new),
                "pooled_mixed": (old_items + new_items, cached_old | cached_new),
                "pooled_cli": (old_cc + new_items, cli_scores | cached_new)}
        built = {k: build(items, ratings, sc) for k, (items, sc) in sets.items()}
        info["metrics"] = {}
        for k, d in built.items():
            info["metrics"][k] = summarize(metric_fn(d), d["tasks"]) | {"n_artifacts": len(d["tasks"]), "n_tasks": len(set(d["tasks"])),
                                                                         "n_ratings": int(d["C"].sum())}
        # paired harness shift on the old artifacts with complete CLI repeats
        a_old = build(old_cc, ratings, cached_old); b_old = built["old_cli"]
        info["harness_shift_old_cli_minus_cached"] = summarize(paired_fn(a_old, b_old), b_old["tasks"]) | {"n_artifacts": len(old_cc)}
        mix_cc = build(old_cc + new_items, ratings, cached_old | cached_new)
        info["pooled_dRPS_shift"] = summarize(ddrps_fn(mix_cc, built["pooled_cli"]), built["pooled_cli"]["tasks"])
        bias = info["metrics"]["old_cli"]["bias_judge_minus_human_0_5"]
        d_mixed = info["metrics"]["pooled_mixed"]["dRPS_vs_setaware_constant"]["est"]
        d_cli = info["metrics"]["pooled_cli"]["dRPS_vs_setaware_constant"]["est"]
        info["H1_old_cli_bias_lower95_gt_0"] = bool(bias["lo"] > 0)
        info["H2_abs_dRPS_cli_minus_mixed"] = abs(d_cli - d_mixed)
        info["H2_within_0_02"] = bool(abs(d_cli - d_mixed) <= MARGIN)
        info["beats_setaware_constant_pooled_cli"] = bool(info["metrics"]["pooled_cli"]["dRPS_vs_setaware_constant"]["hi"] < 0
                                                         and info["metrics"]["pooled_cli"]["dCE_vs_setaware_constant"]["est"] <= 0
                                                         and info["metrics"]["pooled_cli"]["dTVD_vs_setaware_constant"]["est"] <= 0)
        res["judges"][j] = info
    complete = all(res["judges"][j]["complete_gate_ge_214"] for j in JUDGES)
    h1 = all(res["judges"][j]["H1_old_cli_bias_lower95_gt_0"] for j in JUDGES)
    h2 = all(res["judges"][j]["H2_within_0_02"] for j in JUDGES)
    res["H1_holds"], res["H2_holds"], res["completeness_gate"] = h1, h2, complete
    res["verdict"] = verdict(h1, h2, complete)
    out = EXP / "results"; out.mkdir(exist_ok=True)
    with open(out / f"h2_old75_cli_scores_{a.date}.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(csv_rows[0])); w.writeheader(); w.writerows(csv_rows)
    json.dump(res, open(out / f"metrics_{a.date}.json", "w"), indent=1, ensure_ascii=False)
    plot(res, out / f"old_bias_and_pooled_drps_{a.date}.png")
    print(json.dumps({"verdict": res["verdict"], "H1": h1, "H2": h2, "complete": complete,
                      **{j: {"ok": res["judges"][j]["calls_ok"], "bias_old_cli": res["judges"][j]["metrics"]["old_cli"]["bias_judge_minus_human_0_5"],
                             "bias_old_cached": res["judges"][j]["metrics"]["old_cached_api_gateway"]["bias_judge_minus_human_0_5"],
                             "dRPS_mixed": res["judges"][j]["metrics"]["pooled_mixed"]["dRPS_vs_setaware_constant"],
                             "dRPS_cli": res["judges"][j]["metrics"]["pooled_cli"]["dRPS_vs_setaware_constant"],
                             "abs_diff": res["judges"][j]["H2_abs_dRPS_cli_minus_mixed"]} for j in JUDGES}}, indent=1))


def plot(res, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    c_cached, c_cli = "#2a78d6", "#eb6834"
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.4))
    for ax, (key_a, key_b, metric, title, ylabel) in zip(axes, [
            ("old_cached_api_gateway", "old_cli", "bias_judge_minus_human_0_5", "Old 75 outputs: mean judge minus human",
             "bias on 0..5 scale (95% task bootstrap)"),
            ("pooled_mixed", "pooled_cli", "dRPS_vs_setaware_constant", "Pooled 175 outputs: RPS minus set-aware constant",
             "dRPS (lower is better)")]):
        for xi, j in enumerate(JUDGES):
            m = res["judges"][j]["metrics"]
            for off, key, col, lab in ((-0.12, key_a, c_cached, "old calls via API / gateway (Exp 25)"),
                                       (0.12, key_b, c_cli, "old calls via CLI harness (Exp 38)")):
                v = m[key][metric]
                ax.errorbar(xi + off, v["est"], yerr=[[v["est"] - v["lo"]], [v["hi"] - v["est"]]], fmt="o", ms=8, color=col,
                            lw=2, capsize=4, label=lab if xi == 0 else None)
        ax.axhline(0, color="#888888", lw=1)
        ax.set_xticks(range(len(JUDGES))); ax.set_xticklabels([LABEL[j] for j in JUDGES])
        ax.set_title(title, fontsize=10); ax.set_ylabel(ylabel); ax.set_xlim(-0.5, len(JUDGES) - 0.5)
        ax.grid(True, alpha=0.3)
    h, lab = axes[0].get_legend_handles_labels()
    fig.legend(h, lab, loc="lower center", ncol=2, fontsize=8, frameon=False)
    fig.suptitle("Exp 38, H2 prompt: diagnostic, not confirmation (no DT; not Lean-checked proofs)", fontsize=10)
    fig.tight_layout(rect=(0, 0.07, 1, 1)); fig.savefig(path, dpi=150); plt.close(fig)


if __name__ == "__main__":
    main()

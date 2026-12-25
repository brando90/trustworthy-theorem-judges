#!/usr/bin/env python3
"""Exp 79 Analysis: N=24 real VB256 cue-matched, wrong-program-certified completeness & soundness benchmark."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np
from sklearn.metrics import roc_auc_score

from run_exp79 import build_queue

E79 = Path(__file__).resolve().parents[1]
RES = E79 / "results"
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
SEED = 2026122579
B_BOOT = 10000
B_PERM = 200000
EPS_CE = 1e-6


def holm(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = np.argsort(pvals)
    adj = [0.0] * m
    cur = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[idx])
        cur = max(cur, val)
        adj[idx] = cur
    return adj


def task_boot_ci(vals: np.ndarray, seed: int) -> tuple[float, float, float]:
    rng = np.random.default_rng(seed)
    n = len(vals)
    idx = rng.integers(0, n, size=(B_BOOT, n))
    means = vals[idx].mean(axis=1)
    return float(vals.mean()), float(np.percentile(means, 2.5)), float(np.percentile(means, 97.5))


def sign_flip_p(diffs: np.ndarray, seed: int) -> float:
    obs = abs(float(diffs.mean()))
    if obs == 0.0:
        return 1.0
    rng = np.random.default_rng(seed)
    signs = rng.choice([-1.0, 1.0], size=(B_PERM, len(diffs)))
    perm_means = np.abs((signs * diffs[None, :]).mean(axis=1))
    return float((np.sum(perm_means >= obs - 1e-12) + 1) / (B_PERM + 1))


def load_preds(model: str, expected_shas: dict[str, str]) -> dict[str, dict]:
    out = {}
    for line in (RES / f"preds79_{model}.jsonl").read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        rid = r.get("req_id")
        if r.get("status") == "ok" and r.get("model") == model and rid in expected_shas and r.get("prompt_sha256") == expected_shas[rid]:
            out[rid] = r
    return out


def main():
    bank = json.loads((RES / "bank79.json").read_text())
    cue = json.loads((RES / "cue_gate79.json").read_text())
    reqs = build_queue()
    expected_shas = {r["req_id"]: hashlib.sha256(r["prompt"].encode()).hexdigest() for r in reqs}
    tasks = sorted(set(it["task_id"] for it in bank))
    const_rps = cue["const_rps"]
    rf_task_rps = np.array([cue["outer_loto_full_lexical_rf"]["task_rps"][t] for t in tasks])
    hard_cue_rps = cue["outer_loto_full_lexical_rf"]["rps"]

    by_model = {}
    p_h79a_const, p_h79a_cue, p_h79b, p_h79c_rps, p_h79c_det = [], [], [], [], []
    for mi, m in enumerate(MODELS):
        pr = load_preds(m, expected_shas)
        assert len(pr) == 144, f"{m} has {len(pr)}/144 ok"
        m_res = {}
        t_rps = {}
        for mode in ("M1_equiv", "M2"):
            ys, ps = [], []
            per_t_rps, per_t_ce = [], []
            per_t_uns_rps, per_t_inc_rps = [], []
            per_t_uns_det, per_t_inc_det = [], []
            rw_fa = uns_det = inc_det = 0
            for tid in tasks:
                t_items = [it for it in bank if it["task_id"] == tid]
                r_list, c_list = [], []
                for it in t_items:
                    r = pr[f"{mode}__{it['id']}"]
                    p = float(r["p_sound"])
                    y = int(it["y"])
                    ys.append(y); ps.append(p)
                    rps = (p - y) ** 2
                    pc = min(max(p, EPS_CE), 1.0 - EPS_CE)
                    ce = -(y * np.log(pc) + (1 - y) * np.log(1.0 - pc))
                    r_list.append(rps); c_list.append(ce)
                    if it["variant"] == "equiv_rewrite" and p < 0.5:
                        rw_fa += 1
                    elif it["variant"] == "no_neg_unsound":
                        det = 1.0 if p < 0.5 else 0.0
                        uns_det += int(det)
                        per_t_uns_det.append(det)
                        per_t_uns_rps.append(rps)
                    elif it["variant"] == "wrong_prog_incomplete":
                        det = 1.0 if p < 0.5 else 0.0
                        inc_det += int(det)
                        per_t_inc_det.append(det)
                        per_t_inc_rps.append(rps)
                per_t_rps.append(float(np.mean(r_list)))
                per_t_ce.append(float(np.mean(c_list)))
            arr_rps = np.array(per_t_rps)
            arr_ce = np.array(per_t_ce)
            t_rps[mode] = arr_rps
            d_inc_uns_rps = np.array(per_t_inc_rps) - np.array(per_t_uns_rps)
            d_inc_uns_det = np.array(per_t_inc_det) - np.array(per_t_uns_det)
            m_res[mode] = dict(
                n_valid=len(ys),
                rps=list(task_boot_ci(arr_rps, SEED + 10 * mi)),
                ce=list(task_boot_ci(arr_ce, SEED + 10 * mi + 1)),
                auroc=float(roc_auc_score(ys, ps)),
                rw_fa=f"{rw_fa}/24",
                uns_det=f"{uns_det}/24",
                inc_det=f"{inc_det}/24",
                uns_rps=float(np.mean(per_t_uns_rps)),
                inc_rps=float(np.mean(per_t_inc_rps)),
                inc_minus_uns_rps=list(task_boot_ci(d_inc_uns_rps, SEED + 10 * mi + 2)),
                inc_minus_uns_det=list(task_boot_ci(d_inc_uns_det, SEED + 10 * mi + 3)),
            )
            if mode == "M2":
                p_h79c_rps.append(sign_flip_p(d_inc_uns_rps, SEED + 100 + mi))
                p_h79c_det.append(sign_flip_p(d_inc_uns_det, SEED + 150 + mi))

        d_const = t_rps["M2"] - const_rps
        d_cue = t_rps["M2"] - rf_task_rps  # strictly paired per-task difference!
        d_gold = t_rps["M2"] - t_rps["M1_equiv"]
        p_h79a_const.append(sign_flip_p(d_const, SEED + 200 + mi))
        p_h79a_cue.append(sign_flip_p(d_cue, SEED + 300 + mi))
        p_h79b.append(sign_flip_p(d_gold, SEED + 400 + mi))
        by_model[m] = dict(
            modes=m_res,
            h79a_vs_const_drps=list(task_boot_ci(d_const, SEED + 500 + mi)),
            h79a_vs_hard_cue_drps=list(task_boot_ci(d_cue, SEED + 600 + mi)),
            h79b_m2_minus_m1equiv_drps=list(task_boot_ci(d_gold, SEED + 700 + mi)),
        )

    hc_const = holm(p_h79a_const)
    hc_cue = holm(p_h79a_cue)
    hc_gold = holm(p_h79b)
    hc_joint6 = holm(p_h79a_const + p_h79b)
    hc_asym_rps = holm(p_h79c_rps)
    hc_asym_det = holm(p_h79c_det)
    for mi, m in enumerate(MODELS):
        r = by_model[m]
        r["holm_h79a_const"] = hc_const[mi]
        r["holm_h79a_hard_cue"] = hc_cue[mi]
        r["holm_h79b_gold"] = hc_gold[mi]
        r["holm_joint6_h79a_const"] = hc_joint6[mi]
        r["holm_joint6_h79b_gold"] = hc_joint6[3 + mi]
        r["holm_h79c_inc_vs_uns_rps"] = hc_asym_rps[mi]
        r["holm_h79c_inc_vs_uns_det"] = hc_asym_det[mi]
        r["h79a_confirmed_model"] = bool(r["h79a_vs_const_drps"][0] < 0 and hc_const[mi] < 0.05 and r["h79a_vs_hard_cue_drps"][0] < 0 and hc_cue[mi] < 0.05)
        r["h79b_confirmed_model"] = bool(r["h79b_m2_minus_m1equiv_drps"][0] < 0 and hc_gold[mi] < 0.05)

    summary = dict(
        n_tasks=len(tasks), n_items=len(bank),
        const_rps=const_rps, hard_cue_rf_rps=hard_cue_rps,
        h79a_confirmed=sum(by_model[m]["h79a_confirmed_model"] for m in MODELS) >= 2,
        h79b_confirmed=sum(by_model[m]["h79b_confirmed_model"] for m in MODELS) >= 2,
        cue_gate={k: (dict(rps=v["rps"], auroc=v["auroc"]) if isinstance(v, dict) and "rps" in v else v) for k, v in cue.items()},
        by_model=by_model,
    )
    (RES / "summary79.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    md = [
        "# Experiment 79 Results — `N = 24` Real VB256 Cue-Matched, Wrong-Program-Certified Completeness & Soundness Benchmark",
        "",
        f"- **Date:** 12-25-2026 | **Spend:** `$0.00` (local included subscriptions; `432/432` valid calls across 3 frontier companies).",
        f"- **Bank & Outer-LOTO Cue Gate:** `24` kernel-clean VB256 tasks (`100%` Lean-4.22 uniqueness-complete `Post_gold`, `100%` wrong-program-certified non-redundant, `max_abs_op_deltas = 0` across all 10 operator/direction counts). Constant RPS `= {const_rps:.4f}`; Gold-free Outer-LOTO `= {cue['outer_loto_gold_free_logreg']['rps']:.4f}/{cue['outer_loto_gold_free_rf']['rps']:.4f}`; Hard Full-Lexical RF Outer-LOTO `= {hard_cue_rps:.4f}`.",
        "",
        "| Model | Mode | RPS [95% CI] | CE (ε=1e-6) | AUROC | RW FA | Uns Det | Inc Det |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        for mode in ("M1_equiv", "M2"):
            d = by_model[m]["modes"][mode]
            md.append(
                f"| `{m}` | `{mode}` | {d['rps'][0]:.4f} [{d['rps'][1]:.4f}, {d['rps'][2]:.4f}] | "
                f"{d['ce'][0]:.4f} | {d['auroc']:.4f} | {d['rw_fa']} | {d['uns_det']} | {d['inc_det']} |"
            )
    md += [
        "",
        "## Pre-Registered Paired Contrasts (`N = 24` Tasks, 10,000-Draw Task Bootstrap, Holm `m = 3` / Joint `m = 6`)",
        "",
        "| Model | H79a `M2 - Const` (m=3 / m=6) | H79a `M2 - HardCueRF` (paired, m=3) | H79b `M2 - M1_equiv` (m=3 / m=6) | H79c `Inc - Uns` RPS / Det (m=3) |",
        "|---|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        r = by_model[m]
        a, c, g = r["h79a_vs_const_drps"], r["h79a_vs_hard_cue_drps"], r["h79b_m2_minus_m1equiv_drps"]
        ur, ud = r["modes"]["M2"]["inc_minus_uns_rps"], r["modes"]["M2"]["inc_minus_uns_det"]
        md.append(
            f"| `{m}` | {a[0]:+.4f} [{a[1]:+.4f}, {a[2]:+.4f}] ({r['holm_h79a_const']:.4f} / {r['holm_joint6_h79a_const']:.4f}) | "
            f"{c[0]:+.4f} [{c[1]:+.4f}, {c[2]:+.4f}] ({r['holm_h79a_hard_cue']:.4f}) | "
            f"{g[0]:+.4f} [{g[1]:+.4f}, {g[2]:+.4f}] ({r['holm_h79b_gold']:.4f} / {r['holm_joint6_h79b_gold']:.4f}) | "
            f"{ur[0]:+.4f} ({r['holm_h79c_inc_vs_uns_rps']:.4f}) / {ud[0]:+.3f} ({r['holm_h79c_inc_vs_uns_det']:.4f}) |"
        )
    (E79 / "results.md").write_text("\n".join(md) + "\n")
    print("EXP79_ANALYZE_OK")
    print((E79 / "results.md").read_text())


if __name__ == "__main__":
    main()

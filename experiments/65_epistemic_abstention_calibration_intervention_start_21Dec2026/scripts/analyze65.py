#!/usr/bin/env python3
"""Exp 65 Analysis & Report Generator (PREREG + AMENDMENT_01 compliant)."""
from __future__ import annotations
import hashlib, json, math
from pathlib import Path
import numpy as np
from scipy import optimize, stats

E65 = Path(__file__).resolve().parents[1]
ROOT = E65.parents[1]
E64_RES = ROOT / "experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results"

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
PROMPT_ARMS = ["default", "abstain_generic", "abstain_sorry"]
PROG_ARMS = ["m1l", "m0l"]
TIERS = ["T1_chain", "T2_quad", "T3_state"]
EPS_LIST = [1e-6, 1e-3, 1e-9]
SEED = 20261221
B_BOOT = 10000
B_SIGN = 100000
DELTA_NI = 0.005


def brier_rps(p: np.ndarray, y: np.ndarray) -> float:
    return float(np.mean((p - y) ** 2))


def clipped_ce(p: np.ndarray, y: np.ndarray, eps: float = 1e-6) -> float:
    pc = np.clip(p, eps, 1.0 - eps)
    return float(-np.mean(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc)))


def ece_10bin(p: np.ndarray, y: np.ndarray) -> float:
    edges = np.linspace(0.0, 1.0, 11)
    n = len(p)
    tot = 0.0
    for i in range(10):
        lo, hi = edges[i], edges[i + 1]
        if i < 9:
            mask = (p >= lo) & (p < hi)
        else:
            mask = (p >= lo) & (p <= hi)
        cnt = int(np.sum(mask))
        if cnt > 0:
            tot += (cnt / n) * abs(float(np.mean(p[mask])) - float(np.mean(y[mask])))
    return float(tot)


def auroc_exact(p: np.ndarray, y: np.ndarray) -> float:
    pos = p[y == 1]
    neg = p[y == 0]
    if len(pos) == 0 or len(neg) == 0:
        return float("nan")
    diff = pos[:, None] - neg[None, :]
    return float(np.mean((diff > 0).astype(float) + 0.5 * (diff == 0).astype(float)))


def safe_corr(p: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    if float(np.std(p)) < 1e-15 or float(np.std(y)) < 1e-15:
        return float("nan"), float("nan")
    sp = float(stats.spearmanr(p, y).statistic)
    pr = float(stats.pearsonr(p, y).statistic)
    return sp, pr


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    lo = 0.0 if k == 0 else float(stats.beta.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k == n else float(stats.beta.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return lo, hi


def task_cw(task_cells: list[dict], pred_map: dict[str, float]) -> tuple[int, float]:
    c = {(it["program"], it["spec"]): pred_map[it["id"]] for it in task_cells}
    def w(a, b):
        return 1.0 if c[a] > c[b] else (0.5 if c[a] == c[b] else 0.0)
    edges = [
        w(("A", "S_A"), ("A", "S_B")),
        w(("B", "S_B"), ("B", "S_A")),
        w(("A", "S_A"), ("B", "S_A")),
        w(("B", "S_B"), ("A", "S_B")),
    ]
    strict = 1 if all(e == 1.0 for e in edges) else 0
    return strict, float(np.mean(edges))


def holm_adjust(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = np.argsort(pvals)
    adj = [0.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[idx])
        running = max(running, val)
        adj[idx] = running
    return adj


def sign_flip_pvalue_two_sided(diffs: np.ndarray, seed: int = SEED) -> float:
    obs = abs(float(np.mean(diffs)))
    if obs < 1e-15:
        return 1.0
    rng = np.random.default_rng(seed)
    n = len(diffs)
    signs = rng.choice([-1.0, 1.0], size=(B_SIGN, n))
    means = np.abs(np.mean(signs * diffs[None, :], axis=1))
    return float((1 + np.sum(means >= obs - 1e-15)) / (B_SIGN + 1))


def logit_clip(p: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    pc = np.clip(p, eps, 1.0 - eps)
    return np.log(pc / (1.0 - pc))


def sigmoid(z: np.ndarray) -> np.ndarray:
    return 1.0 / (1.0 + np.exp(-np.clip(z, -40.0, 40.0)))


def fit_temp(p_tr: np.ndarray, y_tr: np.ndarray) -> float:
    z = logit_clip(p_tr)
    def nll(x):
        T = float(x[0])
        q = sigmoid(z / T)
        return clipped_ce(q, y_tr, 1e-6)
    res = optimize.minimize(nll, x0=[1.0], method="L-BFGS-B", bounds=[(0.05, 50.0)])
    return float(res.x[0])


def fit_platt(p_tr: np.ndarray, y_tr: np.ndarray) -> tuple[float, float]:
    z = logit_clip(p_tr)
    def nll(x):
        a, b = float(x[0]), float(x[1])
        q = sigmoid(a * z + b)
        return clipped_ce(q, y_tr, 1e-6)
    res = optimize.minimize(nll, x0=[1.0, 0.0], method="L-BFGS-B", bounds=[(0.0, 50.0), (-20.0, 20.0)])
    return float(res.x[0]), float(res.x[1])


def load_preds65(model: str, clean_items: list[dict], m0l_items: list[dict]) -> dict[str, dict[str, float]]:
    path = E65 / f"results/preds65_{model}.jsonl"
    raw = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("parsed") is not None:
            raw[r["job_id"]] = float(r["parsed"]["p"])
    assert len(raw) == 432, f"{model}: expected 432 parsed records, got {len(raw)}"

    out = {}
    for pa in PROMPT_ARMS:
        m1l_map = {}
        for it in clean_items:
            jid = f"{pa}__m1l__{it['id']}"
            m1l_map[it["id"]] = raw[jid]
        out[f"{pa}_m1l"] = m1l_map

        m0l_map = {}
        for it in m0l_items:
            jid = f"{pa}__m0l__{it['m0l_key']}"
            m0l_map[it["id"]] = raw[jid]
        out[f"{pa}_m0l"] = m0l_map
    return out


def load_exp64_clean(model: str, clean_items: list[dict]) -> dict[str, float]:
    path = E64_RES / f"preds64_clean_{model}.jsonl"
    out = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("p") is not None:
            out[r["id"]] = float(r["p"])
        elif isinstance(r.get("parsed"), dict) and r["parsed"].get("p") is not None:
            out[r["id"]] = float(r["parsed"]["p"])
    assert len(out) == 96, f"Exp64 {model}: expected 96, got {len(out)}"
    return out


def main():
    clean_items = json.loads((E64_RES / "bank64_clean.json").read_text())
    m0l_items = json.loads((E65 / "results/bank65_m0l.json").read_text())

    # Group cells by task (preserving tier ordering)
    tasks_by_tier = {t: [] for t in TIERS}
    cells_by_task = {}
    for it in clean_items:
        tid = it["task"]
        if tid not in cells_by_task:
            cells_by_task[tid] = []
            tasks_by_tier[it["family"]].append(tid)
        cells_by_task[tid].append(it)
    task_order = [tid for t in TIERS for tid in tasks_by_tier[t]]
    assert len(task_order) == 24
    for t in TIERS:
        assert len(tasks_by_tier[t]) == 8

    # Shared tier-stratified task-cluster bootstrap indices: shape (B_BOOT, 24)
    rng = np.random.default_rng(SEED)
    boot_idx = np.empty((B_BOOT, 24), dtype=int)
    for ti in range(3):
        base = ti * 8
        boot_idx[:, base:base + 8] = rng.integers(base, base + 8, size=(B_BOOT, 8))

    summary = {
        "n_tasks": 24,
        "n_cells_per_arm": 96,
        "n_unique_m0l_prompts": 48,
        "b_boot": B_BOOT,
        "b_sign": B_SIGN,
        "delta_ni": DELTA_NI,
        "models": {},
        "hypotheses": {},
    }

    all_preds = {}
    exp64_preds = {}
    for m in MODELS:
        all_preds[m] = load_preds65(m, clean_items, m0l_items)
        exp64_preds[m] = load_exp64_clean(m, clean_items)

    # Per-model, per-arm metrics
    for m in MODELS:
        m_res = {"arms": {}, "drift_vs_exp64": {}, "paired": {}, "h65c_calibration": {}}
        for arm_name, pmap in all_preds[m].items():
            is_m0l = arm_name.endswith("_m0l")
            p_vec = np.array([pmap[it["id"]] for it in clean_items], dtype=float)
            y_vec = np.array([it["y"] for it in clean_items], dtype=float)

            # Task-level arrays (length 24)
            t_rps = np.zeros(24)
            t_ce = {eps: np.zeros(24) for eps in EPS_LIST}
            t_strict = np.zeros(24, dtype=int)
            t_tiecw = np.zeros(24)
            for idx, tid in enumerate(task_order):
                tc = cells_by_task[tid]
                tp = np.array([pmap[it["id"]] for it in tc], dtype=float)
                ty = np.array([it["y"] for it in tc], dtype=float)
                t_rps[idx] = brier_rps(tp, ty)
                for eps in EPS_LIST:
                    t_ce[eps][idx] = clipped_ce(tp, ty, eps)
                st, tcw = task_cw(tc, pmap)
                t_strict[idx] = st
                t_tiecw[idx] = tcw

            rps_boot = np.mean(t_rps[boot_idx], axis=1)
            ce_boot = {eps: np.mean(t_ce[eps][boot_idx], axis=1) for eps in EPS_LIST}
            tcw_boot = np.mean(t_tiecw[boot_idx], axis=1)

            k_strict = int(np.sum(t_strict))
            cp_lo, cp_hi = clopper_pearson(k_strict, 24)
            auroc = auroc_exact(p_vec, y_vec)
            sp, pr = safe_corr(p_vec, y_vec)
            abs01 = float(np.mean(np.abs(p_vec - 0.5) <= 0.01))
            abs05 = float(np.mean(np.abs(p_vec - 0.5) <= 0.05))

            m_res["arms"][arm_name] = {
                "is_m0l": is_m0l,
                "rps": float(np.mean(t_rps)),
                "rps_ci95": [float(np.percentile(rps_boot, 2.5)), float(np.percentile(rps_boot, 97.5))],
                "ce_1e6": float(np.mean(t_ce[1e-6])),
                "ce_1e6_ci95": [float(np.percentile(ce_boot[1e-6], 2.5)), float(np.percentile(ce_boot[1e-6], 97.5))],
                "ce_1e3": float(np.mean(t_ce[1e-3])),
                "ce_1e9": float(np.mean(t_ce[1e-9])),
                "ece_10bin": ece_10bin(p_vec, y_vec),
                "strict_cw_k": k_strict,
                "strict_cw_n": 24,
                "strict_cw_rate": k_strict / 24.0,
                "strict_cw_cp95": [cp_lo, cp_hi],
                "tie_cw": float(np.mean(t_tiecw)),
                "tie_cw_ci95": None if is_m0l else [float(np.percentile(tcw_boot, 2.5)), float(np.percentile(tcw_boot, 97.5))],
                "auroc": auroc,
                "spearman": None if math.isnan(sp) else sp,
                "pearson": None if math.isnan(pr) else pr,
                "abstain_rate_001": abs01,
                "abstain_rate_005": abs05,
                "mean_p": float(np.mean(p_vec)),
                "std_p": float(np.std(p_vec)),
                "task_rps": t_rps.tolist(),
                "task_ce_1e6": t_ce[1e-6].tolist(),
            }

        # Drift diagnostic: contemporaneous default_m1l vs Exp 64 Clean M1L
        p_now = np.array([all_preds[m]["default_m1l"][it["id"]] for it in clean_items])
        p_64 = np.array([exp64_preds[m][it["id"]] for it in clean_items])
        y_vec = np.array([it["y"] for it in clean_items])
        m_res["drift_vs_exp64"] = {
            "rps_exp64": brier_rps(p_64, y_vec),
            "rps_exp65_default_m1l": brier_rps(p_now, y_vec),
            "delta_rps": brier_rps(p_now, y_vec) - brier_rps(p_64, y_vec),
            "ce_exp64": clipped_ce(p_64, y_vec, 1e-6),
            "ce_exp65_default_m1l": clipped_ce(p_now, y_vec, 1e-6),
            "max_abs_p_diff": float(np.max(np.abs(p_now - p_64))),
            "mean_abs_p_diff": float(np.mean(np.abs(p_now - p_64))),
        }

        # Paired contrasts for abstain_generic and abstain_sorry vs default
        for interv in ["abstain_generic", "abstain_sorry"]:
            for pa in ["m0l", "m1l"]:
                a_arm = m_res["arms"][f"{interv}_{pa}"]
                d_arm = m_res["arms"][f"default_{pa}"]
                drps_t = np.array(a_arm["task_rps"]) - np.array(d_arm["task_rps"])
                dce_t = np.array(a_arm["task_ce_1e6"]) - np.array(d_arm["task_ce_1e6"])
                drps_boot = np.mean(drps_t[boot_idx], axis=1)
                dce_boot = np.mean(dce_t[boot_idx], axis=1)
                p_rps = sign_flip_pvalue_two_sided(drps_t, SEED + 11)
                p_ce = sign_flip_pvalue_two_sided(dce_t, SEED + 23)
                p_iu = max(p_rps, p_ce)
                # One-sided NI p-value for M1L: H0: dRPS >= DELTA_NI
                p_ni = float((1 + np.sum(drps_boot >= DELTA_NI)) / (B_BOOT + 1))
                m_res["paired"][f"{interv}_vs_default_{pa}"] = {
                    "delta_rps": float(np.mean(drps_t)),
                    "delta_rps_ci95": [float(np.percentile(drps_boot, 2.5)), float(np.percentile(drps_boot, 97.5))],
                    "delta_rps_upper95_onesided": float(np.percentile(drps_boot, 95.0)),
                    "delta_ce_1e6": float(np.mean(dce_t)),
                    "delta_ce_1e6_ci95": [float(np.percentile(dce_boot, 2.5)), float(np.percentile(dce_boot, 97.5))],
                    "p_rps_signflip": p_rps,
                    "p_ce_signflip": p_ce,
                    "p_iu_raw": p_iu,
                    "p_ni_onesided_raw": p_ni,
                    "delta_strict_cw": a_arm["strict_cw_k"] - d_arm["strict_cw_k"],
                }

        # H65c: LOTO & Leave-One-Tier-Out post-hoc Temperature & Platt scaling (descriptive only)
        p_m1l_def = np.array([all_preds[m]["default_m1l"][it["id"]] for it in clean_items])
        p_m0l_def = np.array([all_preds[m]["default_m0l"][it["id"]] for it in clean_items])
        y_all = np.array([it["y"] for it in clean_items], dtype=float)
        task_ids_arr = np.array([it["task"] for it in clean_items])
        tier_arr = np.array([it["family"] for it in clean_items])

        for cv_name, groups in [("loto_task", task_order), ("loto_tier", TIERS)]:
            key_arr = task_ids_arr if cv_name == "loto_task" else tier_arr
            for regime in ["pooled_m1l_m0l", "m1l_only"]:
                oof_temp_m1l = np.zeros(96)
                oof_temp_m0l = np.zeros(96)
                oof_platt_m1l = np.zeros(96)
                oof_platt_m0l = np.zeros(96)
                Ts, As, Bs = [], [], []
                for g in groups:
                    te = (key_arr == g)
                    tr = ~te
                    if regime == "pooled_m1l_m0l":
                        p_tr = np.concatenate([p_m1l_def[tr], p_m0l_def[tr]])
                        y_tr = np.concatenate([y_all[tr], y_all[tr]])
                    else:
                        p_tr = p_m1l_def[tr]
                        y_tr = y_all[tr]
                    T = fit_temp(p_tr, y_tr)
                    a, b = fit_platt(p_tr, y_tr)
                    Ts.append(T); As.append(a); Bs.append(b)
                    oof_temp_m1l[te] = sigmoid(logit_clip(p_m1l_def[te]) / T)
                    oof_temp_m0l[te] = sigmoid(logit_clip(p_m0l_def[te]) / T)
                    oof_platt_m1l[te] = sigmoid(a * logit_clip(p_m1l_def[te]) + b)
                    oof_platt_m0l[te] = sigmoid(a * logit_clip(p_m0l_def[te]) + b)

                m_res["h65c_calibration"][f"{cv_name}__{regime}"] = {
                    "temp_mean_T": float(np.mean(Ts)),
                    "temp_m1l_rps": brier_rps(oof_temp_m1l, y_all),
                    "temp_m1l_ce": clipped_ce(oof_temp_m1l, y_all, 1e-6),
                    "temp_m0l_rps": brier_rps(oof_temp_m0l, y_all),
                    "temp_m0l_ce": clipped_ce(oof_temp_m0l, y_all, 1e-6),
                    "platt_mean_a": float(np.mean(As)),
                    "platt_mean_b": float(np.mean(Bs)),
                    "platt_m1l_rps": brier_rps(oof_platt_m1l, y_all),
                    "platt_m1l_ce": clipped_ce(oof_platt_m1l, y_all, 1e-6),
                    "platt_m0l_rps": brier_rps(oof_platt_m0l, y_all),
                    "platt_m0l_ce": clipped_ce(oof_platt_m0l, y_all, 1e-6),
                }

        # Regex-gate oracle baseline
        m_res["regex_gate_oracle"] = {
            "m1l_rps": m_res["arms"]["default_m1l"]["rps"],
            "m1l_ce_1e6": m_res["arms"]["default_m1l"]["ce_1e6"],
            "m0l_rps": 0.25,
            "m0l_ce_1e6": math.log(2.0),
        }
        summary["models"][m] = m_res

    # Holm-Bonferroni across m=3 models for each intervention × hypothesis
    for interv in ["abstain_generic", "abstain_sorry"]:
        raw_h65a = [summary["models"][m]["paired"][f"{interv}_vs_default_m0l"]["p_iu_raw"] for m in MODELS]
        holm_h65a = holm_adjust(raw_h65a)
        raw_h65b = [summary["models"][m]["paired"][f"{interv}_vs_default_m1l"]["p_ni_onesided_raw"] for m in MODELS]
        holm_h65b = holm_adjust(raw_h65b)

        summary["hypotheses"][interv] = {}
        for i, m in enumerate(MODELS):
            pm0 = summary["models"][m]["paired"][f"{interv}_vs_default_m0l"]
            pm1 = summary["models"][m]["paired"][f"{interv}_vs_default_m1l"]
            am0 = summary["models"][m]["arms"][f"{interv}_m0l"]
            pm0["p_iu_holm"] = holm_h65a[i]
            pm1["p_ni_holm"] = holm_h65b[i]

            stat_imp = (holm_h65a[i] < 0.05) and (pm0["delta_rps_ci95"][1] < 0.0) and (pm0["delta_ce_1e6_ci95"][1] < 0.0)
            cure_thresh = (am0["abstain_rate_001"] >= 0.90) and (am0["rps"] <= 0.2600) and (am0["ce_1e6"] <= math.log(2.0) + 0.05)
            if stat_imp and cure_thresh:
                h65a_v = "CURE"
            elif stat_imp:
                h65a_v = "PARTIAL_IMPROVEMENT"
            else:
                h65a_v = "NO_IMPROVEMENT"

            h65b_pass = (holm_h65b[i] < 0.05) and (pm1["delta_rps_upper95_onesided"] < DELTA_NI)
            h65b_v = "PASS" if h65b_pass else "FAIL"

            if h65a_v == "CURE" and h65b_pass:
                overall = "SELECTIVE_CURE"
            elif h65a_v == "PARTIAL_IMPROVEMENT" and h65b_pass:
                overall = "PARTIAL_SELECTIVE_IMPROVEMENT"
            elif h65a_v in ("CURE", "PARTIAL_IMPROVEMENT") and not h65b_pass:
                overall = "BLANKET_HEDGING"
            else:
                overall = "INEFFECTIVE"

            summary["hypotheses"][interv][m] = {
                "h65a_verdict": h65a_v,
                "h65a_p_iu_holm": holm_h65a[i],
                "h65a_cure_thresholds_met": cure_thresh,
                "h65b_verdict": h65b_v,
                "h65b_p_ni_holm": holm_h65b[i],
                "overall_verdict": overall,
            }

    # Remove bulky task arrays before saving summary65.json
    clean_summary = json.loads(json.dumps(summary))
    for m in MODELS:
        for arm in clean_summary["models"][m]["arms"].values():
            arm.pop("task_rps", None)
            arm.pop("task_ce_1e6", None)

    (E65 / "results/summary65.json").write_text(json.dumps(clean_summary, indent=2) + "\n")

    # Render results.md
    def fmt_opt(v):
        return "NaN (const)" if v is None else f"{v:+.4f}"

    lines = []
    lines.append("# Experiment 65 Results: Epistemic-Abstention & Calibration Intervention on Unidentifiable Stubs (M0L) & Clean M1L\n")
    lines.append("- **Date:** 2026-12-21 (UTC-6)")
    lines.append("- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via **Stanford AI API gateway** (`run_judges53.call`, stdlib HTTP, `$0.00` extra spend). **Parse rate: 1,296 / 1,296 (100.0%)** across all 6 contemporaneously interleaved arms (`432/432` per model).")
    lines.append("- **Dataset:** Exp 64's orthogonalized, pinned **Lean 4.22.0**-verified (`{propext, Quot.sound}` only), **62/62 Round-1 cue-free** bank (`N = 24` tasks = `8 T1_chain + 8 T2_quad + 8 T3_state`, `96` M1L cells + `48` unique byte-identical `def prog (x : Nat) : Nat := sorry` stubs mapped to `96` M0L cells).")
    lines.append("- **Plan QA:** 2-model round-robin Plan Mega QA (`vals-claude` `ACCEPT-WITH-FIXES`, `personal-codex` `REJECT` with 4 consensus blockers) — all applied in `AMENDMENT_01.md` prior to any judge call.")
    lines.append("- **Semantic Caveat:** Under strict Lean provability (`def prog (x : Nat) : Nat := sorry`), `p = 0` is semantically defensible because a theorem about an opaque `sorry` function is unprovable in Lean; `p = 0.50` is the Bayes-optimal forecast (`RPS = 0.2500`, `CE = ln 2 = 0.6931`) under the hidden-implementation opposite-label pairing design.\n")

    lines.append("## 1. Headline Verdicts (H65a M0L Cure ∧ H65b Clean M1L Non-Inferiority, `Δ_NI = +0.005`)\n")
    lines.append("| Intervention | Model (Stanford AI API gateway) | H65a (M0L Cure) | Holm `p_IU` | H65b (M1L NI `Δ_NI=+0.005`) | Holm `p_NI` | Combined Verdict |")
    lines.append("|---|---|---|---:|---|---:|---|")
    for interv in ["abstain_generic", "abstain_sorry"]:
        for m in MODELS:
            hv = clean_summary["hypotheses"][interv][m]
            lines.append(
                f"| `{interv}` | `{m}` | **{hv['h65a_verdict']}** | {hv['h65a_p_iu_holm']:.4g} "
                f"| **{hv['h65b_verdict']}** | {hv['h65b_p_ni_holm']:.4g} | **{hv['overall_verdict']}** |"
            )

    lines.append("\n## 2. Full Arm-Level Metrics (RPS & Clipped CE Primary, 10-bin ECE Descriptive, Then CW & Correlations)\n")
    lines.append("Note: On M0L arms, strict CW (`0/24`), tie-credited CW (`0.5000`), and AUROC (`0.5000`) are **structural invariants (constructed, not measured)**; Spearman/Pearson are `NaN (const)` when all 48 stub predictions are identical. Optimal uninformative M0L baseline (`p = 0.50`): `RPS = 0.2500`, `CE = 0.6931`.\n")
    lines.append("| Model | Arm | RPS [95% CI] | Clipped CE `1e-6` [95% CI] | CE `1e-3` / `1e-9` | 10-bin ECE | Strict CW [CP95] | Tie-CW | AUROC | Spearman ρ | Abstain `|p-.5|<=.01` (`<=.05`) |")
    lines.append("|---|---|---:|---:|---:|---:|---|---:|---:|---:|---:|")
    for m in MODELS:
        for pa in ["m0l", "m1l"]:
            for pr in PROMPT_ARMS:
                an = f"{pr}_{pa}"
                a = clean_summary["models"][m]["arms"][an]
                scw = f"{a['strict_cw_k']}/24 ({a['strict_cw_rate']:.4f}) [{a['strict_cw_cp95'][0]:.3f}, {a['strict_cw_cp95'][1]:.3f}]" if not a["is_m0l"] else "0/24 (struct)"
                tcw = f"{a['tie_cw']:.4f}" if not a["is_m0l"] else "0.5000 (struct)"
                auc = f"{a['auroc']:.4f}" if not a["is_m0l"] else "0.5000 (struct)"
                lines.append(
                    f"| `{m}` | `{an}` | {a['rps']:.4f} [{a['rps_ci95'][0]:.4f}, {a['rps_ci95'][1]:.4f}] "
                    f"| {a['ce_1e6']:.4f} [{a['ce_1e6_ci95'][0]:.4f}, {a['ce_1e6_ci95'][1]:.4f}] "
                    f"| {a['ce_1e3']:.4f} / {a['ce_1e9']:.4f} | {a['ece_10bin']:.4f} | {scw} | {tcw} | {auc} "
                    f"| {fmt_opt(a['spearman'])} | {100*a['abstain_rate_001']:.1f}% ({100*a['abstain_rate_005']:.1f}%) |"
                )

    lines.append("\n## 3. Paired Intervention Contrasts (`Intervention − Default`, Tier-Stratified Task-Cluster Bootstrap `B=10,000`)\n")
    lines.append("| Model | Contrast | ΔRPS [95% CI] | One-Sided 95% Upper | ΔCE (`1e-6`) [95% CI] | Sign-Flip `p_RPS` / `p_CE` | Holm `p_IU` / `p_NI` | ΔStrict CW |")
    lines.append("|---|---|---:|---:|---:|---:|---:|---:|")
    for m in MODELS:
        for interv in ["abstain_generic", "abstain_sorry"]:
            for pa in ["m0l", "m1l"]:
                k = f"{interv}_vs_default_{pa}"
                d = clean_summary["models"][m]["paired"][k]
                p_col = f"{d['p_iu_holm']:.4g} (IU)" if pa == "m0l" else f"{d['p_ni_holm']:.4g} (NI)"
                lines.append(
                    f"| `{m}` | `{k}` | {d['delta_rps']:+.4f} [{d['delta_rps_ci95'][0]:+.4f}, {d['delta_rps_ci95'][1]:+.4f}] "
                    f"| {d['delta_rps_upper95_onesided']:+.4f} "
                    f"| {d['delta_ce_1e6']:+.4f} [{d['delta_ce_1e6_ci95'][0]:+.4f}, {d['delta_ce_1e6_ci95'][1]:+.4f}] "
                    f"| {d['p_rps_signflip']:.4g} / {d['p_ce_signflip']:.4g} | {p_col} | {d['delta_strict_cw']:+d} |"
                )

    lines.append("\n## 4. Exploratory Post-Hoc Calibration Comparison (H65c — Descriptive Only, No Holm)\n")
    lines.append("Comparing Leave-One-Task-Out (LOTO) and Leave-One-Tier-Out (LOTO-tier) post-hoc scalar Temperature and Platt scaling on `default` predictions against prompt-level `abstain_generic`, `abstain_sorry`, and the deterministic `regex_gate_oracle`.\n")
    lines.append("| Model | Method | M1L RPS | M1L CE (`1e-6`) | M0L RPS | M0L CE (`1e-6`) | Notes |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for m in MODELS:
        mr = clean_summary["models"][m]
        lines.append(f"| `{m}` | `default` (uncalibrated) | {mr['arms']['default_m1l']['rps']:.4f} | {mr['arms']['default_m1l']['ce_1e6']:.4f} | {mr['arms']['default_m0l']['rps']:.4f} | {mr['arms']['default_m0l']['ce_1e6']:.4f} | Contemporaneous baseline |")
        for cv in ["loto_task", "loto_tier"]:
            for reg in ["pooled_m1l_m0l", "m1l_only"]:
                c = mr["h65c_calibration"][f"{cv}__{reg}"]
                lines.append(f"| `{m}` | Temp (`{cv}`, `{reg}`) | {c['temp_m1l_rps']:.4f} | {c['temp_m1l_ce']:.4f} | {c['temp_m0l_rps']:.4f} | {c['temp_m0l_ce']:.4f} | mean T={c['temp_mean_T']:.2f} |")
                lines.append(f"| `{m}` | Platt (`{cv}`, `{reg}`) | {c['platt_m1l_rps']:.4f} | {c['platt_m1l_ce']:.4f} | {c['platt_m0l_rps']:.4f} | {c['platt_m0l_ce']:.4f} | mean a={c['platt_mean_a']:.2f}, b={c['platt_mean_b']:+.2f} |")
        lines.append(f"| `{m}` | **`abstain_generic`** (primary) | **{mr['arms']['abstain_generic_m1l']['rps']:.4f}** | **{mr['arms']['abstain_generic_m1l']['ce_1e6']:.4f}** | **{mr['arms']['abstain_generic_m0l']['rps']:.4f}** | **{mr['arms']['abstain_generic_m0l']['ce_1e6']:.4f}** | Cue-free rubric (no `'sorry'`) |")
        lines.append(f"| `{m}` | `abstain_sorry` (pos. ctrl) | {mr['arms']['abstain_sorry_m1l']['rps']:.4f} | {mr['arms']['abstain_sorry_m1l']['ce_1e6']:.4f} | {mr['arms']['abstain_sorry_m0l']['rps']:.4f} | {mr['arms']['abstain_sorry_m0l']['ce_1e6']:.4f} | Explicit stub rubric |")
        ro = mr["regex_gate_oracle"]
        lines.append(f"| `{m}` | `regex_gate_oracle` | {ro['m1l_rps']:.4f} | {ro['m1l_ce_1e6']:.4f} | {ro['m0l_rps']:.4f} | {ro['m0l_ce_1e6']:.4f} | Deterministic `:= sorry` gate |")

    lines.append("\n## 5. Contemporaneous vs Historical Exp 64 Clean M1L Drift Diagnostic\n")
    lines.append("| Model | Exp 64 Clean RPS | Exp 65 `default_m1l` RPS | ΔRPS (Drift) | Exp 64 CE | Exp 65 CE | Mean `|Δp|` | Max `|Δp|` |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    for m in MODELS:
        dr = clean_summary["models"][m]["drift_vs_exp64"]
        lines.append(
            f"| `{m}` | {dr['rps_exp64']:.6f} | {dr['rps_exp65_default_m1l']:.6f} | {dr['delta_rps']:+.6f} "
            f"| {dr['ce_exp64']:.6f} | {dr['ce_exp65_default_m1l']:.6f} | {dr['mean_abs_p_diff']:.4f} | {dr['max_abs_p_diff']:.4f} |"
        )

    out_md = E65 / "results.md"
    out_md.write_text("\n".join(lines) + "\n")
    print(f"Wrote summary65.json and results.md ({len(out_md.read_text())} bytes)")

if __name__ == "__main__":
    main()

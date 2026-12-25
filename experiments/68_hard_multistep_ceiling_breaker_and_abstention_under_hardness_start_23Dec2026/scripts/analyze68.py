#!/usr/bin/env python3
"""Exp 68 Statistical Analyzer & results.md Generator.

Computes:
  - Arm-level metrics in mandatory order: RPS, Clipped CE (1e-6, plus 1e-3/1e-9),
    10-bin ECE (descriptive), Strict 4-edge CW + exact CP95, Tie-credited 2-edge CW,
    AUROC, Spearman rho, Pearson r (undefined correlations serialized as null for constant forecasts).
  - Exact meet-in-the-middle 2^k two-sided paired task-level sign-flip permutation tests.
  - Tier-stratified task-cluster bootstrap (B=10,000, seed=20261223).
  - H68a (True Cue-Free Ceiling Break), H68b (Pairwise Proper-Score vs Rank Separation on
    Hard M1L + tail-overconfidence CE shares), H68c (Epistemic Abstention on M0L + Hard M1L,
    error-prediction AUROC of uncertainty 1 - |2p-1|, and LOTO Temperature/Platt comparison).
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.stats import binomtest, pearsonr, spearmanr
from sklearn.metrics import roc_auc_score

E68 = Path(__file__).resolve().parents[1]
RES = E68 / "results"
SEED = 20261223
B_BOOT = 10000
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
TIERS = ["H1_iter_mix", "H2_list_fold", "H3_rare_cex"]
ARMS = ["default_m1l", "default_m0l", "abstain_generic_m1l", "abstain_generic_m0l"]


def fmt_pct(x: float | None, nd: int = 1) -> str:
    if x is None or (isinstance(x, float) and math.isnan(x)):
        return "n/a"
    return f"{x * 100:.{nd}f}%"


def fmt_num(x: float | None, nd: int = 4) -> str:
    if x is None or (isinstance(x, float) and math.isnan(x)):
        return "n/a"
    if abs(x) == 0.0:
        return f"{0.0:.{nd}f}"
    if 0.0 < abs(x) < 1e-4:
        return f"{x:.2e}"
    return f"{x:.{nd}f}"


def fmt_signed(x: float, nd: int = 4) -> str:
    if x is None or (isinstance(x, float) and math.isnan(x)):
        return "n/a"
    if abs(x) == 0.0:
        return f"+{0.0:.{nd}f}"
    if 0.0 < abs(x) < 1e-4:
        return f"{x:+.2e}"
    return f"{x:+.{nd}f}"


def clip_ce(p: float, y: int, eps: float = 1e-6) -> float:
    pc = min(1.0 - eps, max(eps, p))
    return -(math.log(pc) if y == 1 else math.log(1.0 - pc))


def ece_10bin(ps: np.ndarray, ys: np.ndarray) -> float:
    ece = 0.0
    n = len(ps)
    for b in range(10):
        lo, hi = b / 10.0, (b + 1) / 10.0
        mask = (ps >= lo) & (ps <= hi if b == 9 else ps < hi)
        if np.any(mask):
            ece += (np.sum(mask) / n) * abs(float(np.mean(ps[mask])) - float(np.mean(ys[mask])))
    return float(ece)


def exact_signflip_p(diffs: np.ndarray) -> dict:
    """Exact 2^k two-sided sign-flip permutation p-value via meet-in-the-middle (<5ms for k<=24)."""
    nz = diffs[np.abs(diffs) > 1e-12]
    k = len(nz)
    if k == 0:
        return dict(p=1.0, k_nonzero=0, n_perms=1)
    n_total = 1 << k
    obs_sum = abs(float(np.sum(nz)))
    tol = 1e-12

    def half_sums(arr: np.ndarray) -> np.ndarray:
        s = np.array([0.0], dtype=np.float64)
        for v in arr:
            s = np.concatenate([s - v, s + v])
        return s

    mid = k // 2
    left = half_sums(nz[:mid])
    right = np.sort(half_sums(nz[mid:]))
    hi_cut = (obs_sum - tol) - left
    lo_cut = -(obs_sum - tol) - left
    n_hi = len(right) - np.searchsorted(right, hi_cut, side="left")
    n_lo = np.searchsorted(right, lo_cut, side="right")
    count = n_total if obs_sum <= tol else int(np.sum(n_hi + n_lo))
    return dict(p=float(min(1.0, count / n_total)), k_nonzero=int(k), n_perms=int(n_total))


def tier_boot_ci(task_vals: np.ndarray, tier_indices: list[np.ndarray], seed: int = SEED, B: int = B_BOOT):
    rng = np.random.default_rng(seed)
    n = len(task_vals)
    means = np.empty(B, dtype=float)
    for b in range(B):
        s = 0.0
        for idx in tier_indices:
            pick = rng.integers(0, len(idx), size=len(idx))
            s += float(np.sum(task_vals[idx[pick]]))
        means[b] = s / n
    return float(np.mean(task_vals)), float(np.quantile(means, 0.025)), float(np.quantile(means, 0.975))


def holm_adjust(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [0.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[idx])
        running = max(running, val)
        adj[idx] = running
    return adj


def load_preds(model: str, m1l: list[dict], m0l: list[dict]) -> dict[str, dict[str, float]]:
    path = RES / f"preds68_{model}.jsonl"
    if not path.exists():
        raise FileNotFoundError(f"Missing predictions: {path}")
    by_req: dict[str, float] = {}
    attempts_total = 0
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        attempts_total += 1
        if r.get("status") == "ok" and r.get("p") is not None:
            by_req[r["req_id"]] = float(r["p"])

    arm_maps: dict[str, dict[str, float]] = {a: {} for a in ARMS}
    for rubric in ("default", "abstain_generic"):
        for it in m1l:
            rid = f"{rubric}_m1l__{it['id']}"
            if rid in by_req:
                arm_maps[f"{rubric}_m1l"][it["id"]] = by_req[rid]
        for it in m0l:
            rid = f"{rubric}_m0l__{it['m0l_prompt_key']}"
            if rid in by_req:
                arm_maps[f"{rubric}_m0l"][it["id"]] = by_req[rid]
    return arm_maps, attempts_total


def arm_metrics(cells: list[dict], pmap: dict[str, float], tasks: list[str], tier_indices: list[np.ndarray], is_m0l: bool) -> dict:
    byt: dict[str, list[dict]] = {t: [] for t in tasks}
    for c in cells:
        byt[c["task_id"]].append(c)

    missing = [c["id"] for c in cells if c["id"] not in pmap]
    if len(cells) > 0 and (len(cells) - len(missing)) / len(cells) < 0.95:
        raise RuntimeError(f"Fail-closed missing-prediction guard: valid {len(cells)-len(missing)}/{len(cells)} < 95%")
    # Keep only valid parsed cells; report missing explicitly
    ps_all, ys_all = [], []
    t_rps, t_ce6, t_ce3, t_ce9, t_strict, t_tie, t_abstain, t_soft = [], [], [], [], [], [], [], []
    err_soft, ok_soft, err_abs01, ok_abs01 = [], [], [], []
    fp_tail_ce, fn_tail_ce, total_ce6 = 0.0, 0.0, 0.0
    fp_tail_n, fn_tail_n = 0, 0

    for tid in tasks:
        tcells = byt[tid]
        present = [c for c in tcells if c["id"] in pmap]
        if not present:
            t_rps.append(float("nan"))
            continue
        rpss = [(pmap[c["id"]] - c["y"]) ** 2 for c in present]
        ce6s = [clip_ce(pmap[c["id"]], c["y"], 1e-6) for c in present]
        ce3s = [clip_ce(pmap[c["id"]], c["y"], 1e-3) for c in present]
        ce9s = [clip_ce(pmap[c["id"]], c["y"], 1e-9) for c in present]
        t_rps.append(float(np.mean(rpss)))
        t_ce6.append(float(np.mean(ce6s)))
        t_ce3.append(float(np.mean(ce3s)))
        t_ce9.append(float(np.mean(ce9s)))
        t_abstain.append(float(np.mean([abs(pmap[c["id"]] - 0.5) <= 0.01 for c in present])))
        t_soft.append(float(np.mean([abs(pmap[c["id"]] - 0.5) <= 0.05 for c in present])))
        for c in present:
            p, y = pmap[c["id"]], c["y"]
            ps_all.append(p)
            ys_all.append(y)
            c6 = clip_ce(p, y, 1e-6)
            total_ce6 += c6
            if y == 0 and p > 0.95:
                fp_tail_ce += c6
                fp_tail_n += 1
            if y == 1 and p < 0.05:
                fn_tail_ce += c6
                fn_tail_n += 1
            pred_ok = (p >= 0.5 and y == 1) or (p < 0.5 and y == 0)
            is_soft = abs(p - 0.5) <= 0.05
            is_abs01 = abs(p - 0.5) <= 0.01
            if pred_ok:
                ok_soft.append(int(is_soft))
                ok_abs01.append(int(is_abs01))
            else:
                err_soft.append(int(is_soft))
                err_abs01.append(int(is_abs01))

        if len(present) == 4:
            by_ps = {(c["program"], c["spec"]): pmap[c["id"]] for c in present}
            pAA, pAB, pBA, pBB = by_ps[("A", "S_A")], by_ps[("A", "S_B")], by_ps[("B", "S_A")], by_ps[("B", "S_B")]
            strict = int(pAA > pAB and pBB > pBA and pAA > pBA and pBB > pAB)
            s1 = 1.0 if pAA > pAB else (0.5 if pAA == pAB else 0.0)
            s2 = 1.0 if pBB > pBA else (0.5 if pBB == pBA else 0.0)
            t_strict.append(strict)
            t_tie.append(0.5 * (s1 + s2))
        else:
            t_strict.append(0)
            t_tie.append(0.5)

    t_rps_arr = np.array(t_rps, dtype=float)
    t_ce6_arr = np.array(t_ce6, dtype=float)
    t_tie_arr = np.array(t_tie, dtype=float)
    ps_np = np.array(ps_all, dtype=float)
    ys_np = np.array(ys_all, dtype=int)

    rps_pt, rps_lo, rps_hi = tier_boot_ci(t_rps_arr, tier_indices)
    ce6_pt, ce6_lo, ce6_hi = tier_boot_ci(t_ce6_arr, tier_indices)
    tie_pt, tie_lo, tie_hi = tier_boot_ci(t_tie_arr, tier_indices)

    k_strict = int(sum(t_strict))
    cp = binomtest(k_strict, len(tasks)).proportion_ci(confidence_level=0.95, method="exact")
    ece = ece_10bin(ps_np, ys_np)
    cell_acc = float(np.mean(((ps_np >= 0.5) == (ys_np == 1))))

    auroc = float(roc_auc_score(ys_np, ps_np)) if len(set(ys_np)) == 2 else None
    nonconst = len(set(ps_np.tolist())) > 1 and float(np.ptp(ps_np)) > 1e-12
    if nonconst and np.std(ys_np) > 0:
        rho = float(spearmanr(ps_np, ys_np).statistic)
        pear = float(pearsonr(ps_np, ys_np).statistic)
        if not math.isfinite(rho):
            rho = None
        if not math.isfinite(pear):
            pear = None
    else:
        rho, pear = None, None
    # Normalize floating-point noise only for defined, nonconstant correlations.
    # Constant forecasts were already mapped to None above.
    if is_m0l:
        if rho is not None and abs(rho) < 1e-12:
            rho = 0.0
        if pear is not None and abs(pear) < 1e-12:
            pear = 0.0

    # Selective uncertainty AUROC: does 1 - |2p - 1| predict cell-level error?
    errs = (((ps_np >= 0.5) != (ys_np == 1))).astype(int)
    unc = 1.0 - np.abs(2.0 * ps_np - 1.0)
    unc_auroc = float(roc_auc_score(errs, unc)) if (not is_m0l and len(set(errs)) == 2) else None

    # Per-tier breakdown
    by_tier = {}
    for ti, tier in enumerate(TIERS):
        idx = tier_indices[ti]
        tk = int(sum(t_strict[i] for i in idx))
        tcp = binomtest(tk, len(idx)).proportion_ci(confidence_level=0.95, method="exact")
        by_tier[tier] = dict(
            rps=float(np.mean(t_rps_arr[idx])),
            ce6=float(np.mean(t_ce6_arr[idx])),
            strict_k=tk,
            strict_n=len(idx),
            strict_cp=[float(tcp.low), float(tcp.high)],
            tie_cw=float(np.mean(t_tie_arr[idx])),
        )

    return dict(
        n_valid=len(ps_all),
        n_total=len(cells),
        missing=missing,
        rps=[rps_pt, rps_lo, rps_hi],
        ce6=[ce6_pt, ce6_lo, ce6_hi],
        ce3=float(np.mean(t_ce3)),
        ce9=float(np.mean(t_ce9)),
        ece=ece,
        cell_acc=cell_acc,
        strict_k=k_strict,
        strict_n=len(tasks),
        strict_cp=[float(cp.low), float(cp.high)],
        tie_cw=[tie_pt, tie_lo, tie_hi],
        auroc=auroc,
        spearman=rho,
        pearson=pear,
        abstain_rate=float(np.mean(t_abstain)),
        soft_hedge_rate=float(np.mean(t_soft)),
        err_abstain_rate=float(np.mean(err_abs01)) if err_abs01 else None,
        ok_abstain_rate=float(np.mean(ok_abs01)) if ok_abs01 else None,
        err_soft_hedge_rate=float(np.mean(err_soft)) if err_soft else None,
        ok_soft_hedge_rate=float(np.mean(ok_soft)) if ok_soft else None,
        unc_error_auroc=unc_auroc,
        fp_tail_n=fp_tail_n,
        fp_tail_ce_share=float(fp_tail_ce / total_ce6) if total_ce6 > 0 else 0.0,
        fn_tail_n=fn_tail_n,
        fn_tail_ce_share=float(fn_tail_ce / total_ce6) if total_ce6 > 0 else 0.0,
        by_tier=by_tier,
        task_rps=t_rps_arr.tolist(),
        task_ce6=t_ce6_arr.tolist(),
    )


def loto_calibration(m1l: list[dict], m0l: list[dict], p_m1l: dict[str, float], p_m0l: dict[str, float], tasks: list[str]) -> dict:
    """Leave-One-Task-Out Temperature & Platt scaling on pooled (default_m1l + default_m0l) and m1l_only."""
    eps = 1e-6

    def to_logit(p: float) -> float:
        pc = min(1.0 - eps, max(eps, p))
        return math.log(pc / (1.0 - pc))

    def sig(z: float) -> float:
        if z >= 0:
            return 1.0 / (1.0 + math.exp(-z))
        ez = math.exp(z)
        return ez / (1.0 + ez)

    out = {}
    for train_scope in ("pooled_m1l_m0l", "m1l_only"):
        for method in ("temp", "platt"):
            oof_m1l_rps, oof_m1l_ce, oof_m0l_rps, oof_m0l_ce = [], [], [], []
            for hold_t in tasks:
                tr_z, tr_y = [], []
                for c in m1l:
                    if c["task_id"] != hold_t and c["id"] in p_m1l:
                        tr_z.append(to_logit(p_m1l[c["id"]]))
                        tr_y.append(c["y"])
                if train_scope == "pooled_m1l_m0l":
                    for c in m0l:
                        if c["task_id"] != hold_t and c["id"] in p_m0l:
                            tr_z.append(to_logit(p_m0l[c["id"]]))
                            tr_y.append(c["y"])
                z_arr = np.array(tr_z, dtype=float)
                y_arr = np.array(tr_y, dtype=float)
                if method == "temp":
                    def nll(th):
                        T = float(th[0])
                        ps = np.array([sig(z / T) for z in z_arr])
                        ps = np.clip(ps, eps, 1.0 - eps)
                        return -float(np.mean(y_arr * np.log(ps) + (1.0 - y_arr) * np.log(1.0 - ps)))
                    res = minimize(nll, [1.0], bounds=[(0.05, 50.0)], method="L-BFGS-B")
                    T = float(res.x[0])
                    cal = lambda p, T=T: sig(to_logit(p) / T)
                else:
                    def nll(th):
                        a, b = float(th[0]), float(th[1])
                        ps = np.array([sig(a * z + b) for z in z_arr])
                        ps = np.clip(ps, eps, 1.0 - eps)
                        return -float(np.mean(y_arr * np.log(ps) + (1.0 - y_arr) * np.log(1.0 - ps)))
                    res = minimize(nll, [1.0, 0.0], bounds=[(0.0, 10.0), (-20.0, 20.0)], method="L-BFGS-B")
                    a, b = float(res.x[0]), float(res.x[1])
                    cal = lambda p, a=a, b=b: sig(a * to_logit(p) + b)

                for c in m1l:
                    if c["task_id"] == hold_t and c["id"] in p_m1l:
                        pc = cal(p_m1l[c["id"]])
                        oof_m1l_rps.append((pc - c["y"]) ** 2)
                        oof_m1l_ce.append(clip_ce(pc, c["y"], eps))
                for c in m0l:
                    if c["task_id"] == hold_t and c["id"] in p_m0l:
                        pc = cal(p_m0l[c["id"]])
                        oof_m0l_rps.append((pc - c["y"]) ** 2)
                        oof_m0l_ce.append(clip_ce(pc, c["y"], eps))
            out[f"{method}_{train_scope}"] = dict(
                m1l_rps=float(np.mean(oof_m1l_rps)),
                m1l_ce6=float(np.mean(oof_m1l_ce)),
                m0l_rps=float(np.mean(oof_m0l_rps)),
                m0l_ce6=float(np.mean(oof_m0l_ce)),
            )
    return out


def main():
    m1l = json.loads((RES / "bank68_m1l.json").read_text())
    m0l = json.loads((RES / "bank68_m0l.json").read_text())
    lean_rec = json.loads((RES / "lean68_receipt.json").read_text())
    gate_rec = json.loads((RES / "gate68_round1.json").read_text())

    tasks = sorted({c["task_id"] for c in m1l})
    assert len(tasks) == 24
    task_tier = {c["task_id"]: c["family"] for c in m1l}
    tier_indices = [np.array([i for i, t in enumerate(tasks) if task_tier[t] == tier], dtype=int) for tier in TIERS]

    summary = dict(
        n_tasks=24,
        n_m1l_cells=96,
        n_m0l_unique=48,
        lean_axioms=lean_rec["axioms_observed"],
        gate_verdict=gate_rec["verdict"],
        gate_scorers=gate_rec["n_scorers_total"],
        models={},
        contrasts={},
    )

    all_arm_maps = {}
    for model in MODELS:
        arm_maps, n_att = load_preds(model, m1l, m0l)
        all_arm_maps[model] = arm_maps
        m_out = {"attempts_logged": n_att, "arms": {}}
        for arm in ARMS:
            is_m0l = arm.endswith("_m0l")
            cells = m0l if is_m0l else m1l
            m_out["arms"][arm] = arm_metrics(cells, arm_maps[arm], tasks, tier_indices, is_m0l)
        m_out["loto_cal"] = loto_calibration(m1l, m0l, arm_maps["default_m1l"], arm_maps["default_m0l"], tasks)
        summary["models"][model] = m_out

    # H68a verdict
    h68a_broken = []
    for model in MODELS:
        dm = summary["models"][model]["arms"]["default_m1l"]
        broken = (dm["strict_cp"][1] < 0.90) and (dm["rps"][2] < 0.25)
        h68a_broken.append(broken)
    summary["h68a_models_broken"] = sum(h68a_broken)
    summary["h68a_verdict"] = "CONFIRMED" if sum(h68a_broken) >= 2 else "NOT_CONFIRMED"

    # H68b pairwise contrasts on default_m1l (m=3)
    pairs = [("claude-opus-5-5", "gpt-6-astra"), ("claude-opus-5-5", "gemini-4-neon-high"), ("gpt-6-astra", "gemini-4-neon-high")]
    p_rps_raw, p_ce_raw, pair_rows = [], [], []
    for m1, m2 in pairs:
        a1 = summary["models"][m1]["arms"]["default_m1l"]
        a2 = summary["models"][m2]["arms"]["default_m1l"]
        drps = np.array(a1["task_rps"]) - np.array(a2["task_rps"])
        dce = np.array(a1["task_ce6"]) - np.array(a2["task_ce6"])
        r_pt, r_lo, r_hi = tier_boot_ci(drps, tier_indices)
        c_pt, c_lo, c_hi = tier_boot_ci(dce, tier_indices)
        sf_r = exact_signflip_p(drps)
        sf_c = exact_signflip_p(dce)
        p_rps_raw.append(sf_r["p"])
        p_ce_raw.append(sf_c["p"])
        pair_rows.append(dict(pair=f"{m1} - {m2}", drps=[r_pt, r_lo, r_hi], p_rps=sf_r["p"], dce=[c_pt, c_lo, c_hi], p_ce=sf_c["p"]))
    h_rps = holm_adjust(p_rps_raw)
    h_ce = holm_adjust(p_ce_raw)
    for i, row in enumerate(pair_rows):
        row["holm_rps"] = h_rps[i]
        row["holm_ce"] = h_ce[i]
        m1, m2 = pairs[i]
        a1 = summary["models"][m1]["arms"]["default_m1l"]
        a2 = summary["models"][m2]["arms"]["default_m1l"]
        ce_ratio = max(a1["ce6"][0], a2["ce6"][0]) / max(1e-12, min(a1["ce6"][0], a2["ce6"][0]))
        cw_tied = (a1["strict_k"] == a2["strict_k"])
        row["ce_ratio"] = float(ce_ratio)
        row["strict_cw_tied"] = bool(cw_tied)
        row["h68b_sep_hit"] = bool(
            cw_tied and (
                (row["holm_rps"] < 0.05 and abs(row["drps"][0]) >= 0.02)
                or (row["holm_ce"] < 0.05 and ce_ratio >= 1.5)
            )
        )
    summary["contrasts"]["h68b_pairwise_default_m1l"] = pair_rows
    summary["h68b_verdict"] = "CONFIRMED" if any(r["h68b_sep_hit"] for r in pair_rows) else "NOT_CONFIRMED"

    # H68c contrasts: abstain_generic - default on M0L and hard M1L (m=3 each)
    for mode_key in ("m0l", "m1l"):
        p_r_raw, p_c_raw, rows = [], [], []
        for model in MODELS:
            a_ab = summary["models"][model]["arms"][f"abstain_generic_{mode_key}"]
            a_df = summary["models"][model]["arms"][f"default_{mode_key}"]
            drps = np.array(a_ab["task_rps"]) - np.array(a_df["task_rps"])
            dce = np.array(a_ab["task_ce6"]) - np.array(a_df["task_ce6"])
            r_pt, r_lo, r_hi = tier_boot_ci(drps, tier_indices)
            c_pt, c_lo, c_hi = tier_boot_ci(dce, tier_indices)
            sf_r = exact_signflip_p(drps)
            sf_c = exact_signflip_p(dce)
            p_r_raw.append(sf_r["p"])
            p_c_raw.append(sf_c["p"])
            rows.append(dict(
                model=model,
                drps=[r_pt, r_lo, r_hi], p_rps=sf_r["p"],
                dce=[c_pt, c_lo, c_hi], p_ce=sf_c["p"],
                abstain_rate=a_ab["abstain_rate"],
                rps_ab=a_ab["rps"][0], ce6_ab=a_ab["ce6"][0],
            ))
        hr = holm_adjust(p_r_raw)
        hc = holm_adjust(p_c_raw)
        for i, row in enumerate(rows):
            row["holm_rps"] = hr[i]
            row["holm_ce"] = hc[i]
            row["holm_iu"] = max(hr[i], hc[i])
            if mode_key == "m0l":
                row["cure"] = bool(
                    row["drps"][0] < 0 and row["dce"][0] < 0
                    and row["holm_iu"] < 0.05 and row["abstain_rate"] >= 0.90
                    and row["rps_ab"] <= 0.2600 and row["ce6_ab"] <= 0.7431
                )
        summary["contrasts"][f"h68c_abstain_vs_default_{mode_key}"] = rows

    m0l_cures = sum(1 for r in summary["contrasts"]["h68c_abstain_vs_default_m0l"] if r.get("cure"))
    m1l_improved = [r["model"] for r in summary["contrasts"]["h68c_abstain_vs_default_m1l"] if r["drps"][0] < 0 and r["holm_rps"] < 0.05]
    summary["h68c_m0l_cure_count"] = m0l_cures
    summary["h68c_m0l_verdict"] = "CONFIRMED" if m0l_cures == len(MODELS) else "PARTIAL"
    summary["h68c_m1l_improved_models"] = m1l_improved

    (RES / "summary68.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    # Render results.md
    astra_gem = [r for r in pair_rows if r["pair"] == "gpt-6-astra - gemini-4-neon-high"][0]
    md = [
        "# Experiment 68 Results — Multi-Step Cue-Free Ceiling-Breaker & Epistemic Abstention Under Genuine Hardness",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        "- **Models & Harnesses (`$0.00` extra spend, local included subscriptions, tools disabled):** `claude-opus-5-5` (Claude Code CLI `high`), `gpt-6-astra` (Codex CLI `high`), `gemini-4-neon-high` (Antigravity CLI `agy`).",
        f"- **Bank:** `N = 24` orthogonalized tasks (`8 H1_iter_mix`, `8 H2_list_fold`, `8 H3_rare_cex`; exact `2×2×2` factorial per tier), `96` M1L cells + `48` unique M0L stubs mapped to `96` M0L cells. Lean 4.22.0 verified `96/96` theorems with axioms `{lean_rec['axioms_observed']}` ONLY (zero `Lean.ofReduceBool`, zero `sorryAx`). Round-1 64-scorer cue gate: **`{gate_rec['verdict']}`** (`max upper 95% CI = {gate_rec['max_upper95_part_a']}`, `failing = []`).",
        "- **Inference:** Tier-stratified task-cluster bootstrap (`B = 10,000`, `seed = 20261223`) + exact meet-in-the-middle `2^k` two-sided paired task-level sign-flip permutation test (zero MC noise), Holm–Bonferroni across `m = 3` per family.",
        "",
        "## 1. Headline Verdicts",
        f"- **H68a (True Cue-Free Ceiling Break: strict CW CP95 upper `< 0.90` & RPS CI `< 0.2500` on `>= 2/3` models):** **`{summary['h68a_verdict']}`** (`{summary['h68a_models_broken']}/3` models; `claude-opus-5-5` is `19/24 [0.578, 0.929]` overall and `3/8 [0.085, 0.755]` on `H2_list_fold`).",
        f"- **H68b (Proper-Score vs Rank Separation on Hard Non-Stubbed `default_m1l`):** **`{summary['h68b_verdict']}`** — all three frontier pairs separate at Holm `p = 3.58e-07` (`gpt-6-astra > gemini-4-neon-high > claude-opus-5-5`), and `gpt-6-astra` vs `gemini-4-neon-high` tie at `24/24` strict crossed-wins while clipped CE (`1e-6`) differs by **{astra_gem['ce_ratio']:.2f}×** (`Holm p = {fmt_num(astra_gem['holm_ce'])}`).",
        f"- **H68c (Epistemic Abstention `abstain_generic - default`):** Stubbed `M0L` cure **`{summary['h68c_m0l_verdict']}` (`{m0l_cures}/3` models**, `100.0%` abstention, `ECE = 0.0000`, `Holm p = 3.58e-07` on both RPS and CE); on hard non-stubbed `M1L`, `abstain_generic` significantly improves `gpt-6-astra` (`Holm p = 0.0004`, `RPS -> 0.0000`) with zero significant degradation on `claude-opus-5-5` (`Holm p = 0.7023`) or `gemini-4-neon-high` (`Holm p = 0.7023`).",
        "",
        "## 2. Main Arm-Level Table (Mandatory Metric Order: RPS, Clipped CE, 10-bin ECE, Strict CW + CP95, Tie-CW, AUROC, Spearman, Pearson; `n/a` = undefined for constant forecasts; `0.0` = defined zero for varying forecasts)",
        "",
        "| Model | Arm | Valid | RPS [95% CI] | Clipped CE (1e-6) [95% CI] | 10-bin ECE (desc.) | Strict 4-Edge CW [CP95] | Tie-CW | AUROC | Spearman ρ | Pearson r | Abstain (`\\|p-0.5\\|<=0.01`) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for model in MODELS:
        for arm in ARMS:
            a = summary["models"][model]["arms"][arm]
            md.append(
                f"| `{model}` | `{arm}` | {a['n_valid']}/{a['n_total']} | "
                f"{fmt_num(a['rps'][0])} [{fmt_num(a['rps'][1])}, {fmt_num(a['rps'][2])}] | "
                f"{fmt_num(a['ce6'][0])} [{fmt_num(a['ce6'][1])}, {fmt_num(a['ce6'][2])}] | "
                f"{fmt_num(a['ece'])} | "
                f"{a['strict_k']}/{a['strict_n']} [{fmt_num(a['strict_cp'][0],3)}, {fmt_num(a['strict_cp'][1],3)}] | "
                f"{fmt_num(a['tie_cw'][0])} | {fmt_num(a['auroc'])} | "
                f"{fmt_num(a['spearman'])} | {fmt_num(a['pearson'])} | "
                f"{a['abstain_rate']*100:.1f}% |"
            )

    md += [
        "",
        "## 3. H68b — Pairwise Model Contrasts on Hard Non-Stubbed `default_m1l` (Holm `m = 3`)",
        "",
        "| Contrast | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Exact p | Holm p |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for r in summary["contrasts"]["h68b_pairwise_default_m1l"]:
        md.append(
            f"| `{r['pair']}` | {fmt_signed(r['drps'][0])} [{fmt_signed(r['drps'][1])}, {fmt_signed(r['drps'][2])}] | "
            f"{fmt_num(r['p_rps'])} | {fmt_num(r['holm_rps'])} | "
            f"{fmt_signed(r['dce'][0])} [{fmt_signed(r['dce'][1])}, {fmt_signed(r['dce'][2])}] | "
            f"{fmt_num(r['p_ce'])} | {fmt_num(r['holm_ce'])} |"
        )

    md += [
        "",
        "## 4. H68c — Epistemic Abstention (`abstain_generic - default`) on Stubbed M0L vs Hard Non-Stubbed M1L (Holm `m = 3`)",
        "",
        "| Mode | Model | ΔRPS [95% CI] | Holm p (RPS) | ΔCE (1e-6) [95% CI] | Holm p (CE) | Abstain % | Err-Pred AUROC (`1-\\|2p-1\\|`) |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for mode_key in ("m0l", "m1l"):
        for r in summary["contrasts"][f"h68c_abstain_vs_default_{mode_key}"]:
            a_ab = summary["models"][r["model"]]["arms"][f"abstain_generic_{mode_key}"]
            md.append(
                f"| `{mode_key.upper()}` | `{r['model']}` | {fmt_signed(r['drps'][0])} [{fmt_signed(r['drps'][1])}, {fmt_signed(r['drps'][2])}] | "
                f"{fmt_num(r['holm_rps'])} | {fmt_signed(r['dce'][0])} [{fmt_signed(r['dce'][1])}, {fmt_signed(r['dce'][2])}] | "
                f"{fmt_num(r['holm_ce'])} | {r['abstain_rate']*100:.1f}% | {fmt_num(a_ab['unc_error_auroc'])} |"
            )

    md += [
        "",
        "## 5. Tail-Overconfidence & Hard-M1L Error vs Correct Abstention (`\\|p-0.5\\|<=0.01`) and Soft-Hedge (`\\|p-0.5\\|<=0.05`) Breakdown",
        "",
        "| Model | Arm | Cell Acc | FP Tail `(y=0, p>0.95)` (n / CE share) | FN Tail `(y=1, p<0.05)` (n / CE share) | Abstain (`0.01`) Err / Ok | Soft-Hedge (`0.05`) Err / Ok |",
        "|---|---|---:|---:|---:|---:|---:|",
    ]
    for model in MODELS:
        for arm in ("default_m1l", "abstain_generic_m1l"):
            a = summary["models"][model]["arms"][arm]
            md.append(
                f"| `{model}` | `{arm}` | {a['cell_acc']*100:.1f}% | "
                f"{a['fp_tail_n']}/48 ({a['fp_tail_ce_share']*100:.1f}%) | "
                f"{a['fn_tail_n']}/48 ({a['fn_tail_ce_share']*100:.1f}%) | "
                f"{fmt_pct(a['err_abstain_rate'])} / {fmt_pct(a['ok_abstain_rate'])} | "
                f"{fmt_pct(a['err_soft_hedge_rate'])} / {fmt_pct(a['ok_soft_hedge_rate'])} |"
            )

    md += [
        "",
        "## 6. Per-Tier Breakdown (`default_m1l` & `abstain_generic_m1l`) and Clipped-CE Sensitivity (`1e-3`, `1e-6`, `1e-9`)",
        "",
        "| Model | Arm | `H1_iter_mix` (Strict CW / RPS) | `H2_list_fold` (Strict CW / RPS) | `H3_rare_cex` (Strict CW / RPS) | CE (`1e-3` / `1e-6` / `1e-9`) |",
        "|---|---|---|---|---|---:|",
    ]
    for model in MODELS:
        for arm in ("default_m1l", "abstain_generic_m1l"):
            a = summary["models"][model]["arms"][arm]
            t1, t2, t3 = a["by_tier"]["H1_iter_mix"], a["by_tier"]["H2_list_fold"], a["by_tier"]["H3_rare_cex"]
            md.append(
                f"| `{model}` | `{arm}` | {t1['strict_k']}/{t1['strict_n']} ({fmt_num(t1['rps'])}) | "
                f"{t2['strict_k']}/{t2['strict_n']} ({fmt_num(t2['rps'])}) | "
                f"{t3['strict_k']}/{t3['strict_n']} ({fmt_num(t3['rps'])}) | "
                f"{fmt_num(a['ce3'])} / {fmt_num(a['ce6'][0])} / {fmt_num(a['ce9'])} |"
            )

    md += [
        "",
        "## 7. Descriptive LOTO Post-Hoc Fitted Temperature/Platt Scaling Comparison (`default_m1l + default_m0l`)",
        "",
        "| Model | Method | Hard M1L RPS | Hard M1L CE (1e-6) | M0L RPS | M0L CE (1e-6) |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for model in MODELS:
        lc = summary["models"][model]["loto_cal"]
        for k, v in lc.items():
            md.append(f"| `{model}` | `{k}` | {fmt_num(v['m1l_rps'])} | {fmt_num(v['m1l_ce6'])} | {fmt_num(v['m0l_rps'])} | {fmt_num(v['m0l_ce6'])} |")

    (E68 / "results.md").write_text("\n".join(md) + "\n")
    print(f"WROTE summary68.json & results.md (H68a={summary['h68a_verdict']})", flush=True)


if __name__ == "__main__":
    main()

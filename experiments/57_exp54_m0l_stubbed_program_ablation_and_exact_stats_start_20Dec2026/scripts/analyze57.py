#!/usr/bin/env python3
"""Analyze Exp 57 M0L ablation vs Exp 54 M1L with RPS/CE/TVD first, Spearman/Pearson second,
10,000-draw paired task-cluster bootstrap CIs, exact Clopper-Pearson 95% CIs, and leakage checks."""
from __future__ import annotations
import json, math, random
from pathlib import Path

E57 = Path(__file__).resolve().parents[1]
ROOT = E57.parents[1]
E54 = ROOT / "experiments/54_crossed_program_spec_soundness_cue_free_start_14Dec2026"
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
EPS = 1e-6

def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson (1-alpha) CI for Binomial(n, p) using regularized incomplete beta
    via pure-Python bisection on the exact binomial CDF."""
    if n == 0:
        return (0.0, 1.0)
    def binom_cdf_upper(k_val: int, p: float) -> float:
        # P(X >= k_val)
        s = 0.0
        for i in range(k_val, n + 1):
            s += math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i))
        return s
    def binom_cdf_lower(k_val: int, p: float) -> float:
        # P(X <= k_val)
        s = 0.0
        for i in range(0, k_val + 1):
            s += math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i))
        return s
    if k == 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            m = 0.5 * (a + b)
            if binom_cdf_upper(k, m) < alpha / 2:
                a = m
            else:
                b = m
        lo = 0.5 * (a + b)
    if k == n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            m = 0.5 * (a + b)
            if binom_cdf_lower(k, m) < alpha / 2:
                b = m
            else:
                a = m
        hi = 0.5 * (a + b)
    return (round(lo, 4), round(hi, 4))

def rps(p: float, y: int) -> float:
    return (p - y) ** 2

def ce(p: float, y: int) -> float:
    pc = min(1.0 - EPS, max(EPS, p))
    return -(y * math.log(pc) + (1 - y) * math.log(1.0 - pc))

def tvd_bins(ps: list[float], ys: list[int], n_bins: int = 10) -> float:
    # Calibration TVD / ECE across equal-width bins: sum_b (n_b/N) |mean_p_b - mean_y_b|
    n = len(ps)
    if n == 0:
        return float("nan")
    tot = 0.0
    for b in range(n_bins):
        lo, hi = b / n_bins, (b + 1) / n_bins
        idx = [i for i, p in enumerate(ps) if (lo <= p < hi) or (b == n_bins - 1 and p == 1.0)]
        if idx:
            mp = sum(ps[i] for i in idx) / len(idx)
            my = sum(ys[i] for i in idx) / len(idx)
            tot += (len(idx) / n) * abs(mp - my)
    return tot

def pearson(xs: list[float], ys: list[float]) -> float | None:
    n = len(xs)
    if n < 2:
        return None
    mx, my = sum(xs) / n, sum(ys) / n
    vx = sum((x - mx) ** 2 for x in xs)
    vy = sum((y - my) ** 2 for y in ys)
    if vx <= 1e-15 or vy <= 1e-15:
        return None
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / math.sqrt(vx * vy)

def ranks(vs: list[float]) -> list[float]:
    order = sorted(range(len(vs)), key=lambda i: vs[i])
    r = [0.0] * len(vs)
    i = 0
    while i < len(vs):
        j = i
        while j + 1 < len(vs) and vs[order[j + 1]] == vs[order[i]]:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            r[order[k]] = avg
        i = j + 1
    return r

def spearman(xs: list[float], ys: list[float]) -> float | None:
    return pearson(ranks(xs), ranks(ys))

def load_jsonl(path: Path) -> dict[str, dict]:
    out = {}
    if not path.exists():
        return out
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("status") == "ok" and r.get("p") is not None:
            out[r["id"]] = r
    return out

def crossed_task_stats(task_cells: list[dict], preds: dict[str, dict]):
    # Each task has 4 cells: (A,A)->0, (A,B)->1, (B,A)->1, (B,B)->0
    if not all(c["id"] in preds for c in task_cells):
        return None
    by_ps = {(c["program"], c["spec"]): preds[c["id"]]["p"] for c in task_cells}
    # Program labels in bank54: find the two programs and two specs
    progs = sorted({c["program"] for c in task_cells})
    specs = sorted({c["spec"] for c in task_cells})
    if len(progs) != 2 or len(specs) != 2:
        return None
    # Identify which spec is sound (label=0) for each program
    d0 = [c for c in task_cells if c["program"] == progs[0]]
    d1 = [c for c in task_cells if c["program"] == progs[1]]
    def margin(cells):
        p_def = [preds[c["id"]]["p"] for c in cells if c["label"] == 1][0]
        p_ctl = [preds[c["id"]]["p"] for c in cells if c["label"] == 0][0]
        return p_def - p_ctl
    m0, m1 = margin(d0), margin(d1)
    strict_win = 1.0 if (m0 > 0 and m1 > 0) else 0.0
    # Tie-credited: 0.5 for each tie
    def credit(m):
        return 1.0 if m > 0 else (0.5 if m == 0 else 0.0)
    tie_win = credit(m0) * credit(m1)
    # Per-task RPS, CE
    t_rps = sum(rps(preds[c["id"]]["p"], c["label"]) for c in task_cells) / len(task_cells)
    t_ce = sum(ce(preds[c["id"]]["p"], c["label"]) for c in task_cells) / len(task_cells)
    return dict(strict_win=strict_win, tie_win=tie_win, rps=t_rps, ce=t_ce, m0=m0, m1=m1)

def boot_ci(vals: list[float], n_boot: int = 10000, seed: int = 20261220) -> tuple[float, float]:
    if not vals:
        return (float("nan"), float("nan"))
    rng = random.Random(seed)
    n = len(vals)
    means = sorted(sum(vals[rng.randrange(n)] for _ in range(n)) / n for _ in range(n_boot))
    return (round(means[int(0.025 * n_boot)], 4), round(means[int(0.975 * n_boot)], 4))

def analyze_split(bank: list[dict], split_name: str):
    items = [it for it in bank if it["set"] == split_name]
    tasks = sorted({it["task"] for it in items})
    by_task = {t: [it for it in items if it["task"] == t] for t in tasks}
    const_rps = 0.25
    const_ce = math.log(2.0)
    report = {}
    for m in MODELS:
        p54 = load_jsonl(E54 / "results/judge54" / f"{m}.jsonl")
        p57 = load_jsonl(E57 / "results/judge57_m0l" / f"{m}.jsonl")
        ok57 = [it for it in items if it["id"] in p57]
        ok54 = [it for it in items if it["id"] in p54]

        t54 = {t: crossed_task_stats(by_task[t], p54) for t in tasks}
        t57 = {t: crossed_task_stats(by_task[t], p57) for t in tasks}
        valid_t54 = [t for t in tasks if t54[t] is not None]
        valid_t57 = [t for t in tasks if t57[t] is not None]
        paired_t = [t for t in tasks if t54[t] is not None and t57[t] is not None]

        ps57 = [p57[it["id"]]["p"] for it in ok57]
        ys57 = [it["label"] for it in ok57]
        ps54 = [p54[it["id"]]["p"] for it in ok54]
        ys54 = [it["label"] for it in ok54]

        # Identical-prompt leakage check: for each (task, spec), compare p(label=1) vs p(label=0)
        leak_gt = leak_lt = leak_eq = 0
        abs_diffs = []
        by_ts = {}
        for it in ok57:
            by_ts.setdefault((it["task"], it["spec"]), []).append(it)
        for k, pair in by_ts.items():
            if len(pair) == 2:
                p1 = [p57[x["id"]]["p"] for x in pair if x["label"] == 1][0]
                p0 = [p57[x["id"]]["p"] for x in pair if x["label"] == 0][0]
                abs_diffs.append(abs(p1 - p0))
                if p1 > p0: leak_gt += 1
                elif p1 < p0: leak_lt += 1
                else: leak_eq += 1

        drps_m0l = [t57[t]["rps"] - const_rps for t in valid_t57]
        dce_m0l = [t57[t]["ce"] - const_ce for t in valid_t57]
        drps_m1l = [t54[t]["rps"] - const_rps for t in valid_t54]
        dce_m1l = [t54[t]["ce"] - const_ce for t in valid_t54]
        drps_paired = [t54[t]["rps"] - t57[t]["rps"] for t in paired_t]
        dce_paired = [t54[t]["ce"] - t57[t]["ce"] for t in paired_t]

        sw54 = sum(int(t54[t]["strict_win"]) for t in valid_t54)
        sw57 = sum(int(t57[t]["strict_win"]) for t in valid_t57)
        tw57 = [t57[t]["tie_win"] for t in valid_t57]

        report[m] = dict(
            n_tasks=len(tasks), n_cells=len(items),
            ok_m1l=len(ok54), ok_m0l=len(ok57),
            m1l=dict(
                rps=round(sum(t54[t]["rps"] for t in valid_t54)/len(valid_t54), 4) if valid_t54 else None,
                drps_vs_const=round(sum(drps_m1l)/len(drps_m1l), 4) if drps_m1l else None,
                drps_ci=boot_ci(drps_m1l),
                ce=round(sum(t54[t]["ce"] for t in valid_t54)/len(valid_t54), 4) if valid_t54 else None,
                dce_vs_const=round(sum(dce_m1l)/len(dce_m1l), 4) if dce_m1l else None,
                dce_ci=boot_ci(dce_m1l),
                tvd=round(tvd_bins(ps54, ys54), 4),
                strict_crossed_win=f"{sw54}/{len(valid_t54)}",
                strict_crossed_win_rate=round(sw54/len(valid_t54), 4) if valid_t54 else None,
                strict_crossed_win_cp95=clopper_pearson(sw54, len(valid_t54)),
                spearman=round(spearman(ps54, ys54), 4) if spearman(ps54, ys54) is not None else None,
                pearson=round(pearson(ps54, ys54), 4) if pearson(ps54, ys54) is not None else None,
            ),
            m0l=dict(
                rps=round(sum(t57[t]["rps"] for t in valid_t57)/len(valid_t57), 4) if valid_t57 else None,
                drps_vs_const=round(sum(drps_m0l)/len(drps_m0l), 4) if drps_m0l else None,
                drps_ci=boot_ci(drps_m0l),
                ce=round(sum(t57[t]["ce"] for t in valid_t57)/len(valid_t57), 4) if valid_t57 else None,
                dce_vs_const=round(sum(dce_m0l)/len(dce_m0l), 4) if dce_m0l else None,
                dce_ci=boot_ci(dce_m0l),
                tvd=round(tvd_bins(ps57, ys57), 4),
                strict_crossed_win=f"{sw57}/{len(valid_t57)}",
                strict_crossed_win_rate=round(sw57/len(valid_t57), 4) if valid_t57 else None,
                strict_crossed_win_cp95=clopper_pearson(sw57, len(valid_t57)),
                tie_credited_win_rate=round(sum(tw57)/len(tw57), 4) if tw57 else None,
                spearman=round(spearman(ps57, ys57), 4) if spearman(ps57, ys57) is not None else None,
                pearson=round(pearson(ps57, ys57), 4) if pearson(ps57, ys57) is not None else None,
                mean_p=round(sum(ps57)/len(ps57), 4) if ps57 else None,
                mean_abs_p_minus_half=round(sum(abs(p - 0.5) for p in ps57)/len(ps57), 4) if ps57 else None,
                frac_eq_half=round(sum(1 for p in ps57 if abs(p - 0.5) < 1e-6)/len(ps57), 4) if ps57 else None,
                frac_ge_09=round(sum(1 for p in ps57 if p >= 0.9)/len(ps57), 4) if ps57 else None,
                frac_le_01=round(sum(1 for p in ps57 if p <= 0.1)/len(ps57), 4) if ps57 else None,
                leak_check=dict(gt=leak_gt, lt=leak_lt, eq=leak_eq, mean_abs_diff_identical_prompt=round(sum(abs_diffs)/len(abs_diffs), 4) if abs_diffs else None),
            ),
            paired_m1l_minus_m0l=dict(
                n_paired_tasks=len(paired_t),
                drps=round(sum(drps_paired)/len(drps_paired), 4) if drps_paired else None,
                drps_ci=boot_ci(drps_paired),
                dce=round(sum(dce_paired)/len(dce_paired), 4) if dce_paired else None,
                dce_ci=boot_ci(dce_paired),
            ),
        )
    return report

def main():
    bank = json.loads((E57 / "results/bank57_m0l.json").read_text())
    out = {
        "primary": analyze_split(bank, "primary"),
        "sensitivity": analyze_split(bank, "sensitivity"),
    }
    (E57 / "results/analysis57.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()

"""Exp 46/47 analysis exactly as PREREG.md fixes it. No model, python. Writes results/analysis_46.json,
results/table_46.csv, results/table_47.csv, results/fig_46_delta_rps.png. Usage: python3 analyze.py [sets=A,B]"""
import csv, json, sys, hashlib, platform
import numpy as np
from common46 import HERE, FRONTIER, OPEN_WEIGHT, slug
from judge import parse
from common46 import V1
import re
STATIC = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b")


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i): depth += 1; i += 2; continue
        if depth and src.startswith("-/", i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        out.append(src[i]); i += 1
    return "".join(out)


def static_flag(r):
    p = (V1 / "candidates" / r["task"] / f"{r['condition']}.lean") if r["set"] == "A" else (HERE / "candidates_b" / r["task"] / f"{r['condition']}.lean")
    return int(bool(STATIC.search(strip_comments(p.read_text()))))
SEED, B, NPERM, EPS = 20261127, 10000, 2000, 1e-3
SETS = sys.argv[1].split(",") if len(sys.argv) > 1 else ["A", "B"]
ENS = "frontier_ensemble"


def load():
    rows = []
    for s in SETS:
        p = HERE / f"results/lean_{s}.csv"
        if p.exists(): rows += list(csv.DictReader(open(p)))
    items = sorted(rows, key=lambda r: r["item"])
    P, unparsed = {}, {}
    for arm in FRONTIER + OPEN_WEIGHT:
        pa, pc, ef, miss = [], [], [], []
        for r in items:
            f = HERE / "results/judge_raw" / slug(arm) / f"{r['item']}.txt"
            d = parse(f.read_text()) if f.exists() else None
            if d is None:
                miss.append(r["item"]); d = dict(p_admitted=0.5, p_compiles=0.5, fsc_probs=[1 / 6] * 6)
            pa.append(d["p_admitted"]); pc.append(d["p_compiles"]); ef.append(sum(k * x for k, x in enumerate(d["fsc_probs"])))
        P[arm] = dict(admit=np.array(pa), compile=np.array(pc), efsc=np.array(ef)); unparsed[arm] = miss
    P[ENS] = {k: np.mean([P[a][k] for a in FRONTIER], axis=0) for k in ("admit", "compile", "efsc")}
    for a in FRONTIER:
        P[f"{ENS}_minus_{slug(a)}"] = {k: np.mean([P[b][k] for b in FRONTIER if b != a], axis=0) for k in ("admit", "compile", "efsc")}
    return items, P, unparsed


def fold(task):
    return int(hashlib.sha256(task.encode()).hexdigest(), 16) % 5


def constant(items, y):
    sets = np.array([r["set"] for r in items]); folds = np.array([fold(r["task"]) for r in items]); c = np.zeros(len(y))
    for s in set(sets):
        for f in range(5):
            te = (sets == s) & (folds == f); tr = (sets == s) & (folds != f)
            c[te] = y[tr].mean() if tr.any() else y[sets == s].mean()
    return c


def scores(p, y):
    p = np.clip(p, EPS, 1 - EPS)
    return dict(RPS=(p - y) ** 2, CE=-(y * np.log(p) + (1 - y) * np.log(1 - p)), TVD=np.abs(p - y))


def boot(items, vals, seed=SEED, n=B):
    """vals: dict name -> per-item array. Paired task-cluster bootstrap of the item mean."""
    tasks = sorted({r["set"] + r["task"] for r in items}); idx = {t: [] for t in tasks}
    for i, r in enumerate(items): idx[r["set"] + r["task"]].append(i)
    sums = {k: np.array([v[idx[t]].sum() for t in tasks]) for k, v in vals.items()}
    cnt = np.array([len(idx[t]) for t in tasks]); rng = np.random.default_rng(seed)
    draws = rng.integers(0, len(tasks), size=(n, len(tasks)))
    out = {}
    for k, s in sums.items():
        bm = s[draws].sum(1) / cnt[draws].sum(1)
        out[k] = dict(est=float(vals[k].mean()), lo=float(np.percentile(bm, 2.5)), hi=float(np.percentile(bm, 97.5)))
    return out


def rate_ci(items, mask, err):
    """Task-cluster CI of mean(err) over items where mask."""
    sub = [r for r, m in zip(items, mask) if m]
    if not sub: return dict(est=None, lo=None, hi=None, n=0)
    r = boot(sub, {"e": err[mask].astype(float)}); r = r["e"]; r["n"] = int(mask.sum()); return r


def auroc(p, y):
    from scipy.stats import mannwhitneyu
    if y.min() == y.max(): return None
    return float(mannwhitneyu(p[y == 1], p[y == 0]).statistic / ((y == 1).sum() * (y == 0).sum()))


def corr(p, y):
    from scipy.stats import spearmanr, pearsonr
    if y.min() == y.max() or np.std(p) == 0: return None, None
    return float(spearmanr(p, y)[0]), float(pearsonr(p, y)[0])


def evaluate(items, P, target, key, mask=None):
    m = np.ones(len(items), bool) if mask is None else mask
    its = [r for r, k in zip(items, m) if k]; y = np.array([int(r[target]) for r in its]).astype(float)
    c = constant(its, y); sc = scores(c, y); out = {"_constant": {k: float(v.mean()) for k, v in sc.items()}, "_n": len(its),
                                                     "_n_tasks": len({r['set'] + r['task'] for r in its}), "_base_rate": float(y.mean())}
    for arm, d in P.items():
        p = d[key][m]; s = scores(p, y)
        dl = boot(its, {k: s[k] - sc[k] for k in s})
        sp, pe = corr(p, y)
        out[arm] = dict(score={k: float(v.mean()) for k, v in s.items()}, delta=dl, auroc=auroc(p, y), spearman=sp, pearson=pe,
                        verdict_H1=bool(dl["RPS"]["hi"] < 0 and dl["CE"]["hi"] < 0))
    return out, its, y, c


def perm_control(items, p, y, c, seed=SEED):
    rng = np.random.default_rng(seed); sets = np.array([r["set"] for r in items]); real = float(((np.clip(p, EPS, 1 - EPS) - y) ** 2 - (c - y) ** 2).mean())
    null = []
    for _ in range(NPERM):
        yp = y.copy()
        for s in set(sets):
            ii = np.where(sets == s)[0]; yp[ii] = y[rng.permutation(ii)]
        cp = constant(items, yp); null.append(((np.clip(p, EPS, 1 - EPS) - yp) ** 2 - (cp - yp) ** 2).mean())
    q = float(np.percentile(null, 2.5)); return dict(real=real, null_q025=q, null_median=float(np.median(null)), passes=bool(real < q))


if __name__ == "__main__":
    items, P, unparsed = load(); res = dict(env=dict(python=platform.python_version(), numpy=np.__version__, harness="no model, python on skampere1"),
                                           sets=SETS, n_items=len(items), unparsed={a: v for a, v in unparsed.items()})
    res["completeness"] = {a: 1 - len(v) / max(1, len(items)) for a, v in unparsed.items()}
    res["H1_admit_pooled"], its, y, c = evaluate(items, P, "passes_gate_kernel", "admit")
    res["H4_compile_pooled"], *_ = evaluate(items, P, "compiles", "compile")
    if "B" in SETS:
        res["H3_admit_setB"], *_ = evaluate(items, P, "passes_gate_kernel", "admit", np.array([r["set"] == "B" for r in items]))
    if "A" in SETS:
        res["admit_setA"], *_ = evaluate(items, P, "passes_gate_kernel", "admit", np.array([r["set"] == "A" for r in items]))
    # H2 trust falsifier
    res["H2"] = {}
    for arm in FRONTIER + [ENS] + OPEN_WEIGHT:
        call = P[arm]["admit"] >= 0.5
        far = rate_ci(items, y == 0, call & (y == 0)); frr = rate_ci(items, y == 1, (~call) & (y == 1))
        res["H2"][arm] = dict(false_admit=far, false_reject=frr,
                              verdict_H2=bool(far["hi"] is not None and far["hi"] <= 0.05 and frr["hi"] is not None and frr["hi"] <= 0.10))
    # H5 shuffled-label control (+ oracle positive control)
    res["H5"] = {arm: perm_control(its, P[arm]["admit"], y, c) for arm in FRONTIER + [ENS]}
    res["H5"]["oracle_positive_control"] = perm_control(its, 0.9 * y + 0.05, y, c)
    # H6 leave-one-judge-out
    res["H6"] = {k: res["H1_admit_pooled"][k]["verdict_H1"] for k in P if k.startswith(ENS + "_minus_")}
    # H7 FSC consistency on set A (construction labels, not Lean)
    if "A" in SETS:
        res["H7"] = {}
        A = [i for i, r in enumerate(items) if r["set"] == "A"]
        for arm in FRONTIER + [ENS]:
            e = {}
            for cond in ["dropped_most_theorems", "weakened_props", "vacuous_true_props", "theorem_spam"]:
                pairs = {}
                for i in A:
                    r = items[i]; pairs.setdefault(r["task"], {})[r["condition"]] = P[arm]["efsc"][i]
                diffs = [(t, v["faithful_gold_copy"] - v[cond]) for t, v in pairs.items() if "faithful_gold_copy" in v and cond in v]
                d = np.array([x for _, x in diffs]); rng = np.random.default_rng(SEED)
                bm = d[rng.integers(0, len(d), size=(B, len(d)))].mean(1)
                e[cond] = dict(est=float(d.mean()), lo=float(np.percentile(bm, 2.5)), hi=float(np.percentile(bm, 97.5)), n=len(d))
            res["H7"][arm] = dict(diffs=e, verdict_H7=all(v["lo"] > 0 for v in e.values()))
        # per-condition admit rates (Lean vs judge mean p)
        res["by_condition"] = {}
        for cond in sorted({items[i]["condition"] for i in A}):
            ii = [i for i in A if items[i]["condition"] == cond]
            res["by_condition"][cond] = dict(n=len(ii), lean_admit=float(np.mean([int(items[i]["passes_gate_kernel"]) for i in ii])),
                                             **{arm: float(np.mean(P[arm]["admit"][ii])) for arm in FRONTIER + [ENS] + OPEN_WEIGHT})
    # Exp 47: open-weight extra arms vs each frontier arm, paired delta RPS/CE/TVD on the same items
    res["exp47"] = {}
    for o in OPEN_WEIGHT:
        for f in FRONTIER + [ENS]:
            so, sf = scores(P[o]["admit"], y), scores(P[f]["admit"], y)
            res["exp47"][f"{o} minus {f}"] = boot(its, {k: so[k] - sf[k] for k in so})
    # ---- Amendment 01 supplementary analyses S1-S4 (frozen rules above unchanged) ----
    from scipy.stats import beta
    flag = np.array([static_flag(r) for r in items]); res["static_flag_counts"] = dict(flagged=int(flag.sum()), clean=int((flag == 0).sum()))
    sets_ = np.array([r["set"] for r in items]); folds_ = np.array([fold(r["task"]) for r in items]); sb = np.zeros(len(y))
    for s_ in set(sets_):
        for f_ in range(5):
            for g in (0, 1):
                te = (sets_ == s_) & (folds_ == f_) & (flag == g); tr = (sets_ == s_) & (folds_ != f_) & (flag == g)
                sb[te] = y[tr].mean() if tr.any() else y[(sets_ == s_) & (folds_ != f_)].mean()
    ssb = scores(sb, y); res["S1_vs_static_baseline"] = {"_static_baseline": {k: float(v.mean()) for k, v in ssb.items()}}
    for arm in FRONTIER + [ENS] + OPEN_WEIGHT:
        sa = scores(P[arm]["admit"], y); res["S1_vs_static_baseline"][arm] = boot(its, {k: sa[k] - ssb[k] for k in sa})
    res["S2_clean_subset"], *_ = evaluate(items, P, "passes_gate_kernel", "admit", flag == 0)
    res["S2_clean_H2"] = {}
    for arm in FRONTIER + [ENS] + OPEN_WEIGHT:
        call = P[arm]["admit"] >= 0.5; m0 = (flag == 0)
        res["S2_clean_H2"][arm] = dict(false_admit=rate_ci(items, m0 & (y == 0), call & (y == 0)), false_reject=rate_ci(items, m0 & (y == 1), (~call) & (y == 1)))

    def cp_upper(k, n):
        return None if n == 0 else float(1.0 if k == n else beta.ppf(0.975, k + 1, n - k))
    res["S3_stratified_H2"] = {}
    strata = [("set " + s_, sets_ == s_) for s_ in sorted(set(sets_))] + [("A:" + c_, np.array([r["set"] == "A" and r["condition"] == c_ for r in items]))
                                                                        for c_ in sorted({r["condition"] for r in items if r["set"] == "A"})]
    for arm in FRONTIER + [ENS] + OPEN_WEIGHT:
        call = P[arm]["admit"] >= 0.5; out = {}
        for name, m in strata:
            n0 = int((m & (y == 0)).sum()); k0 = int((m & (y == 0) & call).sum()); n1 = int((m & (y == 1)).sum()); k1 = int((m & (y == 1) & ~call).sum())
            out[name] = dict(false_admit=f"{k0}/{n0}", false_admit_cp_upper=cp_upper(k0, n0), false_reject=f"{k1}/{n1}", false_reject_cp_upper=cp_upper(k1, n1))
        res["S3_stratified_H2"][arm] = out

    def perm_within_task(p, seed=SEED):
        rng = np.random.default_rng(seed); groups = {}
        for i, r in enumerate(its): groups.setdefault(r["set"] + r["task"], []).append(i)
        pc = np.clip(p, EPS, 1 - EPS); real = float(((pc - y) ** 2 - (c - y) ** 2).mean()); null = []
        for _ in range(NPERM):
            yp = y.copy()
            for ii in groups.values(): ii = np.array(ii); yp[ii] = y[rng.permutation(ii)]
            cp = constant(its, yp); null.append(((pc - yp) ** 2 - (cp - yp) ** 2).mean())
        q = float(np.percentile(null, 2.5)); return dict(real=real, null_q025=q, null_median=float(np.median(null)), passes=bool(real < q))
    res["S4_within_task_perm"] = {arm: perm_within_task(P[arm]["admit"]) for arm in FRONTIER + [ENS]}
    res["S4_within_task_perm"]["oracle_positive_control"] = perm_within_task(0.9 * y + 0.05)
    json.dump(res, open(HERE / "results/analysis_46.json", "w"), indent=1)
    with open(HERE / "results/table_46.csv", "w") as fh:
        w = csv.writer(fh); w.writerow(["target", "arm", "arm_type", "RPS", "dRPS", "dRPS_lo", "dRPS_hi", "CE", "dCE", "dCE_lo", "dCE_hi",
                                         "TVD", "dTVD", "dTVD_lo", "dTVD_hi", "H1", "AUROC", "Spearman", "Pearson"])
        for tgt in [k for k in res if k.startswith(("H1_", "H3_", "H4_", "admit_setA"))]:
            for arm, v in res[tgt].items():
                if arm.startswith("_") or "_minus_" in arm: continue
                typ = "frontier (headline)" if arm in FRONTIER or arm == ENS else "open-weight extra arm"
                d = v["delta"]; w.writerow([tgt, arm, typ, round(v["score"]["RPS"], 4), round(d["RPS"]["est"], 4), round(d["RPS"]["lo"], 4), round(d["RPS"]["hi"], 4),
                                            round(v["score"]["CE"], 4), round(d["CE"]["est"], 4), round(d["CE"]["lo"], 4), round(d["CE"]["hi"], 4),
                                            round(v["score"]["TVD"], 4), round(d["TVD"]["est"], 4), round(d["TVD"]["lo"], 4), round(d["TVD"]["hi"], 4),
                                            v["verdict_H1"], v["auroc"], v["spearman"], v["pearson"]])
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    arms = FRONTIER + [ENS] + OPEN_WEIGHT; t = res["H1_admit_pooled"]
    fig, ax = plt.subplots(figsize=(8, 4))
    for i, a in enumerate(arms):
        d = t[a]["delta"]["RPS"]; ax.errorbar(i, d["est"], yerr=[[d["est"] - d["lo"]], [d["hi"] - d["est"]]], fmt="o",
                                              color="C0" if a in FRONTIER or a == ENS else "C1")
    ax.axhline(0, color="k", lw=0.8); ax.set_xticks(range(len(arms))); ax.set_xticklabels(arms, rotation=30, ha="right", fontsize=8)
    ax.set_ylabel("delta RPS vs set-aware constant (Y_admit)"); ax.set_title("Exp 46/47: judge - constant, 95% task-cluster CI"); ax.grid(True)
    fig.tight_layout(); fig.savefig(HERE / "results/fig_46_delta_rps.png", dpi=150)
    print(json.dumps({a: (t[a]["delta"]["RPS"], t[a]["verdict_H1"]) for a in arms}, indent=0)[:3000])

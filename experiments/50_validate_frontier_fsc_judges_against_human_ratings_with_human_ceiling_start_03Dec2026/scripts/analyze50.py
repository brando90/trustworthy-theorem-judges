#!/usr/bin/env python3
"""Exp 50 analysis (CPU only, deterministic). Scores zero-fit FSC judge forecasts against the
human FSC ratings: H1 vs set-aware constant, H2 vs leave-one-rating-out human ceiling, H3 calibration.
Usage: python analyze50.py [--stage A|B] [--out results]"""
from __future__ import annotations
import argparse, csv, json, hashlib
from pathlib import Path
import numpy as np

EXP = Path(__file__).resolve().parents[1]
ROOT = EXP.parents[1]
R27 = ROOT / "experiments/27_build_a_judge_that_beats_the_constant_forecast_on_held_out_tasks_old_new_ratings_start_24Nov2026/data_11-30-2026"
R28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/results"
STAGE_A = {"A_argon": ("gemini-4-argon-high", "Antigravity CLI (Exp 28 H4, 11-26-2026)", R28 / "h4_agy_argon_11-26-2026.jsonl"),
           "A_opus": ("claude-opus-5-5-high", "Antigravity CLI + 10 items Claude Code CLI (Exp 28 H4)", R28 / "h4_agy_opus_11-26-2026.jsonl"),
           "A_astra": ("gpt-6-astra (high)", "Codex CLI (Exp 28 H4)", R28 / "h4_codex_astra_11-26-2026.jsonl")}
STAGE_B = {"B_astra": ("gpt-6-astra", "Stanford AI API gateway, Exp 46 harness"),
           "B_sol": ("gpt-6.1-sol", "Stanford AI API gateway, Exp 46 harness"),
           "B_opus": ("claude-opus-5-5", "Stanford AI API gateway, Exp 46 harness"),
           "B_argon": ("gemini-4-argon", "Gemini API generateContent, Exp 46 harness")}
FLOOR, LAM, NB, SEED, MARGIN = 1e-3, 0.1, 10000, 20261203, 0.01
K = 6


def norm(p):
    p = np.maximum(np.asarray(p, float), FLOOR)
    return p / p.sum()


D28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026"


def load_ratings():
    folds = {r["item"]: int(r["cv5_fold"]) for s in ("old", "new")
             for r in csv.DictReader(open(D28 / f"human_ratings_{s}_11-26-2026.csv"))}
    items = {}
    for s in ("old", "new"):
        for r in csv.DictReader(open(R27 / f"human_ratings_{s}_11-24-2026.csv")):
            rats = [int(x) for x in r["ratings_sorted_0to5_rater_identity_removed"].split()]
            assert len(rats) == int(r["n_ratings"]) >= 2
            items[r["item"]] = {"task": r["task"], "set": s, "fold": folds[r["item"]], "rats": rats}
    return items


def constants(items):
    out = {}
    for it, d in items.items():
        h = np.zeros(K)
        for j, e in items.items():
            if e["set"] == d["set"] and e["fold"] != d["fold"]:
                for r in e["rats"]:
                    h[r] += 1
        out[it] = norm(h / h.sum())
    return out


def load_judge(path):
    out = {}
    for l in open(path):
        r = json.loads(l)
        if r.get("status") == "ok" and r.get("parsed") and r["parsed"].get("probs"):
            p = np.asarray(r["parsed"]["probs"], float)
            if len(p) == K and np.all(p >= 0) and p.sum() > 0:
                out[r["id"]] = norm(p / p.sum())
    return out


def rps(p, q):
    return float(np.sum((np.cumsum(p)[:-1] - np.cumsum(q)[:-1]) ** 2) / (K - 1))


def item_hist(rats):
    q = np.zeros(K)
    for r in rats:
        q[r] += 1
    return q / q.sum()


def hist_losses(p, rats):
    q = item_hist(rats)
    return np.array([rps(p, q), float(-(q * np.log(p)).sum()), 0.5 * float(np.abs(p - q).sum())])


def heldout_losses(forecasts, rats):
    """forecasts: list (one per rating) of p; returns mean over ratings of [RPS, CE, TVD] vs one-hot."""
    L = []
    for p, r in zip(forecasts, rats):
        oh = np.eye(K)[r]
        L.append([rps(p, oh), float(-np.log(p[r])), 0.5 * float(np.abs(p - oh).sum())])
    return np.mean(L, axis=0)


def loo_human(rats, const, lam):
    out = []
    for j in range(len(rats)):
        others = rats[:j] + rats[j + 1:]
        out.append(norm((1 - lam) * item_hist(others) + lam * const))
    return out


def boot_idx(items_list, items, rng, nb):
    """Paired task-cluster bootstrap stratified by set; returns list of index arrays."""
    idx_by_task = {}
    for i, it in enumerate(items_list):
        idx_by_task.setdefault((items[it]["set"], items[it]["task"]), []).append(i)
    sets = {}
    for (s, t), ix in idx_by_task.items():
        sets.setdefault(s, []).append(np.array(ix))
    draws = []
    for _ in range(nb):
        parts = []
        for s in sorted(sets):
            tl = sets[s]
            pick = rng.integers(0, len(tl), len(tl))
            parts.extend(tl[k] for k in pick)
        draws.append(np.concatenate(parts))
    return draws


def ci(stat_fn, draws):
    v = np.array([stat_fn(ix) for ix in draws])
    return [float(np.percentile(v, 2.5)), float(np.percentile(v, 97.5))]


def ols_slope(x, y):
    x = np.asarray(x); y = np.asarray(y)
    xc = x - x.mean()
    return float((xc * (y - y.mean())).sum() / (xc ** 2).sum())


def _rank(x):
    x = np.asarray(x, float); o = np.argsort(x, kind="stable"); r = np.empty(len(x)); r[o] = np.arange(len(x))
    for v in np.unique(x):
        m = x == v; r[m] = r[m].mean()
    return r


def spearman(a, b):
    return float(np.corrcoef(_rank(a), _rank(b))[0, 1])


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--stage", default="A"); ap.add_argument("--out", default=str(EXP / "results"))
    ap.add_argument("--nb", type=int, default=NB)
    a = ap.parse_args()
    out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
    items = load_ratings(); const = constants(items)
    arms = {}
    if a.stage == "A":
        for k, (m, h, p) in STAGE_A.items():
            arms[k] = (m, h, load_judge(p), hashlib.sha256(p.read_bytes()).hexdigest())
    else:
        for k, (m, h) in STAGE_B.items():
            p = EXP / f"results/stageB_{k}.jsonl"
            if p.exists():
                arms[k] = (m, h, load_judge(p), hashlib.sha256(p.read_bytes()).hexdigest())
    complete = [k for k, v in arms.items() if len(v[2]) >= 0.95 * len(items)]
    ens_name = a.stage + "_ens"
    common = sorted(set(items).intersection(*[set(arms[k][2]) for k in complete])) if complete else []
    if len(complete) >= 2:
        arms[ens_name] = ("equal-weight mean of " + ", ".join(complete), "ensemble of complete arms",
                          {it: norm(np.mean([arms[k][2][it] for k in complete], axis=0)) for it in common}, None)
        complete.append(ens_name)
    rng = np.random.default_rng(SEED)
    res = {"stage": a.stage, "n_items": len(items), "n_ratings": sum(len(d["rats"]) for d in items.values()),
           "seed": SEED, "n_boot": a.nb, "floor": FLOOR, "lambda": LAM, "margin": MARGIN,
           "inputs_sha256": {k: v[3] for k, v in arms.items() if v[3]}, "arms": {}}
    # human LOO (independent of arm) per item
    for k in arms:
        m, h, J, _ = arms[k]
        il = sorted(it for it in items if it in J)
        res["arms"][k] = {"model": m, "harness": h, "n_items_parsed": len(J), "complete": k in complete}
        if k not in complete:
            continue
        draws = boot_idx(il, items, rng, a.nb)
        HJ = np.array([hist_losses(J[it], items[it]["rats"]) for it in il])
        HC = np.array([hist_losses(const[it], items[it]["rats"]) for it in il])
        OJ = np.array([heldout_losses([J[it]] * len(items[it]["rats"]), items[it]["rats"]) for it in il])
        OC = np.array([heldout_losses([const[it]] * len(items[it]["rats"]), items[it]["rats"]) for it in il])
        OH = {lam: np.array([heldout_losses(loo_human(items[it]["rats"], const[it], lam), items[it]["rats"]) for it in il]) for lam in (0.0, LAM, 0.5)}
        r = res["arms"][k]
        names = ["RPS", "CE", "TVD"]
        r["hist"] = {n: {"judge": float(HJ[:, i].mean()), "const": float(HC[:, i].mean()),
                         "delta": float((HJ[:, i] - HC[:, i]).mean()),
                         "ci": ci(lambda ix, i=i: (HJ[ix, i] - HC[ix, i]).mean(), draws)} for i, n in enumerate(names)}
        r["H1"] = bool(r["hist"]["RPS"]["ci"][1] < 0 and r["hist"]["CE"]["ci"][1] < 0)
        r["hist_by_set"] = {}
        sets_arr = np.array([items[it]["set"] for it in il])
        for s in ("old", "new"):
            msk = np.where(sets_arr == s)[0]
            sub = [d[np.isin(d, msk)] for d in draws[:2000]]
            r["hist_by_set"][s] = {n: {"judge": float(HJ[msk, i].mean()), "const": float(HC[msk, i].mean()),
                                       "delta": float((HJ[msk, i] - HC[msk, i]).mean()),
                                       "ci": ci(lambda ix, i=i: (HJ[ix, i] - HC[ix, i]).mean(), sub)} for i, n in enumerate(names)}
        r["heldout"] = {"judge": dict(zip(names, map(float, OJ.mean(0)))), "const": dict(zip(names, map(float, OC.mean(0)))),
                        "human": {str(l): dict(zip(names, map(float, v.mean(0)))) for l, v in OH.items()}}
        r["heldout"]["judge_minus_human"] = {n: {"delta": float((OJ[:, i] - OH[LAM][:, i]).mean()),
                                                 "ci": ci(lambda ix, i=i: (OJ[ix, i] - OH[LAM][ix, i]).mean(), draws)} for i, n in enumerate(names)}
        r["heldout"]["judge_minus_human_sens"] = {str(l): {"delta": float((OJ[:, 0] - OH[l][:, 0]).mean()),
                                                           "ci": ci(lambda ix, l=l: (OJ[ix, 0] - OH[l][ix, 0]).mean(), draws[:2000])} for l in (0.0, 0.5)}
        r["heldout"]["human_minus_const"] = {n: {"delta": float((OH[LAM][:, i] - OC[:, i]).mean()),
                                                 "ci": ci(lambda ix, i=i: (OH[LAM][ix, i] - OC[ix, i]).mean(), draws)} for i, n in enumerate(names)}
        r["heldout"]["judge_minus_const"] = {n: {"delta": float((OJ[:, i] - OC[:, i]).mean()),
                                                 "ci": ci(lambda ix, i=i: (OJ[ix, i] - OC[ix, i]).mean(), draws)} for i, n in enumerate(names)}
        hsan = r["heldout"]["human_minus_const"]["RPS"]["ci"][1] < 0
        up = r["heldout"]["judge_minus_human"]["RPS"]["ci"][1]
        r["H2"] = bool(hsan and up <= MARGIN) if hsan else "UNINFORMATIVE"
        r["H2_better_than_human"] = bool(hsan and up < 0)
        r["heldout_by_set"] = {}
        for s in ("old", "new"):
            msk = np.where(sets_arr == s)[0]
            sub = [d[np.isin(d, msk)] for d in draws[:2000]]
            r["heldout_by_set"][s] = {"judge_RPS": float(OJ[msk, 0].mean()), "human_RPS": float(OH[LAM][msk, 0].mean()),
                                      "const_RPS": float(OC[msk, 0].mean()),
                                      "judge_minus_human_RPS": {"delta": float((OJ[msk, 0] - OH[LAM][msk, 0]).mean()),
                                                                "ci": ci(lambda ix: (OJ[ix, 0] - OH[LAM][ix, 0]).mean(), sub)}}
        # calibration
        E = np.array([float((np.arange(K) * J[it]).sum()) for it in il])
        Hm = np.array([float(np.mean(items[it]["rats"])) for it in il])
        bias_ci = ci(lambda ix: (E[ix] - Hm[ix]).mean(), draws)
        slope_ci = ci(lambda ix: ols_slope(E[ix], Hm[ix]), draws[:5000])
        order = np.argsort(E, kind="stable"); bins = np.array_split(order, 5)
        ece = float(sum(len(b) / len(E) * abs(E[b].mean() - Hm[b].mean()) for b in bins))
        P5 = np.array([J[it][5] for it in il]); F5 = np.array([np.mean(np.array(items[it]["rats"]) == 5) for it in il])
        o5 = np.argsort(P5, kind="stable"); b5 = np.array_split(o5, 5)
        r["calib"] = {"bias": float((E - Hm).mean()), "bias_ci": bias_ci, "slope": ols_slope(E, Hm), "slope_ci": slope_ci,
                      "ece_expected_score_5bins": ece,
                      "bins": [{"mean_E": float(E[b].mean()), "mean_H": float(Hm[b].mean()), "n": int(len(b))} for b in bins],
                      "top5_bins": [{"mean_p5": float(P5[b].mean()), "frac5": float(F5[b].mean()), "n": int(len(b))} for b in b5]}
        r["H3"] = bool(bias_ci[0] >= -0.25 and bias_ci[1] <= 0.25 and slope_ci[0] <= 1 <= slope_ci[1])
        r["corr"] = {"spearman": spearman(E, Hm), "spearman_ci": ci(lambda ix: spearman(E[ix], Hm[ix]), draws[:2000]),
                     "pearson": float(np.corrcoef(E, Hm)[0, 1]), "pearson_ci": ci(lambda ix: float(np.corrcoef(E[ix], Hm[ix])[0, 1]), draws[:2000])}
        # controls
        prng = np.random.default_rng(SEED)
        perm = []
        for _ in range(1000):
            Pj = {}
            for s in ("old", "new"):
                ss = [it for it in il if items[it]["set"] == s]
                sh = prng.permutation(len(ss))
                Pj.update({ss[i]: J[ss[sh[i]]] for i in range(len(ss))})
            perm.append(np.mean([hist_losses(Pj[it], items[it]["rats"])[0] for it in il]) - HC[:, 0].mean())
        orc = np.array([hist_losses(norm(item_hist(items[it]["rats"])), items[it]["rats"]) for it in il])
        r["controls"] = {"perm_dRPS_mean": float(np.mean(perm)), "perm_dRPS_p2.5": float(np.percentile(perm, 2.5)),
                         "perm_frac_le_observed": float(np.mean(np.array(perm) <= r["hist"]["RPS"]["delta"])),
                         "oracle_in_sample_RPS": float(orc[:, 0].mean())}
    # human rating-level spearman reference
    a_, b_ = [], []
    for it, d in items.items():
        for j, rr in enumerate(d["rats"]):
            o = d["rats"][:j] + d["rats"][j + 1:]
            a_.append(np.mean(o)); b_.append(rr)
    res["human_loo_mean_vs_heldout_spearman_rating_level"] = spearman(a_, b_)
    (out / f"analysis50_stage{a.stage}.json").write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps({k: {x: v.get(x) for x in ("H1", "H2", "H2_better_than_human", "H3")} for k, v in res["arms"].items()}, indent=1))


if __name__ == "__main__":
    main()

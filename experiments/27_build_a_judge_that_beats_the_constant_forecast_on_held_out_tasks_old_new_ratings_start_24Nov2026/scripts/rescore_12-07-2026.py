"""Experiment 27 re-score (Mon 12-07-2026): the frozen config (F8, alpha 0, mix 0) on the same 20 test tasks with ratings re-read from the Sheets.
CPU only, no model calls, no selection. Variant A: calibration coefficients and constants exactly as fitted on 11-24 ratings (train+val), scored against the new test ratings.
Variant B: same config refit by CE on train+val with the new ratings (no re-tuning). Check: variant A with the old ratings must give the 11-24 numbers.
Run: python rescore_12-07-2026.py --old ../data_11-24-2026 --new ../data_12-07-2026 --h3 H3_TV H3_TEST --search ../results/search_log_11-24-2026.json --out ../results/rescore_12-07-2026.json
"""
import argparse, json, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from judgelib import *
ap = argparse.ArgumentParser()
ap.add_argument("--old", required=True); ap.add_argument("--new", required=True); ap.add_argument("--h3", nargs="*", default=[])
ap.add_argument("--search", required=True); ap.add_argument("--out", required=True); ap.add_argument("--draws", type=int, default=10000)
a = ap.parse_args()
sel = json.load(open(a.search))["selected"]
D0 = load(a.old, a.h3, True); D1 = load(a.new, a.h3, True)
assert (D0["task"] == D1["task"]).all() and (D0["split"] == D1["split"]).all() and [r["item"] for r in D0["rows"]] == [r["item"] for r in D1["rows"]]
fit = np.where(D0["split"] != "test")[0]; te = np.where(D0["split"] == "test")[0]
tasks = D0["task"][te]; sets = D0["set"][te]


def preds_for(Dfit, Dte):
    if sel["kind"] == "direct":
        mod = Direct().fit(Dfit, fit)
    else:
        mod = Ordinal(FEATS[sel["feature_set"]], sel["alpha"], sel["mix"]).fit(Dfit, fit)
    p = {"FINAL_judge": mod.predict(Dte, te)}
    cs = {s: marginal(Dfit["C"][fit][Dfit["set"][fit] == s]) for s in ("old", "new")}
    p["BASE_constant_per_set"] = np.array([cs[s] for s in sets])
    p["BASE_constant_pooled"] = np.tile(marginal(Dfit["C"][fit]), (len(te), 1))
    p["BASE_uniform"] = np.full((len(te), 6), 1 / 6)
    p["BASE_H2_raw_astra_opus"] = Dte["H2raw"][te]
    p["BASE_edit_distance_calibrated"] = Ordinal(FEATS["F5_edit"], 1.0, 0.0).fit(Dfit, fit).predict(Dte, te)
    return p


def evaluate(P, preds, draws):
    M = {k: metrics_rows(P, Q) for k, Q in preds.items()}
    res = {}
    for sub in ("pooled", "old", "new"):
        ix = np.arange(len(te)) if sub == "pooled" else np.where(sets == sub)[0]

        def fn(idx, ix=ix):
            j = ix[idx]; o = {}
            for k in preds:
                for m in ("RPS", "CE", "TVD"):
                    o[f"{k}|{m}"] = M[k][m][j].mean()
            for base in ("BASE_constant_per_set", "BASE_H2_raw_astra_opus"):
                for m in ("RPS", "CE", "TVD"):
                    o[f"DIFF_FINAL_minus_{base}|{m}"] = M["FINAL_judge"][m][j].mean() - M[base][m][j].mean()
            return o
        point, ci, _ = boot(tasks[ix], fn, draws)
        table = {}
        for k in preds:
            sp, pe = corr(preds[k][ix], P[ix])
            table[k] = {m: {"point": float(point[f"{k}|{m}"]), "ci95": ci[f"{k}|{m}"]} for m in ("RPS", "CE", "TVD")}
            table[k].update(spearman=sp, pearson=pe)
        res[sub] = {"n_artifacts": int(len(ix)), "n_tasks": int(len(set(tasks[ix]))), "metrics": table,
                    "paired_differences": {k: {"point": float(point[k]), "ci95": ci[k]} for k in point if k.startswith("DIFF_")}}
    return res


out = {"selected": sel}
p0 = preds_for(D0, D0)
out["check_old_ratings_A"] = evaluate(D0["P"][te], p0, a.draws)
out["A_frozen_coefficients_new_ratings"] = evaluate(D1["P"][te], p0, a.draws)
out["B_refit_new_ratings"] = evaluate(D1["P"][te], preds_for(D1, D1), a.draws)
out["n_test_artifacts"] = int(len(te)); out["n_test_tasks"] = int(len(set(tasks)))
out["test_artifacts_with_changed_ratings"] = int(sum(D0["rows"][i]["ratings"] != D1["rows"][i]["ratings"] for i in te))
out["train_val_artifacts_with_changed_ratings"] = int(sum(D0["rows"][i]["ratings"] != D1["rows"][i]["ratings"] for i in fit))
json.dump(out, open(a.out, "w"), indent=1)
for v in ("check_old_ratings_A", "A_frozen_coefficients_new_ratings", "B_refit_new_ratings"):
    print("#####", v)
    for sub, s in out[v].items():
        print("==", sub, s["n_tasks"], "tasks", s["n_artifacts"], "artifacts")
        for k, t in s["metrics"].items():
            print(f'{k:32s} RPS {t["RPS"]["point"]:.4f} [{t["RPS"]["ci95"][0]:.4f},{t["RPS"]["ci95"][1]:.4f}]  CE {t["CE"]["point"]:.3f} [{t["CE"]["ci95"][0]:.3f},{t["CE"]["ci95"][1]:.3f}]  TVD {t["TVD"]["point"]:.3f} [{t["TVD"]["ci95"][0]:.3f},{t["TVD"]["ci95"][1]:.3f}] | rho {t["spearman"]:.2f} r {t["pearson"]:.2f}')
        for k, t in s["paired_differences"].items():
            print(f"  {k}: {t['point']:+.4f} [{t['ci95'][0]:+.4f},{t['ci95'][1]:+.4f}]")

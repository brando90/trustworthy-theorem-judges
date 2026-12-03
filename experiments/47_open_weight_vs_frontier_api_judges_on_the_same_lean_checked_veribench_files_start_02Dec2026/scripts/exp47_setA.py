"""Exp 47 H3: H1's pairwise rule (open minus frontier ensemble, Y_admit) on Set A only, reusing Exp 46's frozen
load/scores/boot code unchanged. Writes ../results/exp47_setA.json. Usage: python3 exp47_setA.py"""
import json, sys, pathlib
import numpy as np
E46 = next(pathlib.Path(__file__).resolve().parents[2].glob("46_validate_frontier_*"))
sys.path.insert(0, str(E46 / "scripts"))
import analyze as A
from common46 import FRONTIER, OPEN_WEIGHT

items, P, unparsed = A.load()
y = np.array([int(r["passes_gate_kernel"]) for r in items]).astype(float)
m = np.array([r["set"] == "A" for r in items]); its = [r for r, k in zip(items, m) if k]
out = {"n_items": int(m.sum()), "completeness_setA": {a: 1 - sum(i.startswith("A__") for i in unparsed[a]) / m.sum() for a in OPEN_WEIGHT}}
for o in OPEN_WEIGHT:
    for f in FRONTIER + [A.ENS]:
        so, sf = A.scores(P[o]["admit"][m], y[m]), A.scores(P[f]["admit"][m], y[m])
        out[f"{o} minus {f}"] = A.boot(its, {k: so[k] - sf[k] for k in so})
p = pathlib.Path(__file__).resolve().parents[1] / "results"; p.mkdir(exist_ok=True)
json.dump(out, open(p / "exp47_setA.json", "w"), indent=1)
for k, v in out.items():
    if "minus" in k and "ensemble" in k: print(k, {kk: round(vv["est"], 4) for kk, vv in v.items()}, "RPS CI", round(v["RPS"]["lo"], 4), round(v["RPS"]["hi"], 4))
print(out["completeness_setA"])

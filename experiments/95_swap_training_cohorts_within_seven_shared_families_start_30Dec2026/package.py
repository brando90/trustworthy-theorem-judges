"""Build a reproducible supplement from aggregate features and pinned code only."""
import inspect
import io
import json
import re
import zipfile
from pathlib import Path

import swaps
import fit
import analyze
import lib29
import numpy as np

HERE, PREV = swaps.HERE, swaps.PREV
C = fit.candidate
PAPER = fit.BASE.parent / "paper_latex/ICML_2027_Trustworthy_Judges"


def numeric_inputs(d):
    # Preserve sort order, without exposing names, code, raw text, or rater records.
    data = {k: d[k] for k in ("set", "C", "lp", "x", "isnew", "average", *C.MODAL_FEATURES)}
    for k in ("family", "task", "item"):
        data[k] = np.unique(d[k], return_inverse=True)[1].reshape(-1)
    out = io.BytesIO()
    np.savez_compressed(out, **data)
    return out.getvalue()


def src(*objects):
    return "\n\n".join(inspect.getsource(obj) for obj in objects) + "\n"


def modules():
    """Export only the numerical estimators that are actually used."""
    dl = C.dl
    prefix = 'from __future__ import annotations\nimport numpy as np\nfrom scipy import optimize\nEPS = 1e-6\n'
    dist = (prefix + 'GRID = np.arange(6, dtype=float)\nU_LIN = (GRID - 2.5) / 2.5\nU_QUAD = U_LIN**2\n'
            + src(dl.smooth, dl.softmax, dl.MKCalibrator))
    lib = (prefix + 'OBJECTIVES = ("ce", "rps")\n'
           + src(lib29.smooth, lib29.marginal, lib29.ce, lib29.rps, lib29.Ordinal))
    cand = (prefix + 'import hashlib\nimport dist as dl\nimport lib29\n'
            + 'MODAL_SPEC = ' + repr(C.MODAL_SPEC) + '\nFG8_SPEC = ' + repr(C.FG8_SPEC) + '\n'
            + src(C.TrackedMK, C.fit_fg8) + """
def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fit_config(data, idx, spec):
    assert spec == MODAL_SPEC
    return lib29.Ordinal(spec["features"], spec["alpha"], spec["mix"],
                         spec["objective"], spec["const_mode"]).fit(data, idx)
""")
    f = (PREV / "fit.py").read_text()
    f = f[:f.index("BASE =")] + '''
import candidate
from lib29 import marginal, rps
SOURCES = ("old", "new")
HEADS = ("ordinal", "distributional")
N_DRAWS = 20
N_FAMILIES = 25

def load():
    with np.load(HERE / "inputs.npz", allow_pickle=False) as bundle:
        d = dict(bundle)
    d["P"] = d["C"] / d["C"].sum(axis=1, keepdims=True)
    assert d["C"].sum() == 445 and len(d["P"]) == 175
    return d

''' + src(fit.check_q, fit.cells, fit.fit_cell, fit.controls)
    s = (HERE / "swaps.py").read_text()
    s = s[:s.index("BASE =")] + s[s.index("import fit\n"):s.index('if __name__')]
    a = (PREV / "analyze.py").read_text()
    a = a[:a.index("def read(")] + a[a.index("def cost("):a.index("def analyze(")]
    return {"dist.py": dist, "lib29.py": lib, "candidate.py": cand, "fit.py": f,
            "swaps.py": s, "analyze.py": a}


REPLAY = '''"""Run python3 -I verify.py in the extracted directory."""
import sys
from pathlib import Path
import json
import tempfile

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import fit, analyze, swaps
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
d = fit.load()
fit.controls(d)
expected = json.loads((BASE / "expected.json").read_text())
panels = {}
flags = []
for i, (_, source, draw, tr, te) in enumerate(fit.cells(d)):
    q, ok1, ok2 = fit.fit_cell(d, tr, te)
    flags.append((ok1, ok2))
    if draw >= 0:
        for arm in ("same", "other"):
            arr = panels.setdefault(arm, np.full((20,175,3,6),np.nan))
            keep = (d["set"][te] == source) == (arm == "same")
            arr[draw,te[keep]] = q[keep]
    else:
        for arm in (("pooled",) if source == "pooled" else ("same","other")):
            keep = np.ones(len(te),dtype=bool) if arm == "pooled" else (d["set"][te] == source) == (arm == "same")
            arr = panels.setdefault("full_"+arm, np.full((1,175,3,6),np.nan))
            arr[0,te[keep]] = q[keep]
    if i % 215 == 214:
        print(2*(i+1), "fits complete", flush=True)
assert len(flags) == 1075
print("Converged ordinal, distributional:", np.sum(flags,axis=0))
forecasts = {"average": d["average"][None]}
for k, q in panels.items():
    fit.check_q(q)
    key = k if k.startswith("full_") else "matched_"+k
    for ix, method in enumerate(analyze.METHODS):
        forecasts[key+"_"+method] = q[:,:,ix]
first = analyze.contrasts(d, forecasts)
for k,q in forecasts.items():
    out = analyze.metrics(q,d["P"],d["family"])
    np.testing.assert_allclose(out["family_rps"],expected["scores"][k],atol=1e-6,rtol=0)
with tempfile.TemporaryDirectory() as tmp:
    swaps.fit_all(d,Path(tmp))
    follow = swaps.evaluate(d,Path(tmp))
for current, ref, central, ci in [(first, "matched", "estimate","interval9875"),
                                   (follow["contrasts"], "swaps", "mean","interval975")]:
    assert current.keys() == expected[ref].keys()
    for k,row in current.items():
        actual = [row[central],*row["interval95"],*row[ci]]
        print(k, actual)
        np.testing.assert_allclose(actual,expected[ref][k],atol=1e-6,rtol=0)
assert np.sum(flags,axis=0).tolist() == [622,1075] and follow["converged"] == 2560
print("All six contrasts, intervals, aggregate scores and optimizer counts reproduced.")
'''


def build():
    data = modules()
    data["verify.py"] = REPLAY
    s = json.loads((PREV/"summary.json").read_text())
    expected = {"scores": {k: v["family_rps"] for k,v in s["metrics"]["all"].items()}}
    for key, folder, point, ci in [("matched",PREV,"estimate","interval9875"), ("swaps",HERE,"mean","interval975")]:
        cs = json.loads((folder/"summary.json").read_text())["contrasts"]
        expected[key] = {k:[v[point], *v["interval95"], *v[ci]] for k,v in cs.items()}
    data["expected.json"] = json.dumps(expected, indent=2) + "\n"
    data["inputs.npz"] = numeric_inputs(fit.load())
    data["README.txt"] = """Training cohorts and specification coverage ratings

Run python3 -I verify.py after extracting this directory. No network, keys, model
calls or compiler required. Tested with Python 3.11.6, NumPy 2.2.6 and SciPy 1.16.3.
Expect several minutes on one CPU thread. The replay refits from cached features.
Finite-difference optimization can vary across numerical libraries or processors.
A changed optimizer count or discrepancy above 0.000001 is reported as a failure.

inputs.npz contains 175 anonymous files in row order. C is the per-file count
in each rating category 0 to 5 (445 ratings). Item, task and family indices
retain the ordering used for randomization. The two sets are old and new.
average is the arithmetic comparator. lp holds the three centered log forecasts
and x the eight distributional model features. The remaining numeric inputs
supply the ordinal fit. No individual rater identifiers or raw prompts are included.

The first design uses 20 sampled training sets of 12 families per source for
each excluded family. The second uses all 128 source assignments in each of
20 draws on the seven shared families. Only the latter uses equal cohort weights.
See the extended supplement for details and limitations. This code covers the
two training-cohort analyses only. It does not regenerate human or model inputs.
"""
    with zipfile.ZipFile(PAPER/"training_cohorts.zip", "w") as archive:
        for name, content in sorted(data.items()):
            if isinstance(content,str):
                assert not re.search(r"(?i)brando|miranda|stanford|github|/users/|@gmail|https?://",content)
            archive.writestr(zipfile.ZipInfo(name), content, compress_type=zipfile.ZIP_DEFLATED)


if __name__ == "__main__":
    build()

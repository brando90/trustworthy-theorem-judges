"""Execute the matched-source experiment. No generative inference or reserved data."""
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import sys
import time

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import scipy

HERE = Path(__file__).resolve().parent
BASE = next(p / "experiments" for p in HERE.parents if (p / "experiments/README.md").is_file())
(E39,) = BASE.glob("39_*")
(E89,) = (BASE / "archive").glob("89_*")
sys.path[:0] = [str(E39 / "scripts"), str(E89)]
import fit_production_candidate as candidate
import family
from lib29 import marginal, rps

SOURCES = ("old", "new")
HEADS = ("ordinal", "distributional")
N_DRAWS = 20
N_FAMILIES = 25


def norm(v):
    p = np.maximum(np.array(v, dtype=float), 0.001)
    return p / p.sum()


def check_q(q):
    if not (q.shape[-1] == 6 and np.isfinite(q).all() and q.min() > 0
            and np.max(np.abs(q.sum(axis=-1) - 1)) < 1e-10):
        raise ValueError("Invalid forecast")


def load():
    for path, digest in candidate.PINS.values():
        family.verify(path, digest)
    data = candidate.load_artifacts("all")
    bundle = candidate.de.load_bundle(include_test=True, require_complete=True)
    index = {name: i for i, name in enumerate(bundle["item"])}
    assert len(index) == len(set(data["item"])) == len(data["item"]) == bundle["n"] == 175
    order = [index[name] for name in data["item"]]
    for key in ("task", "set", "P", "C"):
        np.testing.assert_array_equal(np.asarray(bundle[key])[order], data[key])
    mapping = family.families()
    assert set(mapping) == set(data["task"]) and data["C"].sum() == 445
    data["family"] = np.array([mapping[t] for t in data["task"]])
    assert [sum(data["set"] == s) for s in SOURCES] == [75, 100]
    lp, x = candidate.build_lp_and_x(bundle, candidate.FG8_DKEYS, candidate.FG8_FKEYS)
    data["lp"], data["x"] = lp[order], x[order]
    assert np.isfinite(data["x"]).all() and np.isfinite(data["lp"]).all()
    lanes = []
    for lane in ("agy_argon", "agy_opus", "codex_astra"):
        path = candidate.de.RES_DIR / f"h4_{lane}_11-26-2026.jsonl"
        records = {}
        for line in path.read_text().splitlines():
            if line.strip():
                row = json.loads(line)
                if row.get("status") == "ok":
                    records[row["id"]] = norm(row["parsed"]["probs"])
        lanes.append(np.stack([records[item] for item in data["item"]]))
    data["average"] = np.stack([norm(p) for p in np.mean(lanes, axis=0)])
    check_q(data["average"])
    return data


def cells(d):
    """Row IDs are the zero-based indices in the pinned Experiment 29 CSV."""
    names = sorted(set(d["family"]))
    assert len(names) == N_FAMILIES
    for f, held in enumerate(names):
        test = np.flatnonzero(d["family"] == held)
        pool = np.flatnonzero(d["family"] != held)
        for s, source in enumerate(SOURCES):
            eligible = pool[d["set"][pool] == source]
            groups = sorted(set(d["family"][eligible]))
            assert len(groups) >= 12
            for draw in range(N_DRAWS):
                rng = np.random.default_rng([20261230, f, s, draw])
                train = []
                for group in rng.choice(groups, 12, replace=False):
                    rows = eligible[d["family"][eligible] == group]
                    task = rng.choice(sorted(set(d["task"][rows])))
                    choices = sorted(rows[d["task"][rows] == task], key=d["item"].__getitem__)
                    train.extend(rng.choice(choices, 3, replace=False))
                tr = np.array(sorted(train))
                assert len(set(tr)) == 36 and len(set(d["family"][tr])) == 12
                assert len(set(d["task"][tr])) == 12 and held not in d["family"][tr]
                yield f, source, draw, tr, test
            yield f, source, -1, eligible, test
        yield f, "pooled", -1, pool, test


def fit_cell(d, tr, te):
    m = candidate.fit_config(d, tr, candidate.MODAL_SPEC)
    q1 = m.predict(d, te, 1.0)
    model = candidate.fit_fg8(d["lp"][tr], d["x"][tr], d["isnew"][tr], d["P"][tr])
    q2 = model.predict(d["lp"][te], d["x"][te], d["isnew"][te])
    q0 = np.tile(marginal(d["C"][tr]), (len(te), 1))
    out = np.stack([q1, q2, q0], axis=1)
    check_q(out)
    return out, int(m.optimizer_success), int(model.optimizer_success)


def controls(d):
    endpoint = np.eye(6)[[0, 5]]
    np.testing.assert_allclose(rps(endpoint, endpoint), 0)
    np.testing.assert_allclose(rps(endpoint, endpoint[::-1]), 1)
    # Half the mass on each endpoint has loss 1/4 at either endpoint.
    np.testing.assert_allclose(rps(endpoint, np.full((2, 1), 0.5) * endpoint.sum(0)), 0.25)
    # Trace the first real file through the direct indicator definition.
    y = np.repeat(np.arange(6), d["C"][0].astype(int))
    cdf = d["average"][0].cumsum()[:5]
    errors = [(cdf[k] - (j <= k))**2 for j in y for k in range(5)]
    np.testing.assert_allclose(np.mean(errors), rps(d["P"][0], d["average"][0]))
    assert len(list(cells(d))) == 1075


def execute(dest):
    d = load()
    controls(d)
    print("Verified pinned inputs, 175 files, 445 ratings, 25 families and 1,075 designs.", flush=True)
    record = {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
              "seed": 20261230, "draws": N_DRAWS, "fit_script": candidate.sha256(HERE / "fit.py"),
              "inputs": {p.name: value for p, value in candidate.PINS.values()}}
    dest.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    failures = np.zeros(2, dtype=int)
    with (dest / "fits.csv").open("w") as fits, (dest / "predictions.csv").open("w") as pred:
        fw, pw = [csv.writer(h, lineterminator="\n") for h in (fits, pred)]
        fw.writerow(["fit", "family", "source", "draw", "train_rows", "ratings", *HEADS])
        pw.writerow(["fit", "row", *[f"{m}_{k}" for m in (*HEADS, "constant") for k in range(6)]])
        for i, (f, source, draw, tr, te) in enumerate(cells(d)):
            q, ok1, ok2 = fit_cell(d, tr, te)
            fw.writerow([i, f, source, draw, " ".join(map(str, tr)), int(d["C"][tr].sum()), ok1, ok2])
            for row, v in zip(te, q):
                pw.writerow([i, row, *map(float, v.ravel())])
            failures += [1 - ok1, 1 - ok2]
            if source == "pooled":
                fits.flush()
                pred.flush()
                print(f"{f+1}/25 families, {2*(i+1)} fits, nonconvergence {failures.tolist()}", flush=True)
    record["elapsed_seconds"] = round(time.monotonic() - start, 3)
    record["receipts"] = {k: candidate.sha256(dest / k) for k in ("fits.csv", "predictions.csv")}
    (dest / "run.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    execute(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE)

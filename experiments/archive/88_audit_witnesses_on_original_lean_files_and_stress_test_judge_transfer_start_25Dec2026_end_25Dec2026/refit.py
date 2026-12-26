"""Exhaustive source and target task deletion for Experiment 87.

Run python3 refit.py --self-test for synthetic checks, python3 refit.py for the
full diagnostic. The latter makes 5,408 primary optimizer calls (52 source
panels x 26 fits x 4 optimizations), plus any solver fallbacks. Allow a few
CPU minutes on four workers, depending on hardware and library versions.
All trials reuse opened cohorts. Ranges describe sensitivity, not uncertainty
intervals from independent replicates.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
for key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[key] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = next(d for d in HERE.parents if (d / "experiments/README.md").is_file())
(EXP87,) = (ROOT / "experiments/archive").glob("87_*")
PINS = {
    "analyze.py": "7fab85ca236125e70428c364500ce335baae04e1b46b0f5c03ac38fbc43f9ffe",
    "inputs.sha256": "6c013af33678a9c95df585bd9787b6208c9ffa62bf16b86f752b103dda435f78",
    "summary.json": "a3b9ca3bdd301dacbbf5c73c602748d5d81c3faa91ee9effc0a9a8062a541a8b",
}
METHODS = ("M4_rps", "M2_pearson_recal", "mixture")
PAIRS = (("M4_rps", "average"), ("M4_rps", "M2_pearson_recal"), ("mixture", "average"))
TOL = 1e-12


def check_hash(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Input changed: {path.relative_to(ROOT)}")


# Pin the helper code before executing it. The synthetic test needs no forecasts.
for name, digest in PINS.items():
    if name != "summary.json":
        check_hash(EXP87 / name, digest)
manifest = {}
for line in (EXP87 / "inputs.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    assert name not in manifest
    manifest[name] = digest
for number in (72, 78):
    (script,) = (ROOT / "experiments").glob(f"{number}_*/scripts/run_exp{number}.py")
    check_hash(script, manifest[str(script.relative_to(ROOT))])
spec = importlib.util.spec_from_file_location("experiment87", EXP87 / "analyze.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
base = audit.base
assert base.LAM_GRID == [0.0, 0.01, 0.1, 1.0, 10.0]


def dataset():
    items, forecasts, sources = base.load_exp50()
    assert len(sources) == 7
    for source in sources.values():
        assert source["sha256"] == manifest[source["path"]]
    ids = sorted(items)
    tasks, folds, cohort = (
        np.array([items[i][k] for i in ids]) for k in ("task", "fold", "set")
    )
    ratings = [items[i]["rats"] for i in ids]
    assert len(ids) == 175 and len(set(tasks)) == 50
    assert all(len(set(folds[tasks == t])) == 1 for t in tasks)
    for label, files, ratings_n in (("old", 75, 195), ("new", 100, 254)):
        mask = cohort == label
        assert mask.sum() == files and len(set(tasks[mask])) == 25
        assert sum(len(ratings[i]) for i in np.flatnonzero(mask)) == ratings_n
        assert set(Counter(tasks[mask]).values()) == {files // 25}
        assert all(len(set(tasks[mask & (folds == j)])) == 5 for j in range(5))
    h = audit.hist(ratings)
    p = {k: audit.prob([v[i] for i in ids]) for k, v in forecasts.items()}
    assert abs(audit.losses(p["set_aware_const"], h).mean() - 0.11861218) < 1e-8
    components = [p[k] for k in ("A_argon", "A_opus", "A_astra")]
    grid = np.arange(6)
    mu = np.column_stack([q @ grid for q in components])
    std = np.column_stack(
        [
            np.sqrt((q * (grid - m[:, None]) ** 2).sum(1))
            for q, m in zip(components, mu.T)
        ]
    )
    return (
        tasks,
        folds,
        cohort,
        ratings,
        h,
        components,
        np.column_stack([mu, std]),
        p["A_ensemble"],
    )


def select(risk):
    assert np.isfinite(risk).all()
    return base.LAM_GRID[next(i for i, r in enumerate(risk) if r <= min(risk) + TOL)]


def omit_targets(delta, tasks):
    """File-weighted mean after dropping each whole target task, in lexical order."""
    labels, ix = np.unique(tasks, return_inverse=True)
    totals = np.bincount(ix, weights=delta)
    keep = len(delta) - np.bincount(ix)
    assert (keep > 0).all()
    return (delta.sum() - totals) / keep


def solve(case):
    src, omitted, data = case
    tasks, folds, cohort, ratings, h, components, x, average = data
    train, test = cohort == src, cohort != src
    if omitted is not None:
        assert omitted in tasks[train]
        train &= tasks != omitted
    assert not set(tasks[train]) & set(tasks[test])
    assert len(set(tasks[train])) == 25 - int(omitted is not None)
    f, y = h.cumsum(1)[:, :-1], h @ np.arange(6)
    choices, calls, warnings = {}, Counter(), []
    preds = {"average": average[test]}
    original = base.minimize

    # The legacy fit_solve return flag can hide failed optimizations. Record
    # every actual termination, including fallback, in this process only.
    def tracked(*args, **kwargs):
        result = original(*args, **kwargs)
        algorithm = kwargs["method"]
        calls[algorithm] += 1
        if not result.success:
            warnings.append([method, lam, fold, algorithm, str(result.message)])
        return result

    def fit(a, b):
        assert not (a & b).any() and not (a & ~train).any()
        assert not set(tasks[a]) & set(tasks[b])
        if method == "mixture":
            return audit.prob(
                base.fit_predict_family_A(
                    [q[a] for q in components],
                    h[a],
                    f[a],
                    y[a],
                    [q[b] for q in components],
                    "M4_rps",
                    lam,
                )
            )
        return audit.prob(
            base.fit_predict_family_B(x[a], h[a], f[a], y[a], x[b], method, lam)
        )

    base.minimize = tracked
    try:
        for method in METHODS:
            risk = []
            for lam in base.LAM_GRID:
                val = np.full(h.shape, np.nan)
                for fold in range(5):
                    a, b = train & (folds != fold), train & (folds == fold)
                    assert len(set(tasks[b])) in (4, 5)
                    val[b] = fit(a, b)
                # Pool files rather than equally weighting now unequal folds.
                risk.append(audit.losses(audit.prob(val[train]), h[train]).mean())
            lam = select(risk)
            choices[method] = dict(penalty=lam, validation_rps=risk)
            fold = "refit"
            preds[method] = fit(train, test)
    finally:
        base.minimize = original
    assert calls["L-BFGS-B"] == 104
    losses = {}
    test_ratings = [ratings[i] for i in np.flatnonzero(test)]
    for name, q in preds.items():
        q = audit.prob(q)
        losses[name] = audit.losses(q, h[test])
        np.testing.assert_allclose(
            losses[name], base.rps_rating_level(q, test_ratings), atol=TOL, rtol=0
        )
    output = {}
    for a, b in PAIRS:
        d = losses[a] - losses[b]
        removed = omit_targets(d, tasks[test])
        brute = [d[tasks[test] != t].mean() for t in np.unique(tasks[test])]
        np.testing.assert_allclose(removed, brute, atol=TOL, rtol=0)
        output[f"{a} - {b}"] = (d.mean(), removed)
    return dict(
        source=src,
        omitted=omitted,
        choices=choices,
        calls=dict(calls),
        warnings=warnings,
        rps={k: v.mean() for k, v in losses.items()},
        differences=output,
    )


def describe(values, reference, sources, targets):
    values = np.asarray(values)
    assert values.shape == (len(sources), len(targets)) and np.isfinite(values).all()

    def where(index):
        i, j = np.unravel_index(index, values.shape)
        return dict(value=values[i, j], source=sources[i], target=targets[j])

    negative = int((values < -TOL).sum())
    positive = int((values > TOL).sum())
    tied = int(values.size - positive - negative)
    assert abs(reference) > TOL
    reversals = positive if reference < 0 else negative
    return dict(
        count=values.size,
        minimum=where(values.argmin()),
        maximum=where(values.argmax()),
        negative=negative,
        positive=positive,
        ties=tied,
        sign_reversals=reversals,
        same_strict_sign=(reversals + tied == 0),
    )


def summarize(rows, target_tasks, anchor):
    full, *deleted = rows
    source_tasks = [row["omitted"] for row in deleted]
    assert full["omitted"] is None and len(set(source_tasks)) == len(deleted) == 25
    assert len(set(target_tasks)) == len(target_tasks) == 25
    assert not set(source_tasks) & set(target_tasks)
    assert {k: v["penalty"] for k, v in full["choices"].items()} == {
        k: anchor["choices"][k]["penalty"] for k in METHODS
    }
    for k in METHODS:
        np.testing.assert_allclose(
            full["choices"][k]["validation_rps"],
            anchor["choices"][k]["validation_rps"],
            atol=1e-8,
            rtol=0,
        )
    for k, rps in full["rps"].items():
        np.testing.assert_allclose(rps, anchor["scores"][k]["rps"], atol=1e-8, rtol=0)
    contrasts = {}
    for key, (point, target) in full["differences"].items():
        expected = anchor["contrasts"][key]
        np.testing.assert_allclose(
            [point, target.min(), target.max()],
            [expected["mean"], *expected["drop_one_range"]],
            atol=1e-8,
            rtol=0,
        )
        source = np.array([r["differences"][key][0] for r in deleted])
        both = np.stack([r["differences"][key][1] for r in deleted])
        contrasts[key] = dict(
            full=point,
            source_only=describe(source[:, None], point, source_tasks, [None]),
            target_only=describe(target[None, :], point, [None], target_tasks),
            joint=describe(both, point, source_tasks, target_tasks),
        )
    source_runs = []
    for row in deleted:
        source_runs.append(
            dict(
                omitted=row["omitted"],
                rps=row["rps"],
                penalty={k: v["penalty"] for k, v in row["choices"].items()},
                joint_range={
                    key: [v.min(), v.max()]
                    for key, (_, v) in row["differences"].items()
                },
            )
        )
    return dict(
        full_rps=full["rps"],
        full_choices=full["choices"],
        penalty_switches={
            k: sum(
                r["penalty"][k] != full["choices"][k]["penalty"] for r in source_runs
            )
            for k in METHODS
        },
        contrasts=contrasts,
        source_runs=source_runs,
        optimizer_calls=dict(sum((Counter(r["calls"]) for r in rows), Counter())),
        optimizer_warnings=[[r["omitted"], *w] for r in rows for w in r["warnings"]],
    )


def checks():
    audit.checks()
    assert select([1.0, 1.0 - 0.5e-12, 2.0, 3.0, 4.0]) == 0.0
    assert select([1.0, 1.0 - 2e-12, 2.0, 3.0, 4.0]) == 0.01
    np.testing.assert_allclose(
        omit_targets(np.array([1.0, 2.0, 3.0, 4.0]), ["b", "a", "b", "c"]),
        [8 / 3, 3, 2],
        atol=TOL,
        rtol=0,
    )
    r = describe([[-1.0, 0.0], [2.0, 3.0]], -1.0, ["a", "b"], ["c", "d"])
    assert r["ties"] == 1 and r["sign_reversals"] == 2 and not r["same_strict_sign"]
    assert r["maximum"] == {"source": "b", "target": "d", "value": 3.0}


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    args = parser.parse_args()
    checks()
    print("Synthetic tests passed", flush=True)
    if args.self_test:
        return
    check_hash(EXP87 / "summary.json", PINS["summary.json"])
    for name, digest in manifest.items():
        check_hash(ROOT / name, digest)
    previous = json.loads((EXP87 / "summary.json").read_text())["transfer"]
    data = dataset()
    tasks, _, cohort = data[:3]
    names = {s: sorted(set(tasks[cohort == s].tolist())) for s in ("old", "new")}
    results = dict(
        experiment87_sha256=PINS,
        manifest_entries=len(manifest),
        tie_tolerance=TOL,
        penalties=base.LAM_GRID,
    )
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for src, dst in (("old", "new"), ("new", "old")):
            key = f"{src}_to_{dst}"
            cases = [(src, omitted, data) for omitted in [None, *names[src]]]
            rows = []
            for i, row in enumerate(pool.map(solve, cases), 1):
                rows.append(row)
                if i == 1 or i % 5 == 0 or i == len(cases):
                    print(f"{key} source panels {i}/{len(cases)}", flush=True)
            results[key] = summarize(rows, names[dst], previous[key])
    (HERE / "refit.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )
    print("Full case matched Experiment 87. All deletion checks passed.", flush=True)


if __name__ == "__main__":
    main()

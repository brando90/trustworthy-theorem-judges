"""Experiment 89. Reproduce the full Experiment 87 transfer before any restriction.

Run python3 family.py with the Experiment 87 environment. Output is aggregate.
The family map comes directly from the dated Experiment 02 amendment.
"""
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in (*HERE.parents, Path.cwd(), *Path.cwd().parents)
            if (p / "experiments/README.md").is_file())
SEED, DRAWS = 20261226, 10_000
PINS = {
    "analyze.py": "7fab85ca236125e70428c364500ce335baae04e1b46b0f5c03ac38fbc43f9ffe",
    "inputs.sha256": "6c013af33678a9c95df585bd9787b6208c9ffa62bf16b86f752b103dda435f78",
    "summary.json": "a3b9ca3bdd301dacbbf5c73c602748d5d81c3faa91ee9effc0a9a8062a541a8b",
}
AMENDMENT = "PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md"
AMENDMENT_HASH = "ebe67dd3c7b3c7fe2d8dec282b7a227623d452816f3aebcfe4ccb26f287ed4a0"


def home(number):
    base = ROOT / "experiments"
    (result,) = [p for d in (base, base / "archive") for p in d.glob(f"{number}_*")]
    return result


def verify(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Frozen input changed: {path.name}")


def families():
    """Map all 50 task labels to family names, using task labels for singletons."""
    path = home("02") / AMENDMENT
    verify(path, AMENDMENT_HASH)
    section = path.read_text().split("### 1.1 ")[1].split("### 1.2 ")[0]
    names = set()
    for cohort in ("Old", "New"):
        line = next(s for s in section.splitlines() if s.startswith("**" + cohort))
        tasks = set(re.findall(r"`([^`]+)`", line.split("):**", 1)[1]))
        assert len(tasks) == 25 and names.isdisjoint(tasks)
        names.update(tasks)
    grouped = {}
    for line in section.split("| --- | --- |")[1].strip().splitlines():
        _, label, members, _ = line.split("|")
        for name in re.findall(r"`([^`]+)`", members):
            assert name in names and name not in grouped
            grouped[name] = label.strip()
    assert sorted(Counter(grouped.values()).values()) == [2, 2, 2, 3, 4, 5, 5, 10]
    result = {t: grouped.get(t, t) for t in sorted(names)}
    assert len(result) == 50 and len(set(result.values())) == 25
    return result


def paired(values, groups):
    """Bootstrap and delete whole families. Total loss divided by total files."""
    values = np.asarray(values, float)
    assert values.ndim == 1 and len(values) > 0
    _, ix = np.unique(groups, return_inverse=True)
    totals = np.bincount(ix, weights=values)
    files = np.bincount(ix)
    n = len(files)
    assert len(values) == len(groups) and np.isfinite(values).all()
    if n == 1:
        return dict(mean=float(np.mean(values)), ci95=None, drop_one_range=None)
    draw = np.random.default_rng(SEED).integers(n, size=(DRAWS, n))
    resampled = totals[draw].sum(1) / files[draw].sum(1)
    leave_out = (totals.sum() - totals) / (files.sum() - files)
    return dict(mean=float(np.mean(values)),
                ci95=np.quantile(resampled, [0.025, 0.975]).tolist(),
                drop_one_range=[float(leave_out.min()), float(leave_out.max())])


def controls():
    # Unequal family sizes must not implicitly change the unit of the estimand.
    v = np.array([0., 0., 1., 0.5])
    g = np.array(["a", "a", "b", "c"])
    summary = paired(v, g)
    assert summary["mean"] == 0.375
    draw = np.random.default_rng(SEED).integers(3, size=(DRAWS, 3))
    blocks = [[0., 0.], [1.], [0.5]]
    manual = [sum(values) / len(values) for values in
              ([x for i in row for x in blocks[i]] for row in draw)]
    np.testing.assert_array_equal(summary["ci95"], np.quantile(manual, [0.025, 0.975]))
    loo = [v[g != f].mean() for f in set(g)]
    np.testing.assert_allclose(summary["drop_one_range"], [min(loo), max(loo)])
    assert paired(v - v, g)["ci95"] == [0., 0.]


def reproduce():
    exp = home(87)
    for name, digest in PINS.items():
        verify(exp / name, digest)
    manifest = {}
    for line in (exp / "inputs.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        manifest[name] = digest
    for n in (72, 78):
        path = home(n) / "scripts" / f"run_exp{n}.py"
        verify(path, manifest[str(path.relative_to(ROOT))])
    spec = importlib.util.spec_from_file_location("experiment87", exp / "analyze.py")
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    frozen = json.loads((exp / "summary.json").read_text())["transfer"]
    captured = {}
    score = audit.score

    def capture(pred, ratings, tasks, contrasts):
        destination = "new" if len(tasks) == 100 else "old"
        assert destination not in captured
        captured[destination] = (pred, ratings, tasks)
        return score(pred, ratings, tasks, contrasts)

    # The wrapped scoring function only observes predictions after selection.
    audit.score = capture
    try:
        replay = audit.transfer()
    finally:
        audit.score = score
    assert len(audit.MANIFEST) == 7
    assert all(manifest[k] == v for k, v in audit.MANIFEST.items())
    assert set(captured) == {"old", "new"} and set(replay) == set(frozen)
    errors = []

    def compare(a, b):
        if isinstance(b, dict):
            assert a.keys() == b.keys()
            for key in b:
                compare(a[key], b[key])
        elif isinstance(b, list):
            assert len(a) == len(b)
            for x, y in zip(a, b):
                compare(x, y)
        elif isinstance(b, float):
            errors.append(abs(float(a) - b))
            np.testing.assert_allclose(a, b, rtol=0, atol=1e-12)
        else:
            assert a == b

    compare(replay, frozen)
    report = dict(checked_floats=len(errors), max_abs_error=max(errors),
                  optimizer_calls=sum(sum(r["optimizer_calls"].values())
                                      for r in replay.values()),
                  optimizer_warnings=sum(len(r["optimizer_warnings"])
                                         for r in replay.values()),
                  source_files=len(audit.MANIFEST),
                  experiment87_sha256=PINS, amendment_sha256=AMENDMENT_HASH)
    print("Full replay verified before family restriction:", report, flush=True)
    return audit, captured, frozen, report


def panel(audit, captured, mapping, shared, original):
    pred, ratings, tasks = captured
    groups = np.array([mapping[t] for t in tasks])
    in_source = np.isin(groups, sorted(shared))
    histogram = audit.hist(ratings)
    values = {}
    for name, matrix in pred.items():
        q = audit.prob(matrix)
        safe = np.maximum(q, 1e-6)
        safe /= safe.sum(axis=1, keepdims=True)
        values[name] = dict(rps=audit.losses(q, histogram),
                            ce=-(histogram * np.log(safe)).sum(axis=1),
                            tvd=np.abs(histogram - q).sum(axis=1) / 2)
        for metric, arr in values[name].items():
            np.testing.assert_allclose(arr.mean(), original["scores"][name][metric],
                                       rtol=0, atol=1e-12)
    contrasts = [(a, "average") for a in pred if a != "average"]
    contrasts.append(("M4_rps", "M2_pearson_recal"))
    output = {}
    for label, mask in (("unseen", ~in_source), ("shared", in_source)):
        families_here = groups[mask]
        if label == "shared":
            assert set(families_here) == shared
        else:
            assert set(families_here).isdisjoint(shared)
        scores = {a: {k: float(v[mask].mean()) for k, v in metrics.items()}
                  for a, metrics in values.items()}
        differences = {}
        for a, b in contrasts:
            delta = values[a]["rps"][mask] - values[b]["rps"][mask]
            res = paired(delta, families_here)
            np.testing.assert_allclose(res["mean"], scores[a]["rps"] - scores[b]["rps"],
                                       rtol=0, atol=1e-12)
            differences[f"{a} - {b}"] = res
        output[label] = dict(families=len(set(families_here)),
                             tasks=len(set(tasks[mask])), files=int(mask.sum()),
                             ratings=sum(len(r) for r, keep in zip(ratings, mask) if keep),
                             scores=scores, paired_rps=differences)
    for key in ("tasks", "files", "ratings"):
        assert sum(x[key] for x in output.values()) == original[key]
    return output


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    mapping = families()
    print("Family parsing, weighting, bootstrap, pairing and deletion checks passed", flush=True)
    audit, captured, frozen, report = reproduce()
    old, new = [set(captured[k][2]) for k in ("old", "new")]
    assert len(old) == len(new) == 25 and old.isdisjoint(new) and old | new == mapping.keys()
    shared = {mapping[t] for t in old} & {mapping[t] for t in new}
    assert len(shared) == 7
    directions = {}
    checks = []
    for key, expected in (("old_to_new", (10, 10, 40)), ("new_to_old", (8, 9, 27))):
        target = key.split("_to_")[1]
        result = panel(audit, captured[target], mapping, shared, frozen[key])
        assert tuple(result["unseen"][k] for k in ("families", "tasks", "files")) == expected
        assert result["shared"]["families"] == 7
        directions[key] = result
        for contrast in ("M4_rps - average", "mixture - average"):
            checks.append(result["unseen"]["paired_rps"][contrast])
    result = dict(reproduction=report, bootstrap_draws=DRAWS, seed=SEED,
                  estimand="Individual-rating RPS averaged within file, then over files",
                  uncertainty="Paired percentile intervals resampling whole target families",
                  grouped_units=len(set(mapping.values())), shared_families=sorted(shared),
                  all_four_differences_positive=all(d["mean"] > 0 for d in checks),
                  all_four_lower_limits_positive=all(d["ci95"][0] > 0 for d in checks),
                  transfer=directions)
    (HERE / "family.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print("Full panel, overlap, grouping and score checks passed", flush=True)


if __name__ == "__main__":
    main()

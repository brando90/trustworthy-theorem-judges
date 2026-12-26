"""Broader family sensitivity on the same fitted forecasts as Experiment 89.

Run from the repository root with python3 -B <experiment>/regroup.py.
No new target-dependent fitting.
"""

import argparse
from collections import Counter
from contextlib import redirect_stdout
import sys
import importlib.util
import json
from math import fsum
from pathlib import Path

import numpy as np

DIRECTIONS = ("old_to_new", "new_to_old")
METHODS = ("M4_rps", "mixture", "M2_pearson_recal", "average")
PAIRS = (("M4_rps", "average"), ("mixture", "average"), ("M4_rps", "M2_pearson_recal"))
METRICS = ("rps", "ce", "tvd")
TOL = 1e-12


def module(folder, name):
    spec = importlib.util.spec_from_file_location(name, folder / (name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def aggregate(tasks, sizes, losses, mapping):
    """In-memory only. Include family counts and metrics needed for regrouping."""
    groups = np.array([mapping[t] for t in tasks])
    rows = []
    for label in sorted(set(groups)):
        ix = groups == label
        rows.append(dict(files=int(ix.sum()), tasks=len(set(np.asarray(tasks)[ix])),
                         ratings=int(np.asarray(sizes)[ix].sum()),
                         sums={m: {k: float(v[ix].sum()) for k, v in metrics.items()}
                               for m, metrics in losses.items()}))
    return rows


def by_cohort(mapping):
    # Exactly the 25 task_ labels are the New cohort in the verified amendment.
    groups = {"old": Counter(), "new": Counter()}
    for task, label in mapping.items():
        groups["new" if task.startswith("task_") else "old"][label] += 1
    assert all(sum(group.values()) == 25 for group in groups.values())
    shared = set(groups["old"]) & set(groups["new"])
    return groups, shared


def check_order(folder, mapping):
    """Test the actual grouping function with synthetic rows in reverse order."""
    task_names = sorted(mapping, reverse=True)
    idx = np.arange(len(task_names), dtype=float)
    vectors = {"synthetic": {"rps": idx}}
    rows = aggregate(np.asarray(task_names), np.ones(len(task_names)), vectors, mapping)
    for label, row in zip(sorted(set(mapping.values())), rows, strict=True):
        expected = [i for i, t in enumerate(task_names) if mapping[t] == label]
        assert row["tasks"] == len(expected) and row["sums"]["synthetic"]["rps"] == sum(
            expected
        )


def label_rows(rows, mapping):
    """The in-memory aggregate() iterates sorted labels
    separately in each panel. Check that order against both cohort sizes and
    every published experiment score and interval before changing any groups.
    """
    groups, shared = by_cohort(mapping)
    assert len(shared) == 7
    result = {}
    for direction in DIRECTIONS:
        dst = direction.split("_to_")[1]
        labels = groups[dst]
        table = {}
        for split, keys in (("unseen", set(labels) - shared), ("shared", shared)):
            for key, row in zip(sorted(keys), rows[direction][split], strict=True):
                assert key not in table
                assert labels[key] == row["tasks"]
                assert row["files"] == row["tasks"] * (3 if dst == "old" else 4)
                table[key] = row
        assert table.keys() == labels.keys()
        result[direction] = table
    return result


def summarize(family, rows):
    n = np.array([r["files"] for r in rows], dtype=int)
    files = int(n.sum())
    assert len(n) > 1 and (n > 0).all()
    methods = rows[0]["sums"].keys()
    scores = {
        m: {k: fsum(r["sums"][m][k] for r in rows) / files for k in METRICS}
        for m in methods
    }
    paired = {}
    pairs = [(a, "average") for a in methods if a != "average"] + [PAIRS[-1]]
    for a, b in pairs:
        totals = np.array([r["sums"][a]["rps"] - r["sums"][b]["rps"] for r in rows])
        # Whole-family resampling depends only on sums and counts. Repeating
        # each mean n times exactly restores file weights, not individual data.
        groups = np.repeat(np.arange(len(rows)), n)
        stats = family.paired(np.repeat(totals / n, n), groups)
        np.testing.assert_allclose(
            stats["mean"], scores[a]["rps"] - scores[b]["rps"], atol=TOL, rtol=0
        )
        paired[f"{a} - {b}"] = stats
    return dict(
        families=len(n),
        files=files,
        tasks=sum(r["tasks"] for r in rows),
        ratings=sum(r["ratings"] for r in rows),
        scores=scores,
        paired_rps=paired,
    )


def compare(a, b, errors):
    if isinstance(b, dict):
        assert a.keys() == b.keys()
        for k in b:
            compare(a[k], b[k], errors)
    elif isinstance(b, list):
        for x, y in zip(a, b, strict=True):
            compare(x, y, errors)
    elif isinstance(b, float):
        assert abs(a - b) < TOL
        errors.append(abs(a - b))
    else:
        assert a == b


def exclusive(table, mapping, family):
    groups, shared = by_cohort(mapping)
    result = {}
    for d in DIRECTIONS:
        dst = d.split("_to_")[1]
        keys = sorted(set(groups[dst]) - shared)
        rows = [table[d][k] for k in keys]
        assert all(
            r["tasks"] == groups[dst][k] for k, r in zip(keys, rows, strict=True)
        )
        result[d] = summarize(family, rows)
    return result


def analyze(family, rows, mapping, original):
    table = label_rows(rows, mapping)
    base = exclusive(table, mapping, family)
    _, shared = by_cohort(mapping)
    assert sorted(shared) == original["shared_families"]
    assert original["grouped_units"] == len(set(mapping.values())) == 25
    errors = []
    for d in DIRECTIONS:
        compare(base[d], original["transfer"][d]["unseen"], errors)
        common = summarize(family, [table[d][k] for k in sorted(shared)])
        compare(common, original["transfer"][d]["shared"], errors)

    # A coarsening only. The three relabelled singletons all become shared,
    # so the remaining exclusive families and all their score sums are intact.
    minimum = "33_MyMinimum"
    maximum = "task_25_maximum_list_element"
    entitlements = "task_03_application_entitlements"
    related = "Safe/unsafe and security-adjacent"
    assert related in shared and Counter(mapping.values())[related] == 10
    for k in (minimum, maximum, entitlements):
        assert mapping[k] == k and Counter(mapping.values())[k] == 1 and k not in shared
    broader = dict(mapping)
    broader[minimum] = broader[maximum] = "Minimum and maximum"
    broader[entitlements] = related
    groups, common = by_cohort(broader)
    assert len(set(broader.values())) == 23 and len(common) == 8
    assert common == shared | {"Minimum and maximum"}
    assert Counter(broader.values())[related] == 11
    for d, omitted in (
        ("old_to_new", {maximum, entitlements}),
        ("new_to_old", {minimum}),
    ):
        dst = d.split("_to_")[1]
        assert set(groups[dst]) - common == set(table[d]) - shared - omitted
    changed = exclusive(table, broader, family)
    for d in DIRECTIONS:
        expected = (8, 8, 32) if d == "old_to_new" else (7, 8, 24)
        assert tuple(changed[d][k] for k in ("families", "tasks", "files")) == expected
        for part in (changed[d], base[d]):
            part["scores"] = {m: part["scores"][m] for m in METHODS}
            part["paired_rps"] = {
                k: part["paired_rps"][k] for k in (f"{a} - {b}" for a, b in PAIRS)
            }
    return dict(
        original_checked_floats=len(errors),
        original_max_abs_error=max(errors),
        family_draws=family.DRAWS,
        seed=family.SEED,
        broader_family_count=23,
        broader_shared_count=8,
        original=base,
        broader=changed,
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    root = next(
        p
        for p in (*Path(__file__).resolve().parents, Path.cwd(), *Path.cwd().parents)
        if (p / "experiments/README.md").is_file()
    )
    (folder,) = [
        p
        for d in (root / "experiments", root / "experiments/archive")
        for p in d.glob("89_*")
    ]
    family = module(folder, "family")
    family.controls()
    mapping = family.families()
    check_order(folder, mapping)
    original = json.loads((folder / "family.json").read_text())
    assert (
        family.SEED == original["seed"] and family.DRAWS == original["bootstrap_draws"]
    )
    with redirect_stdout(sys.stderr):
        rows = module(folder, "make_replication").transfer_data(family, mapping, aggregate)
    print(
        json.dumps(analyze(family, rows, mapping, original), indent=2, allow_nan=False)
    )


if __name__ == "__main__":
    main()

"""Build an anonymous, deterministic replication ZIP from finalized study outputs.

First obtain the full proof module from check_fibonacci_equivalence.py
using --emit /tmp/all.lean and an isolated --output directory. Then run
python3 -B make_replication.py /path/outside/checkout/replication.zip --equivalence /tmp/all.lean.
No model calls. Requires the dependencies used by family.py and score_visibility.py.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import zipfile

import numpy as np

HERE = Path(__file__).resolve().parent
PROOF = "FibonacciTables.lean"
EQUIVALENCE = "FibonacciEquivalence.lean"
EQUIVALENCE_SHA = "84a9782eb577338a8501c632fb7131ffaba153b2dddbdbabd8345a051535417b"
PROOF_SHA = "4f435c5a438d0a8f9c485d18b67706af50332b5f19dbe1c463452548172e844a"
ARMS = ("with_examples", "without_examples")
METHODS = ("average", "constant", "M4_rps", "M4_ce", "M4_brier",
           "M2_pearson_raw", "M2_pearson_recal", "means_only", "mixture")
METRICS = ("rps", "ce", "tvd")

REPLAY = r'''"""Recompute paired comparisons from anonymous sums over task families."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import os

import numpy as np


def paired(differences, counts):
    """The sampling unit is a family. Each selected file keeps equal weight."""
    n = len(counts)
    total = differences.sum()
    files = counts.sum()
    result = dict(mean=float(total / files), ci95=None, drop_one_range=None)
    if n > 1:
        indices = np.random.default_rng(20261226).integers(n, size=(10000, n))
        boot = differences[indices].sum(1) / counts[indices].sum(1)
        loo = (total - differences) / (files - counts)
        result["ci95"] = np.quantile(boot, [0.025, 0.975]).tolist()
        result["drop_one_range"] = [float(loo.min()), float(loo.max())]
    return result


def panel(rows, scheduled=None):
    if not rows:
        return dict(scheduled=scheduled, available_pairs=0)
    n = np.array([r["files"] for r in rows])
    total = int(n.sum())
    methods = rows[0]["sums"].keys()
    losses = {m: np.array([r["sums"][m]["rps"] for r in rows]) for m in methods}
    scores = {m: {k: sum(r["sums"][m][k] for r in rows) / total
                  for k in rows[0]["sums"][m]} for m in methods}
    out = dict(families=len(rows), tasks=sum(r["tasks"] for r in rows),
               ratings=sum(r["ratings"] for r in rows), scores=scores)
    if scheduled is None:
        pairs = [(m, "average") for m in methods if m != "average"]
        pairs.append(("M4_rps", "M2_pearson_recal"))
        out.update(files=total, paired_rps={
            f"{a} - {b}": paired(losses[a] - losses[b], n) for a, b in pairs})
    else:
        delta = losses["with_examples"] - losses["without_examples"]
        missing = scheduled - total
        out.update(scheduled=scheduled, available_pairs=total,
                   rps_with_minus_without=paired(delta, n),
                   full_denominator_bounds=[
                       float((delta.sum() + s * missing) / scheduled) for s in (-1, 1)])
        for key in ("rps_wins", "rps_losses", "ties"):
            out[key] = sum(r[key] for r in rows)
        for key in ("absolute_change_in_expected_rating", "absolute_rps_difference"):
            out["mean_" + key] = sum(r[key] for r in rows) / total
    return out


def summarize(data):
    transfer = {d: {k: panel(v) for k, v in parts.items()}
                for d, parts in data["transfer"].items()}
    checks = [r["unseen"]["paired_rps"][k] for r in transfer.values()
              for k in ("M4_rps - average", "mixture - average")]
    vis = {k: panel(p["families"], p["scheduled"]) for k, p in data["visibility"].items()}
    diff = vis["changed"].get("rps_with_minus_without")
    complete = vis["all"]["available_pairs"] == vis["all"]["scheduled"]
    improved = bool(complete and diff and diff["mean"] < 0 and diff["ci95"]
                    and diff["ci95"][1] < 0)
    return dict(transfer=transfer, visibility=vis,
                all_four_differences_positive=all(d["mean"] > 0 for d in checks),
                all_four_lower_limits_positive=all(d["ci95"] is not None and d["ci95"][0] > 0 for d in checks),
                visibility_decision="improvement" if improved else "improvement_not_established")


def check_lean(project):
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.22.0":
        raise ValueError("Expected Lean 4.22.0")
    manifest = json.loads((project / "lake-manifest.json").read_text())
    mathlib, = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    if mathlib["rev"] != "79e94a093aff4a60fb1b1f92d9681e407124c2ca":
        raise ValueError("Expected Mathlib v4.22.0")
    claims = ["TableAudit." + name for name in (
        "Neon.direct_examples", "exact_domain", "neon_all_clauses",
        "seven_counterexample", "neon_at_eleven")]
    claims += ["ExtractedPrograms." + name for name in (
        "isPrime_iff", "primeFib_eq_nth", "primeFib_zero_thm", "equivalence_thm",
        "candidate_after_ten", "neon_after_ten", "neon_eq_candidate", "neon_eq_imperative")]
    source = Path(__file__).with_name("FibonacciEquivalence.lean").read_text()
    source += "".join(f"\n#print axioms {claim}\n" for claim in claims)
    packages = project.resolve() / manifest["packagesDir"]
    libs = [packages / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
    if not any((lib / "Mathlib/Data/Nat/Nth.olean").is_file() for lib in libs):
        raise ValueError("Compile Mathlib in the specified project before checking")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    env.pop("ELAN_TOOLCHAIN", None)
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp).resolve() / "FibonacciEquivalence.lean"
        (file.parent / "lean-toolchain").write_text("leanprover/lean4:v4.22.0")
        file.write_text(source)
        version = subprocess.check_output(["lean", "--version"], cwd=tmp, env=env, text=True)
        if not version.startswith("Lean (version 4.22.0,"):
            raise ValueError("Unexpected compiler")
        run = subprocess.run(["lean", "-j1", file.name], cwd=tmp, env=env,
                             text=True, stdout=subprocess.PIPE)
    print(run.stdout)
    run.check_returncode()
    for name in claims:
        prefix = "'" + name + "' "
        line, = [s[len(prefix):] for s in run.stdout.splitlines() if s.startswith(prefix)]
        if name == claims[0] and line == "does not depend on any axioms":
            continue
        match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", line)
        expected = {"Classical.choice", "propext", "Quot.sound"}
        if name in ("ExtractedPrograms.equivalence_thm", "ExtractedPrograms.neon_after_ten"):
            expected.remove("Classical.choice")
        if name == claims[0] or not match or set(match[1].split(", ")) != expected:
            raise ValueError("Unexpected axiom dependencies for " + name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Path to a prepared Mathlib project")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("families.json").read_text())
    print(json.dumps(summarize(data), allow_nan=False, indent=2))
    if args.lean:
        check_lean(args.lean)
'''

GUIDE = """# Reproducing the task-family comparisons and the Fibonacci claims

Run `python3 reproduce.py > results.json` with Python 3.11 and NumPy 2.2.6.
The script needs no network access. It recomputes the results from anonymous
family totals, without the original data repository.

Run `python3 family_sensitivity.py` for the exploratory subset analysis.
Positive contrasts indicate more error for the first method. A null minimum
means no nonempty retained subset erased the sign. The sample sizes are
normal approximations for equally weighted independent new families under
assumed fixed variability. They are scenarios, not recruitment targets.

## Reading the output

Each row of `families.json` represents one family within that panel. Row order
preserves the original order used for sampling. Rows are local to their panel.
The counts give numbers of tasks, candidate files and observed ratings.
The sums give totals of file scores, with ratings first averaged within file.
Lower scores are better for normalized ranked probability score (rps),
cross-entropy in nats (ce) and total variation distance (tvd). Expected rating
is the forecast mean on the 0 to 5 scale. Wins count files with a lower score
when examples are visible. Absolute differences at most 1e-12 count as ties.

In the transfer comparison, old_to_new and new_to_old give the training and
target cohorts in order. Unseen means that the source cohort contains no
member of that family. Shared means that the source contains at least one.
The average combines three fixed forecast distributions with equal weights.
The constant is the source mean histogram. M4_rps, M4_ce and M4_brier fit
ordinal models by the named losses. M2_pearson_raw fits correlation and
M2_pearson_recal adds an ordinal fit. The means_only model omits the spread
features. The mixture fits weights on the three distributions and an ordinal
transformation. Primary contrasts subtract the average from M4_rps and
mixture on the unseen families in each direction.

The visibility comparison subtracts the score without candidate examples
from the score with examples. The changed panel is primary.
The identical panel is the repeated-input control. All combines both.
Bounds on the full scheduled difference assign each missing pair a difference
of minus one or plus one. An improvement requires a complete run, a negative
primary mean and an upper interval endpoint below zero.

Paired intervals resample whole target families with replacement 10,000 times
with seed 20261226. Each resample divides summed loss differences by its
number of files. The endpoints are the 2.5th and 97.5th percentiles. The
deletion range drops each family in turn. A single family gives no interval
or deletion range. Intervals are pointwise and conditional on earlier fits,
saved calls and observed ratings. The cohorts were previously examined.
These checks do not establish independence of raters or solvers.

## Lean verification

With Lean v4.22.0 on PATH and a prepared Lake project containing Mathlib
v4.22.0 in its dependencies, run `python3 reproduce.py --lean /path/to/project`.
The script compiles one module containing both proofs with 13 axiom queries
appended to a temporary copy. It checks the exact standard axioms used by
each theorem. The direct examples require none.

Five results cover the table and stated properties. They establish the
eleven direct examples, the exact domain of inputs 1 through 10, satisfaction
of all five postconditions there by the longer table, failure of the shorter
table at 8, and exclusion of 11 from the domain.

Eight further results cover the two extracted programs and their relation
to the longer table. The final two theorems, `neon_eq_candidate` and
`neon_eq_imperative`, establish equality at **every natural input**.
The programs and table return one at zero, agree on 1 through 10, and
return zero after 10 because the search has a fixed step limit. The
longer table therefore provides no counterexample to either Lean program.

## Scope

The archive reproduces aggregation, paired intervals and the 13 statements
in the supplied Lean file. It omits training, inference, earlier studies,
candidate extraction, and verification of the translation from Python.
The extracted module uses one repaired simplification step in a proof
and keeps both program definitions intact. For anonymity the extracted
program namespace was renamed and three comment references were removed.
Human responses and original identifiers are excluded.
"""


def aggregate(tasks, sizes, losses, mapping, visibility=False):
    """Emit ordered sufficient statistics. No original string keys leave the grouping step."""
    groups = np.array([mapping[t] for t in tasks])
    rows = []
    for label in sorted(set(groups)):
        ix = groups == label
        row = dict(files=int(ix.sum()), tasks=len(set(np.asarray(tasks)[ix])),
                   ratings=int(np.asarray(sizes)[ix].sum()),
                   sums={m: {k: float(v[ix].sum()) for k, v in metrics.items()}
                         for m, metrics in losses.items()})
        if visibility:
            a, b = [losses[arm] for arm in ARMS]
            delta = a["rps"][ix] - b["rps"][ix]
            row.update(rps_wins=int((delta < -1e-12).sum()),
                       rps_losses=int((delta > 1e-12).sum()),
                       ties=int((abs(delta) <= 1e-12).sum()),
                       absolute_rps_difference=float(abs(delta).sum()),
                       absolute_change_in_expected_rating=float(
                           abs(a["expected_rating"][ix] - b["expected_rating"][ix]).sum()))
        rows.append(row)
    return rows


def transfer_data(family, mapping):
    audit, captured, _, _ = family.reproduce()
    shared = set.intersection(*({mapping[t] for t in tasks}
                                for _, _, tasks in captured.values()))
    assert len(shared) == 7
    panels = {}
    for direction, dst in (("old_to_new", "new"), ("new_to_old", "old")):
        pred, ratings, tasks = captured[dst]
        assert set(pred) == set(METHODS)
        hist = audit.hist(ratings)
        values = {}
        for key in METHODS:
            q = audit.prob(pred[key])
            safe = np.maximum(q, 1e-6)
            safe /= safe.sum(axis=1, keepdims=True)
            values[key] = dict(rps=audit.losses(q, hist), ce=-(hist * np.log(safe)).sum(1),
                               tvd=0.5 * abs(q - hist).sum(1))
        mask = np.array([mapping[t] in shared for t in tasks])
        panels[direction] = {}
        for name, ix in (("unseen", ~mask), ("shared", mask)):
            subset = {m: {k: v[ix] for k, v in row.items()} for m, row in values.items()}
            sizes = np.array(list(map(len, ratings)))[ix]
            panels[direction][name] = aggregate(tasks[ix], sizes, subset, mapping)
    return panels


def visibility_data(scorer, mapping, design, entries, chosen):
    assert scorer.ARMS == ARMS
    a, b = ARMS
    changed = [k for k in chosen if design[k, a]["prompt_sha256"] != design[k, b]["prompt_sha256"]]
    panels = {}
    for name, keys in (("changed", changed), ("identical", sorted(set(chosen) - set(changed))),
                       ("all", sorted(chosen))):
        ok = [k for k in keys if all(entries.get((k, arm), {}).get("status") == "ok"
                                    for arm in ARMS)]
        data = {}
        for arm in ARMS:
            obs = [scorer.losses(np.array(entries[k, arm]["forecast"]), chosen[k]["ratings"])
                   for k in ok]
            data[arm] = {m: np.array([row[m] for row in obs])
                         for m in (*METRICS, "expected_rating")}
        rows = aggregate([chosen[k]["task"] for k in ok], [len(chosen[k]["ratings"]) for k in ok],
                         data, mapping, visibility=True)
        panels[name] = dict(scheduled=len(keys), families=rows)
    return panels


def compare(actual, expected):
    if isinstance(actual, dict):
        for key, val in actual.items():
            compare(val, expected[key])
    elif isinstance(actual, (float, list)):
        np.testing.assert_allclose(actual, expected, atol=1e-12, rtol=0)
    else:
        assert actual == expected


def proof(path):
    table = (HERE / PROOF).read_bytes()
    assert hashlib.sha256(table).hexdigest() == PROOF_SHA
    original = path.read_bytes()
    assert hashlib.sha256(original).hexdigest() == EQUIVALENCE_SHA
    assert original.startswith(b"import Mathlib.Tactic.Linarith\n" + table)
    assert original.count(b"humaneval_39_prime_fib") == 2
    edits = [(b"# Item 094 on the candidate's domain", b"# Table functions on the candidate's domain"),
             (b" control used in Experiment 88.", b" control."),
             (b"HumanEval tests.", b"direct examples."),
             (b"humaneval_39_prime_fib", b"ExtractedPrograms")]
    clean = original
    for old, new in edits:
        assert old in clean and new not in clean
        clean = clean.replace(old, new)
    restored = clean
    for old, new in reversed(edits):
        restored = restored.replace(new, old)
    assert restored == original
    return clean


def build(path, data, expected, equivalence):
    replay = {"__name__": "replication"}
    exec(compile(REPLAY, "reproduce.py", "exec"), replay)
    payload = json.dumps(data, indent=2, allow_nan=False).encode() + b"\n"
    compare(replay["summarize"](json.loads(payload)), expected)
    files = {"README.md": GUIDE.encode(), "reproduce.py": REPLAY.encode(),
             "families.json": payload, EQUIVALENCE: proof(equivalence)}
    files["family_sensitivity.py"] = (HERE / "family_sensitivity.py").read_bytes()
    forbidden = rb"(?i)(?:/Users/|/home/|@|\.git\b|\bitem[ _-]*\d+|task_\d+|native-heavy|humaneval|rater_id|rater_name|prompt_sha|\bexperiment \d+)"
    for name, contents in files.items():
        assert not re.search(forbidden, contents), name
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_STORED) as archive:
        for name, contents in sorted(files.items()):
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, contents)
    print("All aggregate values verified against the scored outputs.")
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    import family
    import score_visibility as scorer
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--equivalence", type=Path, required=True,
                        help="Lean source emitted by check_fibonacci_equivalence.py")
    args = parser.parse_args()
    dest = args.output.resolve()
    if family.ROOT in dest.parents or dest.suffix != ".zip":
        raise ValueError("Choose a .zip path outside the repository")
    vis = json.loads((HERE / "visibility.json").read_text())
    for name in ("forecasts.jsonl", "manifest.json", "mask_audit.json"):
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == vis["sha256"][name]
    manifest = scorer.loads((HERE / "manifest.json").read_text())
    design = {(c["item"], c["arm"]): c for c in manifest["cells"]}
    entries = scorer.records(HERE / "forecasts.jsonl", design)
    assert len(design) == vis["scheduled"] == 60 and len(entries) == vis["records"]
    assert dict(Counter(entries.get(k, {}).get("status", "not_run") for k in design)) == vis["statuses"]
    mapping = family.families()
    visibility = visibility_data(scorer, mapping, design, entries, scorer.eligible())
    expected = json.loads((HERE / "family.json").read_text())
    expected.update(visibility=vis["panels"], visibility_decision=vis["decision"])
    data = dict(transfer=transfer_data(family, mapping), visibility=visibility)
    build(dest, data, expected, args.equivalence)


if __name__ == "__main__":
    main()

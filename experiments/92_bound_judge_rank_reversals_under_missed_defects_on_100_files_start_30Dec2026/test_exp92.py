"""Exhaustive small-instance oracles. No inference calls."""

from fractions import Fraction as F
from itertools import combinations, product
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import analysis92 as a
import replay


def small(h, j):
    return {
        i: dict(task=i // 2, human=x, judge=y, positive=i == 0, flagged=i in (0, 3))
        for i, (x, y) in enumerate(zip(h, j))
    }


def test_ties_perfect_and_constant():
    for v, expected in [(0, F(1, 2)), (1, 1), (-1, 0)]:
        rows = small([v, 0], [v, 0])
        assert (
            a.direct(rows, "judge", []) == expected == a.bounds(rows)[0][0]["judge_lo"]
        )


def test_every_binary_score_pair_and_all_tied_allocations():
    for scores in product(range(2), repeat=8):
        rows = small(scores[:4], scores[4:])
        for mode in ("primary", "relaxed", "distinct"):
            check_brute(rows, mode)


def check_brute(rows, mode):
    curve = a.bounds(rows, mode)[0]
    allowed = [
        i
        for i, r in rows.items()
        if not r["positive"] and (mode == "relaxed" or not r["flagged"])
    ]
    for k in range(len(allowed) + 1):
        pairs = []
        for add in combinations(allowed, k):
            if mode == "distinct" and len({rows[i]["task"] for i in add}) < k:
                continue
            if k + sum(r["positive"] for r in rows.values()) == len(rows):
                continue
            h, j = (a.direct(rows, key, add) for key in ("human", "judge"))
            pairs.append((h, j, j - h))
        if not pairs:
            assert k >= len(curve)
            continue
        for name, values in zip(("human", "judge", "gap"), zip(*pairs)):
            assert (min(values), max(values)) == (
                curve[k][name + "_lo"],
                curve[k][name + "_hi"],
            )


def test_task_cap_actually_binds():
    rows = small([1, 1, 3, 4, 2, 2], [3, 3, 1, 2, 1, 4])
    assert len(a.bounds(rows, "distinct")[0]) < len(a.bounds(rows)[0])
    check_brute(rows, "distinct")


def test_conditional():
    rows = {i: dict(task=0, positive=i == 3, band=2 if i == 3 else 0) for i in range(4)}
    tests = [a.conditional(rows)]
    assert tests[0]["raw"] == F(1, 4)
    rows[3]["band"] = 0
    tests.append(a.conditional(rows))
    a.adjust(tests)
    assert [x["holm"] for x in tests] == [F(1, 2), 1]


def test_published_panel_and_exact_independent_tail():
    rows = a.inputs()
    for test in json.loads((HERE / "bounds.json").read_text())["conditional"]:
        tasks = sorted({r["task"] for r in rows.values()})
        if test["n"] < 100:
            tasks = [t for t in tasks if t[5:7] not in ("01", "17", "18")]
        options = []
        for task in tasks:
            group = [r for r in rows.values() if r["task"] == task]
            options.append(
                list(
                    combinations(
                        [r["band"] for r in group], sum(r["positive"] for r in group)
                    )
                )
            )
        assert math.prod(map(len, options)) == test["allocations"]
        assert (
            sum(sum(map(sum, x)) >= test["observed"] for x in product(*options))
            == test["tail"]
        )


def test_numbers():
    out = a.analyze(a.inputs())
    assert a.encode(out) == (HERE / "bounds.json").read_text()
    assert out["audit"]["previous_worst"] <= 0 < out["audit"]["worst_remaining"]
    assert out["audit"]["miss"] <= F(1, 20) < out["audit"]["previous_miss"]
    assert [x["holm"] for x in out["conditional"]] == [F(5, 48), F(1, 2)]
    assert (
        sum(s["gap"] < 0 for s in out["single"])
        == sum(s["gap"] == 0 for s in out["single"])
        == 1
    )
    assert all(
        pair[0]["gap_lo"] > 0 > pair[1]["gap_lo"] for pair in out["remove"].values()
    )


def test_compiler_error_is_not_a_witness():
    r = replay.parse(
        json.dumps({"severity": "error", "data": "import failed", "pos": {"line": 1}}),
        1,
    )
    assert r["status"] == "error" and not r["errors"][0]["false_eval"]


def test_lean_constants_are_the_actual_doubled_midranks():
    import ast

    rows = a.inputs()
    costs = a.ranks(rows)["gap"]
    expected = sorted(costs[i] for i in a.eligible(rows, "primary"))
    text = (HERE / "RankBudget.lean").read_text()
    assert (
        ast.literal_eval(
            text.split("def costs : List Int :=")[1].split("set_option")[0].strip()
        )
        == expected
    )
    assert sum(costs[i] for i, r in rows.items() if r["positive"]) == 84
    receipt = json.loads((HERE / "proof.json").read_text())
    assert receipt["outcome"] == "passed" and len(receipt["axioms"]) == 9
    assert all(
        set(v) <= {"propext", "Quot.sound", "Classical.choice"}
        for v in receipt["axioms"].values()
    )


def test_replay_identifies_direct_failures_only():
    diagnostics = [
        {"data": text, "severity": severity, "pos": {"line": num}}
        for num, (text, severity) in enumerate(
            [
                (
                    "tactic 'decide' proved that the proposition\n  1 = 2\nis false",
                    "error",
                ),
                (
                    "tactic 'native_decide' evaluated that the proposition\n  False\nis false",
                    "error",
                ),
                (
                    "tactic 'decide' failed for proposition\n False\ninstance did not reduce",
                    "error",
                ),
                ("expected Boolean false", "error"),
                ("declaration uses sorry", "warning"),
            ],
            1,
        )
    ]
    parsed = replay.parse("\n".join(map(json.dumps, diagnostics)), 1)
    assert parsed["warnings"] == 1
    assert [e["line"] for e in parsed["errors"] if e["false_eval"]] == [1, 2]


def test_timeout_does_not_become_a_negative(monkeypatch):
    def late(*args, **kwargs):
        raise replay.subprocess.TimeoutExpired(cmd="lean", timeout=120)

    monkeypatch.setattr(replay.subprocess, "run", late)
    result = replay.run({}, code="example : True := trivial")
    assert result == dict(status="timeout", rc=None, warnings=None, errors=[])


def test_supplement_round_trip(tmp_path):
    import make_appendix
    import subprocess
    from zipfile import ZipFile

    bundle = tmp_path / "appendix_h.zip"
    make_appendix.build(bundle)
    assert bundle.read_bytes() == make_appendix.DEST.read_bytes()
    with ZipFile(bundle) as z:
        assert all(Path(n).name == n for n in z.namelist())
        z.extractall(tmp_path)
    subprocess.run([sys.executable, "-I", "verify.py"], check=True, cwd=tmp_path)
    assert (tmp_path / "bounds.json").read_bytes() == (
        HERE / "bounds.json"
    ).read_bytes()


def test_all_curve_endpoints_by_task_dynamic_programming():
    """No sorting. Enumerate allowed labels separately inside each 4-file task."""
    rows = a.inputs()
    receipt = json.loads((HERE / "bounds.json").read_text())
    tasks = sorted({r["task"] for r in rows.values()})

    # Compute ranks by pairwise comparisons, counting all ties including self.
    def rank(i, key):
        x = rows[i][key]
        return 1 + sum(2 * (r[key] < x) + (r[key] == x) for r in rows.values())

    human = {i: rank(i, "human") for i in rows}
    judge = {i: rank(i, "judge") for i in rows}
    gap = {i: judge[i] - human[i] for i in rows}
    pos = [i for i, r in rows.items() if r["positive"]]
    for mode, results in receipt["modes"].items():
        for name, costs in [("human", human), ("judge", judge), ("gap", gap)]:
            for side, extreme in [("lo", min), ("hi", max)]:
                best = {0: sum(costs[i] for i in pos)}
                for task in tasks:
                    choices = [
                        i
                        for i, r in rows.items()
                        if r["task"] == task
                        and i not in pos
                        and (mode == "relaxed" or not r["flagged"])
                    ]
                    limit = min(1, len(choices)) if mode == "distinct" else len(choices)
                    options = [
                        (k, sum(costs[i] for i in comb))
                        for k in range(limit + 1)
                        for comb in combinations(choices, k)
                    ]
                    updated = {}
                    for old, score in best.items():
                        for add, weight in options:
                            total = score + weight
                            updated[old + add] = extreme(
                                total, updated.get(old + add, total)
                            )
                    best = updated
                best.pop(len(rows) - len(pos), None)
                assert set(best) == set(range(len(results["curve"])))
                for k, total in best.items():
                    p = len(pos) + k
                    offset = 0 if name == "gap" else p * (p + 1)
                    expected = F(total - offset, 2 * p * (len(rows) - p))
                    assert results["curve"][k][name + "_" + side] == float(expected)

"""Paired descriptive summaries. Require complete observations before computing a contrast."""

import json
import statistics
import sys
from pathlib import Path

from probe import ARMS, CANDIDATES, SETTINGS, ROWS, TASKS, checked_cases, parse


def load(path):
    cases = checked_cases()
    values = {}
    seen = set()
    for line in path.read_text().splitlines():
        rec = json.loads(line)
        key = rec["case"]
        if key in seen or rec["prompt_sha256"] != cases[key]:
            raise ValueError("duplicate or mismatched case")
        seen.add(key)
        if rec["status"] == "ok":
            if rec["exit"] or rec["settings"] != SETTINGS:
                raise ValueError("harness mismatch")
            values[tuple(key.split("/"))] = (
                *parse(rec["raw"]),
                json.loads(rec["raw"])["probs"],
            )
    if len(values) != len(cases):
        raise ValueError(
            f"{len(values)}/{len(cases)} usable, {len(seen)} attempted. No verdict."
        )
    return values


def summarize(values, tasks):
    mean = statistics.mean

    def metrics(task):
        def score(candidate, arm):
            return values[task, candidate, arm][1]

        def win(arm):
            return mean(
                1 if x > y else 0.5 if x == y else 0
                for x in [score(c, arm) for c in "AB"]
                for y in [score(c, arm) for c in ("weakA", "weakB")]
            )

        match = mean(score(c, c) for c in "AB")
        other = mean(score(c, r) for c, r in zip("AB", "BA"))
        both = mean(score(c, r) for c in "AB" for r in ("AB", "BA"))
        gain = mean(win(r) for r in "AB") - win("none")
        return (match, other, match - other, gain, both - other)

    data = [metrics(task) for task in tasks]
    return [round(mean(col), 6) for col in zip(*data)]


def report(values):
    results = {
        "columns": [
            "matched",
            "different",
            "gap",
            "ranking_gain",
            "both_minus_different",
        ]
    }
    for t in TASKS:
        results[t] = summarize(values, [t])
    results["mean"] = summarize(values, TASKS)
    results["arm_counts"] = {}
    for arm in ARMS:
        results["arm_counts"][arm] = {
            "full_scored_below_5_of_6": sum(
                values[t, c, arm][0] < 5 for t in TASKS for c in "AB"
            ),
            "partial_scored_5_of_6": sum(
                values[t, c, arm][0] == 5 for t in TASKS for c in CANDIDATES[2:]
            ),
        }
    results["integer_gap"] = statistics.mean(
        values[t, c, c][0] - values[t, c, r][0]
        for t in TASKS
        for c, r in zip("AB", "BA")
    )
    results["order_abs"] = {
        t + "/" + c: round(abs(values[t, c, "AB"][1] - values[t, c, "BA"][1]), 6)
        for t in TASKS
        for c in "AB"
    }
    results["non_modal_integer"] = sum(
        p[score] < max(p) for score, _, p in values.values()
    )
    results["single_minus_none"] = {
        label: round(
            statistics.mean(
                values[t, c, a][1] - values[t, c, "none"][1]
                for t in TASKS
                for c, a in zip("AB", arms)
            ),
            6,
        )
        for label, arms in [("matched", "AB"), ("different", "BA")]
    }
    # Exploratory display only. No selection or change to the frozen decision.
    results["panel"] = {
        t + "/" + c: {
            arm: {
                "integer": values[t, c, arm][0],
                "expected": round(values[t, c, arm][1], 6),
            }
            for arm in ARMS
        }
        for t in TASKS
        for c in CANDIDATES
    }
    return results


if __name__ == "__main__":
    print(
        json.dumps(
            report(load(Path(sys.argv[1]) if len(sys.argv) > 1 else ROWS)), indent=2
        )
    )

"""Paired analysis. No inference on import and no substitution for absent cells."""

import itertools
import json
import random
from statistics import mean

from panel import MODELS, SEED, TEST, WEIGHTS, cases, load


def paired(values):
    rng = random.Random(SEED)
    draws = sorted(mean(rng.choices(values, k=len(values))) for _ in range(10000))
    null = [
        sum(v * s for v, s in zip(values, signs))
        for signs in itertools.product([-1, 1], repeat=len(values))
    ]
    return {
        "mean": mean(values),
        "interval": [draws[249], draws[9749]],
        "p": sum(abs(x) >= abs(sum(values)) - 1e-10 for x in null) / len(null),
    }


def describe(data, seen):
    result = {
        "valid": len(data),
        "attempted_or_reused": len(seen),
        "full_fives": 0,
        "full_valid": 0,
        "partial_fives": 0,
        "partial_valid": 0,
        "fixed_correct": 0,
        "fixed_valid": 0,
        "tasks": {},
    }
    for key, (rating, _) in data.items():
        _task, candidate, _arm, rubric = key.split("/")
        full = candidate == "B"
        group = "full" if full else "partial"
        result[group + "_fives"] += int(rating == 5)
        result[group + "_valid"] += 1
        if rubric == "fixed":
            result["fixed_valid"] += 1
            result["fixed_correct"] += int(rating == (5 if full else 3))
    for task in WEIGHTS:
        partials = ["partialSpec"] if task in TEST else ["weakA", "weakB"]
        row = {}
        for rubric in ("original", "fixed"):
            pairs = [
                [data.get(f"{task}/{candidate}/{arm}/{rubric}") for arm in "AB"]
                for candidate in partials
            ]
            row[rubric] = {"pairs": pairs}
            if all(a and b for a, b in pairs):
                row[rubric]["disagreements"] = sum(a[0] != b[0] for a, b in pairs)
                for i, name in enumerate(["integer", "expected"]):
                    row[rubric][name] = mean(abs(a[i] - b[i]) for a, b in pairs)
        if all("integer" in row[r] for r in ("original", "fixed")):
            row["reduction"] = row["original"]["integer"] - row["fixed"]["integer"]
        result["tasks"][task] = row
    for name, tasks in [
        ("held_out", list(TEST)),
        ("pilot", [t for t in WEIGHTS if t not in TEST]),
    ]:
        rows = [result["tasks"][t] for t in tasks]
        if all("reduction" in row for row in rows):
            result[name] = paired([row["reduction"] for row in rows])
            for rubric in ("original", "fixed"):
                for metric in ("integer", "expected"):
                    result[name][rubric + "_" + metric] = mean(
                        row[rubric][metric] for row in rows
                    )
    for rubric in ("original", "fixed"):
        cells = [
            (k.split("/")[1], v[0])
            for k, v in data.items()
            if k.split("/")[0] in TEST and k.endswith("/" + rubric)
        ]
        result[rubric + "_test"] = {
            "valid": len(cells),
            "missed_full": sum(c == "B" and r != 5 for c, r in cells),
            "overcredited": sum(c != "B" and r == 5 for c, r in cells),
            "errors": sum((c == "B") != (r == 5) for c, r in cells),
        }
    factorial = result["tasks"]["Factorial"]["original"]
    result["direction_replicated"] = (
        all(a[0] > b[0] for a, b in factorial["pairs"])
        if "integer" in factorial
        else None
    )
    result["screen"] = None
    if result["original_test"]["valid"] == result["fixed_test"]["valid"] == 12:
        result["screen"] = (
            result["held_out"]["mean"] >= 0.5
            and result["fixed_test"]["errors"] <= result["original_test"]["errors"]
        )
    return result


def summarize():
    plan = cases()
    results = {model: describe(*load(model, plan)) for model in MODELS}
    ps = sorted(
        (row["held_out"]["p"], model)
        for model, row in results.items()
        if "held_out" in row
    )
    floor = 0
    for i, (p, model) in enumerate(ps):
        floor = max(floor, min(1, (len(MODELS) - i) * p))
        results[model]["held_out"]["holm"] = floor
    return results


if __name__ == "__main__":
    print(json.dumps(summarize(), indent=2))

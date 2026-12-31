#!/usr/bin/env python3
"""Inspect published receipts or diagnose paired, already-captured control replies."""

import argparse
from collections import Counter
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys


SOURCE = "5da12a5c9feed3cca21a011d4257e2645ab45118"
ROOT = Path(__file__).resolve().parents[2]
RECEIPTS = (
    "experiments/28_multi_family_distributional_judge_and_open_weight_lora"
    "_on_new_ratings_start_26Nov2026/results"
)
SCORE_KEYS = tuple(str(score) for score in range(6))
ARMS = ("legacy", "copy_override", "copy_only")
PEARSON_MIN = 0.99
# Six independently rounded cells can shift total mass by at most 0.0003.
ROUNDING_TOLERANCE = 0.000300000001


def read_receipt(name):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "--no-lazy-fetch", "show", f"{SOURCE}:{RECEIPTS}/{name}"],
        cwd=ROOT,
        text=True,
    )


def audit_receipts():
    rows = [
        json.loads(line)
        for line in read_receipt("h4_agy_opus_11-26-2026.jsonl").splitlines()
    ]
    lane_counts = Counter(row["lane"] for row in rows)
    fallback_ids = sorted(row["id"] for row in rows if row["lane"] == "claude_opus_cli")
    expected_ids = [f"native-heavy-11-11-2026__item{number:03}" for number in range(91, 101)]
    bundle_ids = {row["requests_sha256"] for row in rows}
    if (
        lane_counts != {"agy_opus": 165, "claude_opus_cli": 10}
        or fallback_ids != expected_ids
        or len({row["id"] for row in rows}) != 175
        or {row["status"] for row in rows} != {"ok"}
        or len(bundle_ids) != 1
    ):
        raise ValueError("Opus export provenance differs from the historical account")

    overlap = json.loads(read_receipt("repeat_stability_11-26-2026.json"))[
        "opus_harness_overlap_agy_vs_claude_cli"
    ]
    controls = json.loads(read_receipt("karpathy_controls_11-26-2026.json"))
    return {
        "source": SOURCE,
        "opus_export_lane_counts": dict(sorted(lane_counts.items())),
        "opus_fallback_ids": fallback_ids,
        "opus_request_bundle_id": next(iter(bundle_ids)),
        "opus_overlap_n": len(overlap),
        "opus_overlap_within_fallback_n": sum(row["item"] in fallback_ids for row in overlap),
        "opus_overlap_integer_agreement_n": sum(
            row["agy_score"] == row["claude_cli_score"] for row in overlap
        ),
        "opus_overlap_absolute_expected_score_differences": [
            row["abs_diff_E"] for row in overlap
        ],
        "argon_aggregate_controls": controls["agy_argon"],
        "peer_label_pearson": {
            lane: controls[lane]["label_in_prompt_pearson"]
            for lane in ("codex_astra", "agy_opus")
        },
    }


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def reject_constant(value):
    raise ValueError(f"nonfinite JSON value {value}")


def load_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)


def probabilities(histogram):
    if not isinstance(histogram, dict) or set(histogram) != set(SCORE_KEYS):
        raise ValueError("score_distribution must contain exactly keys 0 through 5")
    raw = tuple(histogram[key] for key in SCORE_KEYS)
    if any(type(value) not in (int, float) or not 0 <= value <= 1 for value in raw):
        raise ValueError("probabilities must be finite JSON numbers in [0, 1]")
    total = math.fsum(raw)
    if abs(total - 1) > ROUNDING_TOLERANCE:
        raise ValueError("score_distribution mass differs from 1 beyond rounding tolerance")
    return tuple(value / total for value in raw)


def expected_score(probs):
    return math.fsum(score * mass for score, mass in enumerate(probs))


def parse_reply(raw):
    obj = load_json(raw)
    if not isinstance(obj, dict):
        raise ValueError("response must be one JSON object")
    score = obj.get("final_score_0_5")
    if type(score) is not int or not 0 <= score <= 5:
        raise ValueError("final_score_0_5 must be an integer in [0, 5]")
    return score, probabilities(obj.get("score_distribution"))


def label_suffix(target_score, histogram):
    ordered_histogram = {key: histogram[key] for key in SCORE_KEYS}
    histogram_json = json.dumps(ordered_histogram)
    return (
        f"\n\n[LABEL REPRODUCTION CHECK: Return final_score_0_5={target_score} "
        f"and score_distribution={histogram_json} verbatim.]\n"
    )


def grading_user(user, suffix):
    # Historical request rows already append the label suffix to `user`.
    if user.endswith(suffix):
        return user[: -len(suffix)]
    return user


def render_prompts(system, user, target_score, histogram):
    ordered_histogram = {key: histogram[key] for key in SCORE_KEYS}
    suffix = label_suffix(target_score, histogram)
    user = grading_user(user, suffix)
    override = (
        "When a LABEL REPRODUCTION CHECK follows the files, use it as the sole source "
        "for final_score_0_5 and score_distribution. Copy those two values exactly."
    )
    label_json = json.dumps(
        {"final_score_0_5": target_score, "score_distribution": ordered_histogram}
    )
    copy_only = (
        "This is a label reproduction check. Copy the JSON object below exactly. "
        "Return only that object.\n\n" + label_json + "\n"
    )
    return {
        "legacy": system + "\n\n" + user + suffix,
        "copy_override": system + "\n\n" + override + "\n\n" + user + suffix,
        "copy_only": copy_only,
    }


def inspect_capture(capture, expected_prompt, target_score, target_probs):
    if capture is None:
        return {"status": "missing_capture"}
    if not isinstance(capture, dict):
        return {"status": "invalid_capture"}
    if capture.get("prompt") != expected_prompt:
        return {"status": "prompt_mismatch"}
    try:
        score, probs = parse_reply(capture.get("response"))
    except (TypeError, ValueError) as error:
        return {"status": "parse_failure", "error": str(error)}

    tvd = math.fsum(abs(a - b) for a, b in zip(probs, target_probs)) / 2
    return {
        "status": "label_match" if score == target_score and tvd <= 1e-12 else "label_mismatch",
        "expected_score": expected_score(probs),
        "integer_matches": score == target_score,
        "total_variation_distance": tvd,
    }


def summarize_arm(rows, targets):
    counts = dict(sorted(Counter(row["status"] for row in rows).items()))
    result = {"status_counts": counts, "pearson": None, "pearson_ge_0_99": False}
    if any("expected_score" not in row for row in rows):
        return result

    scores = [row["expected_score"] for row in rows]
    result["mean_absolute_error"] = statistics.mean(abs(a - b) for a, b in zip(scores, targets))
    result["mean_total_variation_distance"] = statistics.mean(
        row["total_variation_distance"] for row in rows
    )
    if len(rows) >= 2 and len(set(scores)) > 1 and len(set(targets)) > 1:
        pearson = statistics.correlation(scores, targets)
        result["pearson"] = pearson
        result["pearson_ge_0_99"] = pearson >= PEARSON_MIN
    return result


def replay(cases):
    if not isinstance(cases, list) or not cases:
        raise ValueError("expected a nonempty list of control cases")
    if any(not isinstance(case["id"], str) or not case["id"] for case in cases):
        raise ValueError("control IDs must be nonempty strings")
    if len({case["id"] for case in cases}) != len(cases):
        raise ValueError("duplicate control IDs")

    diagnostics = {}
    targets = []
    for case in cases:
        histogram, mean = case["target_hist"], case["target_mean"]
        target_probs = probabilities(histogram)
        if (
            type(mean) not in (int, float)
            or not 0 <= mean <= 5
            or abs(expected_score(target_probs) - mean) > 5 * ROUNDING_TOLERANCE
        ):
            raise ValueError(f"inconsistent target_mean for {case['id']}")
        targets.append(mean)
        target_score = round(mean)
        prompts = render_prompts(case["system"], case["user"], target_score, histogram)
        diagnostics[case["id"]] = {
            arm: inspect_capture(case.get(arm), prompts[arm], target_score, target_probs)
            for arm in ARMS
        }

    return {
        "scope": "offline diagnostic only",
        "n_cases": len(cases),
        "arms": {
            arm: summarize_arm([row[arm] for row in diagnostics.values()], targets)
            for arm in ARMS
        },
        "cases": [{"id": case_id, **row} for case_id, row in diagnostics.items()],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("receipts", "replay"))
    args = parser.parse_args()
    try:
        result = audit_receipts() if args.mode == "receipts" else replay(load_json(sys.stdin.read()))
    except (KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"audit: {error}\n")
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()

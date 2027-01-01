#!/usr/bin/env python3
"""Compute fixed-panel forecast gaps from three locally available Git blobs."""

import json
import math
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
SOURCE = "4dd5116ae1b915a2119e275710469708e95c00c7"
EXPORT_DIR = (
    "experiments/28_multi_family_distributional_judge_and_open_weight_lora"
    "_on_new_ratings_start_26Nov2026/results"
)
EXPORT_LANES = {"opus": "agy_opus", "astra": "codex_astra", "argon": "agy_argon"}
FALLBACK_LANE = "claude_opus_cli"
FALLBACK_IDS = frozenset(f"native-heavy-11-11-2026__item{n:03}" for n in range(91, 101))
REQUEST_BUNDLE = "542bd9c42f45b3251d9a78e7732d55d33c4eec08c0221f87e9f620fa0b69ae77"
METRICS = ("absolute_expected_score_gap", "total_variation")


def distribution(values):
    if not isinstance(values, list) or len(values) != 6 or any(
        type(value) not in (int, float) or not 0 <= value <= 1 for value in values
    ):
        raise ValueError("expected six probabilities in [0, 1]")
    mass = math.fsum(values)
    if not math.isclose(mass, 1, rel_tol=0, abs_tol=1e-9):
        raise ValueError("probabilities do not sum to one")
    return tuple(value / mass for value in values)


def parse_export(blob, allowed_lanes):
    """Extract only the forecast and the metadata needed to validate the join."""
    forecasts, lanes, bundles = {}, {}, set()
    for number, line in enumerate(blob.splitlines(), start=1):
        try:
            row = json.loads(line)
            item_id, lane = row["id"], row["lane"]
            if not isinstance(item_id, str) or not item_id or item_id in forecasts:
                raise ValueError("missing, invalid or duplicate ID")
            if row["status"] != "ok" or lane not in allowed_lanes:
                raise ValueError("unexpected status or lane")
            forecasts[item_id] = distribution(row["parsed"]["probs"])
            lanes[item_id] = lane
            bundles.add(row["requests_sha256"])
        except (KeyError, TypeError, ValueError) as exc:
            raise ValueError(f"invalid forecast export at line {number} ({type(exc).__name__})") from None
    return forecasts, lanes, bundles


def load_panel(blobs):
    forecasts = {}
    for model, lane in EXPORT_LANES.items():
        allowed = {lane, FALLBACK_LANE} if model == "opus" else {lane}
        forecasts[model], lanes, bundles = parse_export(blobs[model], allowed)
        if len(lanes) != 175 or bundles != {REQUEST_BUNDLE}:
            raise ValueError(f"unexpected panel size or request bundle for {model}")
        fallback_ids = {item for item, tag in lanes.items() if tag == FALLBACK_LANE}
        if model == "opus" and fallback_ids != FALLBACK_IDS:
            raise ValueError("Opus fallback IDs differ from the dated receipt")

    ids = sorted(forecasts["opus"])
    if any(data.keys() != forecasts["opus"].keys() for data in forecasts.values()):
        raise ValueError("forecast ID sets do not match")
    return {i: {model: data[i] for model, data in forecasts.items()} for i in ids}


def expected_score(p):
    return math.fsum(score * probability for score, probability in enumerate(p))


def gaps(p, q):
    return (
        abs(expected_score(p) - expected_score(q)),
        0.5 * math.fsum(abs(a - b) for a, b in zip(p, q)),
    )


def maximum_gaps(peer):
    """Both maxima are achieved by point masses, possibly at different scores."""
    score = expected_score(peer)
    return max(score, 5 - score), 1 - min(peer)


def summarize(common, fallback, lower, upper):
    n = len(common) + len(fallback)
    report = {}
    for index, metric in enumerate(METRICS):
        fixed = math.fsum(row[index] for row in common)
        observed = math.fsum(row[index] for row in fallback)
        full = (fixed + observed) / n
        restricted = fixed / len(common)
        lo = (fixed + math.fsum(row[index] for row in lower)) / n
        hi = (fixed + math.fsum(row[index] for row in upper)) / n
        report[metric] = {
            "full": full,
            "common_opus_harness": restricted,
            "fallback": observed / len(fallback),
            "full_minus_common": full - restricted,
            "replacement_bounds": [lo, hi],
            "replacement_change_from_full": [lo - full, hi - full],
        }
    return report


def analyze(panel, fallback_ids):
    common = [row for item, row in panel.items() if item not in fallback_ids]
    fallback = [row for item, row in panel.items() if item in fallback_ids]
    pairs = {}
    for left, right in (("opus", "astra"), ("opus", "argon"), ("astra", "argon")):
        common_gaps = [gaps(row[left], row[right]) for row in common]
        fallback_gaps = [gaps(row[left], row[right]) for row in fallback]
        lower = [(0, 0)] * len(fallback) if left == "opus" else fallback_gaps
        upper = [maximum_gaps(row[right]) for row in fallback] if left == "opus" else fallback_gaps
        pairs[f"{left}_{right}"] = summarize(common_gaps, fallback_gaps, lower, upper)

    def contrast(row):
        astra_gaps = gaps(row["opus"], row["astra"])
        argon_gaps = gaps(row["opus"], row["argon"])
        return tuple(a - b for a, b in zip(astra_gaps, argon_gaps))

    # The reverse triangle inequality bounds the shared-replacement contrast.
    # Choosing Argon or Astra as the replacement attains each respective end.
    contrast_upper = [gaps(row["astra"], row["argon"]) for row in fallback]
    contrast_lower = [(-score, -tv) for score, tv in contrast_upper]
    return {
        "counts": {
            "full": len(panel), "common_opus_harness": len(common), "fallback": len(fallback),
        },
        "pairs": pairs,
        "opus_astra_minus_opus_argon": summarize(
            [contrast(row) for row in common], [contrast(row) for row in fallback],
            contrast_lower, contrast_upper,
        ),
    }


def main():
    blobs = {}
    paths = {}
    for model, lane in EXPORT_LANES.items():
        paths[model] = f"{EXPORT_DIR}/h4_{lane}_11-26-2026.jsonl"
        try:
            blobs[model] = subprocess.run(
                ["git", "--no-replace-objects", "--no-lazy-fetch", "show", f"{SOURCE}:{paths[model]}"],
                cwd=ROOT, check=True, capture_output=True, text=True,
            ).stdout
        except subprocess.CalledProcessError:
            print(f"Cannot read the pinned local Git blob {SOURCE}:{paths[model]}", file=sys.stderr)
            return 1
    try:
        report = analyze(load_panel(blobs), FALLBACK_IDS)
    except ValueError as exc:
        print(str(exc), file=sys.stderr)
        return 1
    report["source"] = {"commit": SOURCE, "exports": paths, "requests_sha256": REQUEST_BUNDLE}
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

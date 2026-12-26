"""Validate the masked input pairs and score without fitting or querying a model."""

from collections import Counter
import argparse
import json
import math
from pathlib import Path
import numpy as np

from family import paired, families
from visibility import HERE, ARMS, MODEL, loads, eligible, validate, sha, prepare


def losses(p, rr):
    assert len(rr) > 0 and all(x == int(x) and 0 <= x <= 5 for x in rr)
    h = np.bincount(np.array(rr, dtype=int), minlength=6) / len(rr)
    f = np.cumsum(p)[:-1]
    rps = np.mean(
        (f[None, :] - (np.arange(5)[None, :] >= np.asarray(rr)[:, None])) ** 2
    )
    g = h.cumsum()[:-1]
    assert math.isclose(rps, np.mean((f - g) ** 2 + g * (1 - g)), abs_tol=1e-12)
    clipped = np.maximum(p, 1e-6)
    return dict(
        rps=float(rps),
        ce=float(-h @ np.log(clipped / clipped.sum())),
        tvd=float(np.abs(p - h).sum() / 2),
        expected_rating=float(p @ np.arange(6)),
    )


def test():
    p = np.eye(6)
    assert losses(p[0], [0])["rps"] == 0
    assert losses(p[5], [0, 0])["rps"] == 1
    assert losses(p[2], [1, 3])["rps"] == 0.2
    assert losses((p[0] + p[5]) / 2, [0, 5])["rps"] == 0.25
    assert losses(p[4], [4, 5])["tvd"] == 0.5
    assert losses(p[0], [5])["ce"] > 13
    assert np.isclose(losses(p[5], [0, 5, 5])["rps"], 1 / 3)


def records(path, design):
    entries = {}
    for line in path.read_text().splitlines():
        r = loads(line)
        k = (r["item"], r["arm"])
        assert k not in entries and r["prompt_sha256"] == design[k]["prompt_sha256"]
        assert r["requested_model"] == MODEL and 1 <= len(r["attempts"]) <= 2
        if len(r["attempts"]) == 2:
            assert r["attempts"][0]["status"] in ("timeout", "transport")
        if r["status"] == "ok":
            last = r["attempts"][-1]
            assert (
                last["turns"] == 1
                and last["exit_code"] == 0
                and last["status"] == "response"
            )
            assert validate(r["reply"]) == r["forecast"]
        elif r["status"] == "invalid":
            try:
                validate(r["reply"])
            except (ValueError, TypeError, OverflowError):
                pass
            else:
                raise ValueError("Valid result mislabeled")
        elif r["status"] == "turn_count":
            assert r["attempts"][-1]["turns"] != 1
        else:
            assert (
                r["status"] in ("timeout", "transport", "quota")
                and r["attempts"][-1]["status"] == r["status"]
            )
        entries[k] = r
    assert list(entries) == list(design)[: len(entries)]
    return entries


def summarize(keys, chosen, entries, family):
    full = len(keys)
    ok = [
        k
        for k in keys
        if all(entries.get((k, a), {}).get("status") == "ok" for a in ARMS)
    ]
    out = dict(
        scheduled=full, available_pairs=len(ok), missing=sorted(set(keys) - set(ok))
    )
    if not ok:
        return out
    groups = [family[chosen[k]["task"]] for k in ok]
    v = {}
    for a in ARMS:
        # The assignment above is complete before linking ratings.
        obs = [
            losses(np.array(entries[k, a]["forecast"]), chosen[k]["ratings"])
            for k in ok
        ]
        v[a] = {m: np.array([row[m] for row in obs]) for m in obs[0]}
    x, y = ARMS
    diff = v[x]["rps"] - v[y]["rps"]
    assert np.all(np.abs(diff) <= 1 + 1e-12)
    absent = full - len(ok)
    paired_rps = paired(diff, groups)
    out.update(
        files_by_family=dict(Counter(groups)),
        families=len(set(groups)),
        tasks=len({chosen[k]["task"] for k in ok}),
        ratings=sum(len(chosen[k]["ratings"]) for k in ok),
        scores={a: {m: float(z.mean()) for m, z in v[a].items()} for a in ARMS},
        rps_with_minus_without=paired_rps,
        full_denominator_bounds=[
            float((diff.sum() + s * absent) / full) for s in (-1, 1)
        ],
        rps_wins=int((diff < -1e-12).sum()),
        rps_losses=int((diff > 1e-12).sum()),
        ties=int((np.abs(diff) <= 1e-12).sum()),
        mean_absolute_change_in_expected_rating=float(
            abs(v[x]["expected_rating"] - v[y]["expected_rating"]).mean()
        ),
        mean_absolute_rps_difference=float(np.abs(diff).mean()),
    )
    assert out["ties"] + out["rps_wins"] + out["rps_losses"] == len(ok)
    return out


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("masked", type=Path)
    p.add_argument("--calls", type=Path, default=HERE / "forecasts.jsonl")
    p.add_argument("--output", type=Path, default=HERE / "visibility.json")
    a = p.parse_args()
    test()
    art = loads((HERE / "mask_audit.json").read_text())
    assert sha(a.masked.read_bytes()) == art["mask_sha256"]
    manifest = HERE / "manifest.json"
    plan, _ = prepare(loads(a.masked.read_text()))
    assert plan == loads(manifest.read_text())
    design = {(c["item"], c["arm"]): c for c in plan["cells"]}
    check = art["source_files"]
    for c in plan["cells"]:
        assert c["visible_sha256"] == check[c["candidate_sha256"]][c["arm"] + "_sha256"]
        assert (
            c["visible_gold_sha256"]
            == check[c["reference_sha256"]]["with_examples_sha256"]
        )
    entries = records(a.calls, design)
    chosen = eligible()
    fam = families()
    different = [
        k
        for k in chosen
        if design[k, ARMS[0]]["prompt_sha256"] != design[k, ARMS[1]]["prompt_sha256"]
    ]
    same = sorted(set(chosen) - set(different))
    assert len(different) == 28 and [k[-3:] for k in same] == ["065", "069"]
    groups = {
        label: summarize(keys, chosen, entries, fam)
        for label, keys in [
            ("changed", different),
            ("identical", same),
            ("all", sorted(chosen)),
        ]
    }
    statuses = dict(
        Counter(entries.get(k, {}).get("status", "not_run") for k in design)
    )
    delta = groups["changed"].get("rps_with_minus_without")
    improvement = bool(
        statuses.get("ok", 0) == 60
        and delta
        and delta["mean"] < 0
        and delta["ci95"]
        and delta["ci95"][1] < 0
    )
    res = dict(
        sha256={
            p.name: sha(p.read_bytes())
            for p in [manifest, a.calls, HERE / "mask_audit.json"]
        },
        model_requested=MODEL,
        scheduled=len(design),
        records=len(entries),
        attempts=sum(len(r["attempts"]) for r in entries.values()),
        statuses=statuses,
        panels=groups,
        decision="improvement" if improvement else "improvement_not_established",
        uncertainty="10,000 paired whole-family bootstrap samples, conditional on saved calls and observed ratings",
    )
    a.output.write_text(json.dumps(res, indent=2, allow_nan=False) + "\n")
    print(statuses, res["decision"], delta)


if __name__ == "__main__":
    main()

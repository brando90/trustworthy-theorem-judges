"""Sharp, coupled ranking bounds and exact conditional trend diagnostics. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb
import json

from replay import HERE, frozen, sources


def inputs():
    paths = frozen()
    files = sources()
    manifest = json.loads(paths["manifest100.json"].read_text())["items"]
    summary = json.loads(paths["summary91.json"].read_text())
    audited = {r["item_id"]: r for r in summary["audited_union_items"]}
    seen = defaultdict(dict)
    for name, path in paths.items():
        if name.startswith("screen"):
            for line in path.read_text().splitlines():
                r = json.loads(line)
                if r["status"] != "ok":
                    continue
                pair = seen[r["item_id"]]
                assert r["model"] not in pair
                assert type(r["parsed"]["has_gap"]) is bool
                pair[r["model"]] = r["parsed"]["has_gap"]
    assert len(seen) == 100 and all(
        set(x) == {"gpt-6-astra", "claude-opus-5-5"} for x in seen.values()
    )
    assert {i for i, x in seen.items() if any(x.values())} == set(audited)
    assert len(audited) == 11 and sum(a["y_strict"] for a in audited.values()) == 7
    assert sum(len(x["ratings"]) for x in manifest) == 254
    rows = {}
    for x in manifest:
        i = x["item_id"]
        a = audited.get(i, {})
        mean = x["mean_human"]
        assert abs(sum(x["ratings"]) / len(x["ratings"]) - mean) <= 0.00000051
        assert 0 <= mean <= 5 and 0 <= x["h4_forecasts"]["avg3"]["mean"] <= 5
        band = 0 if mean == 5 else 1 if mean >= 4 else 2
        assert x["stratum"] == ["unanimous_5", "high_4_to_4_99", "low_le_3_99"][band]
        rows[i.split("__")[-1]] = dict(
            task=x["task"],
            band=band,
            human=-mean,
            judge=-x["h4_forecasts"]["avg3"]["mean"],
            positive=bool(a.get("y_strict")),
            flagged=i in audited,
        )
    assert (
        rows.keys() == files.keys() and {r["item_id"] for r in manifest} == seen.keys()
    )
    counts = Counter(x["task"] for x in rows.values())
    assert len(counts) == 25 and set(counts.values()) == {4}
    assert {
        r["short_id"] for r in audited.values() if r["mechanism"] == "missing_main_spec"
    } == {"item031", "item065", "item069"}
    for score, key in [("human", "human_mean"), ("judge", "h4_avg3_mean")]:
        assert (
            round(float(direct(rows, score, [])), 6)
            == summary["h91d_predictors"][key]["auroc"]
        )
    return dict(sorted(rows.items()))


def direct(rows, score, add):
    """Independent Mann–Whitney pair count, including half credit for ties."""
    p, n = [], []
    for i, row in rows.items():
        (p if row["positive"] or i in add else n).append(row[score])
    return F(sum((a > b) * 2 + (a == b) for a in p for b in n), 2 * len(p) * len(n))


def ranks(rows):
    scores = {}
    for key in ("human", "judge"):
        counts = Counter(x[key] for x in rows.values())
        offset, rank = 0, {}
        for v, size in sorted(counts.items()):
            rank[v] = 2 * offset + size + 1
            offset += size
        scores[key] = {i: rank[x[key]] for i, x in rows.items()}
    scores["gap"] = {i: scores["judge"][i] - scores["human"][i] for i in rows}
    return scores


def eligible(rows, mode):
    return [
        i
        for i, r in rows.items()
        if not r["positive"] and (mode == "relaxed" or not r["flagged"])
    ]


def ordering(rows, costs, mode, direction):
    chosen, tasks = [], set()
    for i in sorted(eligible(rows, mode), key=lambda j: (direction * costs[j], j)):
        if mode == "distinct" and rows[i]["task"] in tasks:
            continue
        chosen.append(i)
        tasks.add(rows[i]["task"])
    return chosen


def bounds(rows, mode="primary"):
    """Build exact endpoints as integer fractions. Select the same labels for both ranking rules."""
    pos = [i for i, r in rows.items() if r["positive"]]
    n = len(rows)
    curves, adverse = defaultdict(dict), {}
    for key, costs in ranks(rows).items():
        for side, direction in (("lo", 1), ("hi", -1)):
            order = ordering(rows, costs, mode, direction)
            total = sum(costs[i] for i in pos)
            for k in range(len(order) + 1):
                p = len(pos) + k
                if p == n:
                    break
                if k:
                    total += costs[order[k - 1]]
                offset = 0 if key == "gap" else p * (p + 1)
                val = F(total - offset, 2 * p * (n - p))
                curves[k][key + "_" + side] = val
                if side == "lo":
                    if val <= (0 if key == "gap" else F(1, 2)):
                        adverse.setdefault(key, order[:k])
                    if key == "gap" and val < 0:
                        adverse.setdefault("strict_reversal", order[:k])
    return list(curves.values()), adverse


def conditional(rows):
    """Exact stratified permutation with multiplicities, including repeated bands."""
    groups = defaultdict(list)
    for r in rows.values():
        groups[r["task"]].append(r)
    histogram = Counter({0: 1})
    obs = sum(r["band"] for r in rows.values() if r["positive"])
    positives = sum(r["positive"] for r in rows.values())
    informative = []
    for task, group in sorted(groups.items()):
        npos = sum(r["positive"] for r in group)
        parts = Counter(
            sum(r["band"] for r in subset) for subset in combinations(group, npos)
        )
        if len(parts) > 1:
            informative.append(task)
        new = Counter()
        for s, a in histogram.items():
            for t, b in parts.items():
                new[s + t] += a * b
        histogram = new
    denom = sum(histogram.values())
    tail = sum(a for s, a in histogram.items() if s >= obs)
    expected = F(sum(s * a for s, a in histogram.items()), denom)
    return dict(
        n=len(rows),
        tasks=len(groups),
        positives=positives,
        observed=obs,
        null_mean=expected,
        excess_per_positive=(obs - expected) / positives if positives else None,
        informative=informative,
        histogram=dict(sorted(histogram.items())),
        tail=tail,
        allocations=denom,
        raw=F(tail, denom),
    )


def adjust(tests):
    running = F(0)
    for index, test in enumerate(sorted(tests, key=lambda t: t["raw"])):
        running = min(F(1), max(running, test["raw"] * (len(tests) - index)))
        test["holm"] = running


def audit_plan(rows, tip):
    costs = ranks(rows)["gap"]
    order = ordering(rows, costs, "primary", 1)
    base = sum(costs[i] for i, r in rows.items() if r["positive"])
    if base <= 0:
        return None
    worst = [
        base + sum(min(0, costs[i]) for i in order[q:]) for q in range(len(order) + 1)
    ]
    q = next(i for i, x in enumerate(worst) if x > 0)
    out = dict(
        base=base,
        targeted=q,
        ids=order[:q],
        worst_remaining=worst[q],
        previous_worst=worst[q - 1] if q else None,
    )
    if tip is None:
        return dict(out, random_n=0)
    m, k = len(order), len(tip)

    def miss(n):
        return F(comb(m - k, n), comb(m, n))

    n = next(b for b in range(m + 1) if miss(b) <= F(1, 20))
    return dict(out, random_n=n, miss=miss(n), previous_miss=miss(n - 1))


def single(rows, i):
    h, j = (direct(rows, s, [i]) for s in ("human", "judge"))
    return dict(id=i, human=h, judge=j, gap=j - h)


def analyze(rows):
    omit = {rows[i]["task"] for i in ("item031", "item065", "item069")}
    tests = [
        conditional(rows),
        conditional({i: r for i, r in rows.items() if r["task"] not in omit}),
    ]
    adjust(tests)
    modes = {}
    for name in ("primary", "distinct", "relaxed"):
        curve, first = bounds(rows, name)
        for objective, ids in first.items():
            h, j = (direct(rows, s, ids) for s in ("human", "judge"))
            key = "gap" if objective == "strict_reversal" else objective
            assert (
                curve[len(ids)][key + "_lo"]
                == {"human": h, "judge": j, "gap": j - h}[key]
            )
        modes[name] = dict(curve=curve, first=first)
    singles = [single(rows, i) for i in eligible(rows, "primary")]
    for key in ("human", "judge", "gap"):
        for side, fn in (("lo", min), ("hi", max)):
            assert (
                fn(s[key] for s in singles)
                == modes["primary"]["curve"][1][key + "_" + side]
            )
    delete = {}
    for task in sorted({r["task"] for r in rows.values()}):
        subset = {i: r for i, r in rows.items() if r["task"] != task}
        delete[task] = bounds(subset)[0][:2]
    return dict(
        modes=modes,
        single=singles,
        remove=delete,
        conditional=tests,
        audit=audit_plan(rows, modes["primary"]["first"].get("gap")),
        h92a=modes["primary"]["curve"][1]["gap_lo"] > 0,
        robust_trend=all(t["holm"] <= F(1, 20) for t in tests),
    )


def encode(result):
    return (
        json.dumps(result, indent=2, sort_keys=True, default=lambda f: float(f)) + "\n"
    )


if __name__ == "__main__":
    result = analyze(inputs())
    (HERE / "bounds.json").write_text(encode(result))
    print(
        encode(
            {k: v for k, v in result.items() if k not in ("modes", "single", "remove")}
        )
    )
    print(encode(result["modes"]["primary"]["curve"][:3]))
    print(result["modes"]["primary"]["first"])

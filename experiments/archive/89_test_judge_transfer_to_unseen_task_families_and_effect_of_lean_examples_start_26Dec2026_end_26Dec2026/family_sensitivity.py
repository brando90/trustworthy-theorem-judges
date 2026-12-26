"""Explore family reweighting, deletion and a normal planning approximation."""

import argparse
from itertools import combinations
import json
from math import ceil, fsum, isclose
from pathlib import Path
from statistics import NormalDist, mean, stdev

EPS = 1e-12


def sizes(sd):
    z = NormalDist()
    return {
        "half_width_0.01": ceil((z.inv_cdf(0.975) * sd / 0.01) ** 2),
        "power_0.8_at_0.006": ceil(((z.inv_cdf(0.975) + z.inv_cdf(0.80)) * sd / 0.006) ** 2),
    }


def contrast(pairs, planning=False):
    n = len(pairs)
    assert 3 <= n <= 11 and all(m > 0 for x, m in pairs)
    means = [x / m for x, m in pairs]
    parts = sorted([s for s, m in pairs], reverse=True)
    total = fsum(parts) / sum(m for s, m in pairs)
    # Erase a positive file-weighted mean by minimizing the retained numerator.
    # Work in units of mean RPS for the numerical tie convention below.
    exact = next((k for k in range(n) if fsum(parts[k:]) <= 0.0), None)
    sign = 1 if total > EPS else -1
    ordered = sorted([sign*s for s in parts], reverse=True)
    erased = next((k for k in range(n) if fsum(ordered[k:]) <= 0.0), None)
    first_erase = None
    deleted = None
    count = 0
    for k in range(n):
        values = [fsum(x for x, m in rows) / sum(m for x, m in rows)
                  for rows in combinations(pairs, n - k)]
        count += len(values)
        if k == 0:
            assert isclose(total, values[0], abs_tol=EPS)
        if k == 2:
            two = [min(values), max(values)]
        if first_erase is None and min(sign*v for v in values) <= EPS:
            first_erase = k
        if deleted is None and min(values) <= EPS:
            deleted = k
    # These panels have no near-zero discrepancies between exact and tolerance tests.
    assert exact == deleted and first_erase == erased and count == 2 ** n - 1
    wins = sum(x > EPS for x in means)
    out = dict(families=n, positive=wins, zero=sum(abs(x) <= EPS for x in means),
               negative=sum(x < -EPS for x in means), file_weighted=total,
               equal_family=mean(means), strict_positive_majority=2*wins > n,
               nonempty_subsets=count, drop_two_range=two,
               min_dropped_for_nonpositive=deleted, min_dropped_to_erase_sign=first_erase)
    if planning:
        sd = stdev(means)
        omitted = [stdev(means[:i] + means[i+1:]) for i in range(n)]
        out.update(family_sd=sd, sd_drop_one=[min(omitted), max(omitted)],
                   normal_approximation=sizes(sd),
                   drop_one_sizes=[sizes(min(omitted)), sizes(max(omitted))])
    return out


def test():
    assert not any(sizes(0).values())
    assert list(sizes(0.03).values()) == [35, 197]
    result = contrast([(3, 4), (-1, 1), (-1, 1)])
    assert result["min_dropped_for_nonpositive"] == 1
    assert result["equal_family"] < 0 < result["file_weighted"]
    assert result["drop_two_range"] == [-1., 0.75]
    assert contrast([(1, 1)] * 4)["min_dropped_for_nonpositive"] is None
    assert contrast([(-1, 1)] * 4)["min_dropped_for_nonpositive"] == 0


def report(data):
    def diffs(rows, a, b):
        return [(r["differences"][f"{a} - {b}"], r["files"]) for r in rows]
    result = {}
    for key in ("old_to_new", "new_to_old"):
        rows = data["transfer"][key]["unseen"]["families"]
        result[key] = {
            a + "_minus_" + b: contrast(diffs(rows, a, b), b == "M2_pearson_recal")
            for a, b in (("M4_rps", "average"), ("mixture", "average"),
                         ("M4_rps", "M2_pearson_recal"))
        }
    rows = data["visibility"]["changed"]["families"]
    result["with_minus_without"] = contrast(diffs(rows, "with_examples", "without_examples"))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("families", type=Path, nargs="?",
                   default=Path(__file__).with_name("families.json"))
    print(json.dumps(report(json.loads(p.parse_args().families.read_text())), indent=2,
                     allow_nan=False))

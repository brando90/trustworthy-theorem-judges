"""Score stored forecasts under the four preregistered paired contrasts."""
import csv
import json
from pathlib import Path
import sys

import fit
import numpy as np
from scipy import stats

METHODS = (*fit.HEADS, "constant")


def read(d, dest):
    info = json.loads((dest / "run.json").read_text())
    assert info["fit_script"] == fit.candidate.sha256(fit.HERE / "fit.py")
    for file, digest in info["receipts"].items():
        fit.family.verify(dest / file, digest)
    fits = list(csv.DictReader((dest / "fits.csv").read_text().splitlines()))
    rows = np.loadtxt(dest / "predictions.csv", delimiter=",", skiprows=1)
    assert rows.shape == (175 * 43, 20) and len(fits) == 1075
    by_design = {}
    logs = {}
    offset = 0
    for i, (held, source, draw, tr, te) in enumerate(fit.cells(d)):
        saved = fits[i]
        assert (i, held, source, draw) == (int(saved["fit"]), int(saved["family"]),
                                           saved["source"], int(saved["draw"]))
        assert list(tr) == list(map(int, saved["train_rows"].split()))
        assert set(d["family"][tr]).isdisjoint(d["family"][te])
        assert int(saved["ratings"]) == int(d["C"][tr].sum())
        chunk = rows[offset:offset + len(te)]
        offset += len(te)
        assert np.all(chunk[:, 0] == i)
        np.testing.assert_array_equal(chunk[:, 1], te)
        q = chunk[:, 2:].reshape(-1, 3, 6)
        fit.check_q(q)
        np.testing.assert_allclose(q[:, 2], np.tile(fit.marginal(d["C"][tr]), (len(te), 1)))
        key = ("matched_" if draw >= 0 else "full_") + source
        log = logs.setdefault(key, {"ordinal": 0, "distributional": 0, "fits_per_head": 0,
                                    "train_files": [], "train_ratings": []})
        for name in fit.HEADS:
            assert saved[name] in ("0", "1")
            log[name] += int(saved[name])
        log["fits_per_head"] += 1
        log["train_files"].append(len(tr))
        log["train_ratings"].append(int(saved["ratings"]))
        for panel in ("pooled",) if source == "pooled" else ("same", "other"):
            ix = te if panel == "pooled" else te[(d["set"][te] == source) == (panel == "same")]
            label = ("matched_" if draw >= 0 else "full_") + panel
            arr = by_design.setdefault(label, np.full((20 if draw >= 0 else 1, 175, 3, 6), np.nan))
            slot = max(draw, 0)
            assert np.isnan(arr[slot, ix]).all()
            arr[slot, ix] = q[np.searchsorted(te, ix)]
    assert offset == len(rows)
    for log in logs.values():
        for k in ("train_files", "train_ratings"):
            values = log[k]
            log[k] = [min(values), max(values)]
    forecast = {"average": d["average"][None, :, :]}
    for key, arr in by_design.items():
        fit.check_q(arr)
        for k, name in enumerate(METHODS):
            forecast[key + "_" + name] = arr[:, :, k]
    return forecast, logs


def cost(q):
    """Loss by possible rating for every draw and file, prior to label averaging."""
    predictions = q.cumsum(axis=-1)[..., None, :5]
    labels = np.eye(6).cumsum(axis=-1)[:, :5]
    return ((predictions - labels)**2).mean(axis=-1)


def family_means(values, groups):
    return np.stack([values[..., groups == g].mean(axis=-1) for g in sorted(set(groups))], axis=-1)


def metrics(q, p, groups):
    pred = q @ np.arange(6)
    truth = p @ np.arange(6)
    residual = pred - truth
    rps = (cost(q) * p).sum(-1)
    np.testing.assert_allclose(rps, fit.rps(p, q), atol=1e-12)
    fam = family_means(rps, groups).mean(axis=1)
    def correlation(fn):
        return float(np.mean([fn(row, truth).statistic for row in pred]))
    return dict(files=len(truth), families=len(set(groups)), file_rps=rps.mean(),
                family_rps=fam.mean(), sd_across_draws=fam.std(ddof=1) if len(fam) > 1 else None,
                ce=-(p * np.log(q)).sum(-1).mean(), tvd=0.5*np.abs(q-p).sum(-1).mean(),
                forecast_mean=pred.mean(), observed_mean=truth.mean(), bias=residual.mean(),
                mae=np.abs(residual).mean(), pearson=correlation(stats.pearsonr),
                spearman=correlation(stats.spearmanr), kendall=correlation(stats.kendalltau))


def shift_bounds(delta, p, groups):
    """The same replacement distribution per file must apply to all its draws."""
    def aggregate(v):
        return float(family_means(v, groups).mean())
    v = delta.mean(0)
    point = aggregate((p*v).sum(-1))
    lo, hi = aggregate(v.min(-1)), aggregate(v.max(-1))
    end = lo if point > 0 else hi
    crossing = None if point * end > 0 else (point / (point-end) if point else 0.0)
    return dict(minimum=lo, maximum=hi, fraction=crossing)


def contrasts(d, forecasts):
    p, groups = d["P"], d["family"]
    draw = np.random.default_rng(94030).integers(25, size=(50_000, 25))
    results = {}
    for model in fit.HEADS:
        other = cost(forecasts["matched_other_" + model])
        for base in ("average", "matched_same_" + model):
            delta = other - cost(forecasts[base])
            file_gap = (delta * p).sum(-1).mean(0)
            family_gap = family_means(file_gap, groups)
            sample = family_gap[draw].mean(1)
            point = family_gap.mean()
            low, high = np.quantile(sample, [0.00625, 0.99375])
            cohort = {}
            for source in fit.SOURCES:
                ix = d["set"] == source
                cohort[source] = family_means(file_gap[ix], groups[ix]).mean()
            row = dict(estimate=point, file_gap=file_gap.mean(), target=cohort,
                       interval95=np.quantile(sample, [0.025, 0.975]).tolist(),
                       interval9875=[low, high], family_gaps=family_gap.tolist(),
                       positive=int(sum(family_gap > 0)), negative=int(sum(family_gap < 0)),
                       interval_sign="positive" if low > 0 else "negative" if high < 0 else "unresolved")
            if base == "average":
                row["shift"] = shift_bounds(delta, p, groups)
                sd = family_gap.std(ddof=1)
                row["family_sd"] = sd
                row["detectable_51"] = {str(a): (stats.norm.ppf(1-a/2) + stats.norm.ppf(.8))
                                         * sd / np.sqrt(51) for a in (0.05, 0.0125)}
                row["screen"] = bool(high < 0 and max(cohort.values()) < 0)
            results[model + "_vs_" + ("average" if base == "average" else "same")] = row
    return results


def analyze(dest):
    d = fit.load()
    forecast, logs = read(d, dest)
    panels = {}
    for subset in ("all", *fit.SOURCES):
        ix = np.ones(175, dtype=bool) if subset == "all" else (d["set"] == subset)
        panels[subset] = {name: metrics(q[:, ix], d["P"][ix], d["family"][ix])
                          for name, q in forecast.items()}
    return dict(optimizers=logs, metrics=panels, contrasts=contrasts(d, forecast),
                family_order=sorted(set(d["family"])),
                provisional=any(log[m] != log["fits_per_head"] for k, log in logs.items()
                                if k.startswith("matched") for m in fit.HEADS))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else fit.HERE
    summary = analyze(out)
    (out / "summary.json").write_text(json.dumps(summary, sort_keys=True, indent=2, allow_nan=False) + "\n")
    for key, result in summary["contrasts"].items():
        print(key, {k: v for k, v in result.items() if k != "family_gaps"})

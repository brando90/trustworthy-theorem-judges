"""Hold the training family identities fixed while changing the source cohort."""
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = next(p / 'experiments' for p in HERE.parents if (p / 'experiments/README.md').is_file())
(PREV,) = [p for dr in (BASE, BASE / 'archive') for p in dr.glob("94_test_two_judges_*")]
sys.path.insert(0, str(PREV))
import fit
import analyze
import numpy as np
from scipy import stats

COUNTS = np.array([i.bit_count() for i in range(128)])
BITS = np.arange(128)[:, None] >> np.arange(7) & 1


def design(d):
    fam = d["family"]
    old, new = [set(fam[d["set"] == s]) for s in fit.SOURCES]
    shared = sorted(old & new)
    assert (len(shared), len(old - new), len(new - old)) == (7, 8, 10)
    te = np.flatnonzero(~np.isin(fam, shared))
    blocks = np.empty((20, 7, 2, 3), dtype=int)
    for draw in range(20):
        rng = np.random.default_rng([951230, draw])
        for j, group in enumerate(shared):
            for s, source in enumerate(fit.SOURCES):
                ix = np.flatnonzero((fam == group) & (d["set"] == source))
                task = rng.choice(sorted(set(d["task"][ix])))
                rows = sorted(ix[d["task"][ix] == task], key=d["item"].__getitem__)
                blocks[draw, j, s] = rng.choice(rows, 3, replace=False)
    train = np.sort(blocks[:, np.arange(7), BITS].reshape(20, 128, 21), axis=-1)
    assert not np.intersect1d(te, train).size and len(te) + sum(np.isin(fam, shared)) == 175
    assert np.all(np.diff(train, axis=-1) > 0)
    assert np.all(np.sort(fam[train], axis=-1) == np.repeat(shared, 3))
    assert np.all((d["set"][train] == "new").sum(axis=-1) == COUNTS * 3)
    assert len(np.unique(BITS, axis=0)) == 128 and sum(np.isin(COUNTS, [3, 4])) == 70
    return train, te


def fit_all(d, dest):
    tr, te = design(d)
    predictions = np.empty((20, 128, len(te), 6))
    ok = np.zeros((20, 128), dtype=bool)
    start = time.monotonic()
    for draw, ix in enumerate(tr):
        for mask, rows in enumerate(ix):
            m = fit.candidate.fit_fg8(d["lp"][rows], d["x"][rows], d["isnew"][rows], d["P"][rows])
            out = m.predict(d["lp"][te], d["x"][te], d["isnew"][te])
            fit.check_q(out)
            predictions[draw, mask] = out
            ok[draw, mask] = m.optimizer_success
        print(f"{draw+1}/20 blocks, {ok[:draw+1].sum()}/{(draw+1)*128} converged", flush=True)
    dest.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(dest / "swaps.npz", train=tr, target=te, forecast=predictions, converged=ok)
    print("Fit time in seconds", round(time.monotonic() - start, 3))


def evaluate(d, dest):
    train, te = design(d)
    with np.load(dest / "swaps.npz", allow_pickle=False) as a:
        np.testing.assert_array_equal(train, a["train"])
        np.testing.assert_array_equal(te, a["target"])
        q, ok = a["forecast"], a["converged"]
    assert q.shape == (20, 128, len(te), 6) and ok.shape == (20, 128)
    fit.check_q(q)
    mixed = np.isin(COUNTS, [3, 4])
    rng = np.random.default_rng(951231)
    panels, deltas, samples = {}, {}, {}
    for s, target in enumerate(fit.SOURCES):
        ix = d["set"][te] == target
        rows = te[ix]
        groups, p = d["family"][rows], d["P"][rows]
        pred = q[:, :, ix, :]
        n = len(set(groups))
        assert n == (8, 10)[s]
        baseline = d["average"][rows]
        rps = analyze.family_means((analyze.cost(pred)*p).sum(-1), groups)
        base = analyze.family_means((analyze.cost(baseline)*p).sum(-1), groups)
        same, other = 127 * s, 127 * (1-s)
        gaps = np.stack([(rps[:, other] - rps[:, same]).mean(0),
                         rps[:, mixed].mean((0, 1)) - base])
        deltas[target] = gaps.mean(-1)
        resample = rng.integers(n, size=(50000, n))
        samples[target] = gaps[:, resample].mean(-1)
        panel = dict(tasks=len(set(d["task"][rows])), files=len(rows), ratings=int(d["C"][rows].sum()),
                     families=sorted(set(groups)), gaps=gaps.tolist(), balanced=rps[:, mixed].mean(),
                     average=analyze.metrics(baseline[None, :, :], p, groups), by_count=[])
        for k in range(8):
            mask = COUNTS == k
            scores = analyze.metrics(pred[:, mask].reshape(-1, len(rows), 6), p, groups)
            by_draw = rps[:, mask].mean(axis=(1, 2))
            np.testing.assert_allclose(scores["family_rps"], by_draw.mean())
            scores["sd_over_models"] = scores.pop("sd_across_draws")
            scores.update(new_blocks=k, assignments=int(mask.sum()), draw_sd=by_draw.std(ddof=1))
            panel["by_count"].append(scores)
        panels[target] = panel
    contrasts = {}
    for i, name in enumerate(("transfer_minus_same", "balanced_minus_average")):
        values = np.array([v[i] for v in deltas.values()])
        sample = (samples["old"][i] + samples["new"][i]) / 2
        lo, hi = np.quantile(sample, [0.0125, 0.9875])
        direction = 1 if i == 0 else -1
        if min(values*direction) > 0 and min(lo*direction, hi*direction) > 0:
            status = "supported"
        elif max(lo*direction, hi*direction) < 0:
            status = "contradicted"
        else:
            status = "unresolved"
        contrasts[name] = dict(older=values[0], newer=values[1], mean=values.mean(),
                               interval95=np.quantile(sample, [.025, .975]).tolist(),
                               interval975=[lo, hi], status=status)
    return dict(panels=panels, contrasts=contrasts, converged=int(ok.sum()), fits=int(ok.size),
                provisional=not bool(ok.all()), receipt=fit.candidate.sha256(dest / "swaps.npz"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    data = fit.load()
    fit_all(data, target)
    result = evaluate(data, target)
    (target / "summary.json").write_text(json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n")
    print(result["contrasts"])

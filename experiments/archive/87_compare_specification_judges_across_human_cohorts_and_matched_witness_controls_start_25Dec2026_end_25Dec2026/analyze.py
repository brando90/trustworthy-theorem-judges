"""Paired diagnostics on opened forecasts. Run with Python 3, numpy, scipy, matplotlib."""

from collections import Counter
from pathlib import Path
import hashlib
import json
import sys

import numpy as np
from scipy.stats import kendalltau, pearsonr, spearmanr

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "experiments/README.md").is_file())
SEED = 2026122587
OPUS, NEON, CARBON = "claude-opus-5-5", "gemini-4-neon-high", "gemini-4-carbon-high"
MANIFEST = {}


def home(number):
    (path,) = (ROOT / "experiments").glob(f"{number}_*")
    return path


def record(path):
    data = path.read_bytes()
    MANIFEST[str(path.relative_to(ROOT))] = hashlib.sha256(data).hexdigest()
    return data


def load(n, name):
    data = record(home(n) / "results" / name)
    if name.endswith(".jsonl"):
        return [json.loads(line) for line in data.splitlines() if line.strip()]
    return json.loads(data)


def index(rows, field="item_id"):
    result = {}
    for row in rows:
        key = row[field]
        if key in result:
            raise ValueError(f"Duplicate {key}")
        result[key] = row
    return result


def predictions(n, model):
    rows = load(n, f"preds{n}_{model}.jsonl")
    assert all(r["model"] == model for r in rows)
    ok = [r for r in rows if r["status"] == "ok"]
    return index(ok, "req_id" if n in (81, 85) else "item_id"), dict(
        Counter(row["status"] for row in rows)
    )


def prob(rows):
    p = np.asarray(rows, float)
    assert p.ndim == 2 and p.shape[1] == 6 and np.all(np.isfinite(p)) and np.all(p >= 0)
    np.testing.assert_allclose(p.sum(1), 1, atol=1e-5)
    return p / p.sum(1, keepdims=True)


def hist(ratings):
    assert all(len(r) and all(int(k) == k and 0 <= k <= 5 for k in r) for r in ratings)
    return prob(
        [np.bincount(np.asarray(r, int), minlength=6) / len(r) for r in ratings]
    )


def losses(q, h):
    """Expected per-rating normalized RPS, with the within-file variance retained."""
    f, g = [np.cumsum(x, axis=1)[:, :-1] for x in (q, h)]
    return ((f - g) ** 2 + g * (1 - g)).mean(1)


def paired(delta, tasks):
    names, groups = np.unique(tasks, return_inverse=True)
    sums = np.bincount(groups, weights=delta)
    sizes = np.bincount(groups)
    rng = np.random.default_rng(SEED)
    draws = rng.integers(len(names), size=(10000, len(names)))
    boots = sums[draws].sum(1) / sizes[draws].sum(1)
    signs = 2 * rng.integers(2, size=draws.shape) - 1
    count = (np.abs(signs @ sums) >= abs(sums.sum()) - 1e-12).sum()
    loo = (sums.sum() - sums) / (sizes.sum() - sizes)
    return dict(
        mean=delta.mean(),
        ci95=np.quantile(boots, [0.025, 0.975]).tolist(),
        p_flip=float((1 + count) / 10001),
        task_wins=int((sums < 0).sum()),
        drop_one_range=[loo.min(), loo.max()],
    )


def score(pred, ratings, tasks, contrasts):
    h = hist(ratings)
    y = h @ np.arange(6)
    metrics, values = {}, {}
    for name, matrix in pred.items():
        q = prob(matrix)
        x = q @ np.arange(6)
        safe = np.maximum(q, 1e-6)
        safe /= safe.sum(1, keepdims=True)
        values[name] = losses(q, h)
        np.testing.assert_allclose(
            values[name], base.rps_rating_level(q, ratings), atol=1e-12
        )
        cor = (
            [None] * 3
            if np.ptp(x) < 1e-12 or np.ptp(y) < 1e-12
            else [float(fn(x, y).statistic) for fn in (pearsonr, spearmanr, kendalltau)]
        )
        metrics[name] = dict(
            rps=values[name].mean(),
            ce=-(h * np.log(safe)).sum(1).mean(),
            tvd=np.abs(h - q).sum(1).mean() / 2,
            mean=x.mean(),
            bias=(x - y).mean(),
            mae=np.abs(x - y).mean(),
            pearson=cor[0],
            spearman=cor[1],
            kendall=cor[2],
        )
    return dict(
        tasks=len(set(tasks)),
        files=len(y),
        ratings=sum(map(len, ratings)),
        human_mean=y.mean(),
        scores=metrics,
        contrasts={
            f"{a} - {b}": paired(values[a] - values[b], tasks) for a, b in contrasts
        },
    )


sys.path.insert(0, str(home(78) / "scripts"))
import run_exp78 as base  # noqa: E402


def transfer():
    items, forecasts, sources = base.load_exp50()
    MANIFEST.update({v["path"]: v["sha256"] for v in sources.values()})
    ids = sorted(items)
    tasks, folds, cohort = (
        np.array([items[i][key] for i in ids]) for key in ("task", "fold", "set")
    )
    ratings = [items[i]["rats"] for i in ids]
    assert len(ids) == 175 and len(set(tasks)) == 50 and sum(map(len, ratings)) == 449
    assert all(len(set(folds[tasks == t])) == 1 for t in tasks)
    h = hist(ratings)
    y = h @ np.arange(6)
    f = h.cumsum(1)[:, :-1]
    grid = np.arange(6)
    p = {k: prob([v[i] for i in ids]) for k, v in forecasts.items()}
    assert abs(losses(p["set_aware_const"], h).mean() - 0.11861218) < 1e-8
    components = [p[k] for k in ("A_argon", "A_opus", "A_astra")]
    mu = np.column_stack([q @ grid for q in components])
    std = np.column_stack(
        [
            np.sqrt((q * (grid - m[:, None]) ** 2).sum(1))
            for q, m in zip(components, mu.T)
        ]
    )
    x = np.column_stack([mu, std])
    methods = ["M2_pearson_raw", "M2_pearson_recal", "M4_rps", "M4_ce", "M4_brier"]
    methods.extend(["means_only", "mixture"])
    means_only = np.column_stack([mu, np.zeros_like(std)])
    out = {}
    for src, dst in (("old", "new"), ("new", "old")):
        train, test = cohort == src, cohort == dst
        assert not set(tasks[train]) & set(tasks[test])
        assert set(folds[train]) == set(range(5))
        preds = dict(
            average=p["A_ensemble"][test],
            constant=np.tile(h[train].mean(0), (test.sum(), 1)),
        )
        choices, calls, problems = {}, Counter(), []
        # Keep the original estimator and record every optimizer termination,
        # including the ones hidden by the legacy solver's success return.
        original = base.minimize

        def tracked(*args, **kwargs):
            result = original(*args, **kwargs)
            calls[kwargs["method"]] += 1
            if not result.success:
                problems.append(
                    [method, lam, fold, kwargs["method"], str(result.message)]
                )
            return result

        def fit(a, b, method, lam):
            assert not (a & b).any() and not (a & test).any()
            if method == "mixture":
                return prob(
                    base.fit_predict_family_A(
                        [q[a] for q in components],
                        h[a],
                        f[a],
                        y[a],
                        [q[b] for q in components],
                        "M4_rps",
                        lam,
                    )
                )
            features = x if method != "means_only" else means_only
            loss_name = method if method != "means_only" else "M4_rps"
            return prob(
                base.fit_predict_family_B(
                    features[a], h[a], f[a], y[a], features[b], loss_name, lam
                )
            )

        base.minimize = tracked
        try:
            for method in methods:
                risk = []
                for lam in base.LAM_GRID:
                    val = np.full(h.shape, np.nan)
                    for fold in range(5):
                        a, b = train & (folds != fold), train & (folds == fold)
                        assert len(set(tasks[b])) == 5
                        val[b] = fit(a, b, method, lam)
                    risk.append(losses(prob(val[train]), h[train]).mean())
                lam = base.LAM_GRID[
                    next(j for j, r in enumerate(risk) if r <= min(risk) + 1e-12)
                ]
                fold = "refit"
                choices[method] = dict(penalty=lam, validation_rps=risk)
                preds[method] = fit(train, test, method, lam)
        finally:
            base.minimize = original
        result = score(
            preds,
            [r for r, keep in zip(ratings, test) if keep],
            tasks[test],
            [("M4_rps", k) for k in preds if k != "M4_rps"]
            + [
                ("average", "constant"),
                ("means_only", "average"),
                ("mixture", "average"),
            ],
        )
        assert len(choices) == 7
        out[f"{src}_to_{dst}"] = dict(
            **result,
            choices=choices,
            optimizer_calls=dict(calls),
            optimizer_warnings=problems,
        )
    return out


def natural():
    full = index(load(86, "stage1_wild100_untruncated.json")["items"])
    audit = index(
        [
            r
            for r in load(28, "input_hash_audit_11-26-2026.json")["items"]
            if r["set"] == "new"
        ],
        "item",
    )
    assert full.keys() == audit.keys() and len(full) == 100
    for i, r in full.items():
        assert (r["lean_sha256"], r["py_sha256"]) == (
            audit[i]["cand_sha256"],
            audit[i]["py_sha256"],
        )
    s = index(load(86, "wild_slice40.json"))
    prior = index(load(82, "wild_slice32.json"))
    common = set(s) & set(prior)
    assert len(common) == 25 and len(s) == 40
    for i in s:
        assert all(
            s[i][k] == full[i][k]
            for k in ("task", "ratings", "lean_sha256", "py_sha256")
        )
        if i in common:
            assert all(
                s[i][k] == prior[i][k] for k in ("task", "ratings", "candidate_file")
            )
    gold = index(
        [r for r in load(28, "h4_agy_opus_11-26-2026.jsonl") if r["status"] == "ok"],
        "id",
    )
    assert full.keys() <= gold.keys()
    extreme = {s[i]["task"] for i in s if i.endswith(("item031", "item065", "item069"))}
    assert extreme == {
        "task_18_topological_sorting",
        "task_01_heap_sort",
        "task_17_heapsort_algorithm",
    }
    assert Counter(gold[i]["lane"] for i in s) == {"agy_opus": 37, "claude_opus_cli": 3}
    out = dict(
        common_files=len(common),
        common_tasks=len({s[i]["task"] for i in common}),
        excluded_tasks=sorted(extreme),
        matched_hashes=len(full),
        flags={},
    )
    receipts = load(86, "witness_receipts86.jsonl")
    for model in (OPUS, NEON, CARBON):
        pred, attempts = predictions(86, model)
        flags = index([r for r in receipts if r["model"] == model])
        assert flags.keys() == pred.keys() <= s.keys()
        assert len(flags) == (39 if model == CARBON else 40)
        earlier = predictions(82, model)[0] if model != CARBON else {}
        if earlier:
            assert common <= earlier.keys()
        counts = dict(attempts=attempts, missing=sorted(s.keys() - pred.keys()))
        for label, pool in (
            ("all", set(s)),
            ("without_extremes", {i for i in s if s[i]["task"] not in extreme}),
            ("common", common),
        ):
            if label == "common" and not earlier:
                continue
            counts[label] = {}
            assert Counter(s[i]["stratum"] for i in s) == {"low": 20, "high_5": 20}
            for level in ("low", "high_5"):
                ids = sorted(i for i in pool if i in pred and s[i]["stratum"] == level)
                raw = {i for i in ids if pred[i]["verdict"] == "defective"}
                after = {i for i in ids if flags[i]["flagged"]}
                strict = {i for i in ids if flags[i]["strict_symbol_flagged"]}
                assert strict <= after <= raw
                cell = dict(
                    n=len(ids), raw=len(raw), filtered=len(after), strict=len(strict)
                )
                if label == "common":
                    before = {i for i in ids if earlier[i]["verdict"] == "defective"}
                    cell.update(
                        raw82=len(before),
                        lost=len(before - raw),
                        gained=len(raw - before),
                    )
                counts[label][level] = cell
            assert sum(v["n"] for v in counts[label].values()) == len(
                pool & pred.keys()
            )
        assert counts["all"]["high_5"]["n"] == 20
        # Match the original bootstrap order and keep its undefined draws visible.
        names = sorted({s[i]["task"] for i in flags})
        sizes = Counter(s[i]["task"] for i in flags)
        marked = Counter(s[i]["task"] for i in flags if flags[i]["flagged"])
        rng = np.random.default_rng(
            2026122586 + 400 + (OPUS, NEON, CARBON).index(model)
        )
        draw = rng.integers(0, len(names), size=(10000, len(names)))
        nf = np.array([marked[t] for t in names])[draw].sum(1)
        nt = np.array([sizes[t] for t in names])[draw].sum(1)
        counts["undefined_bootstraps"] = int(((nf == 0) | (nf == nt)).sum())
        out["flags"][model] = counts
        if model != OPUS:
            continue
        for label in ("all", "without_extremes"):
            ids = sorted(i for i in s if label == "all" or s[i]["task"] not in extreme)
            tasks = np.array([s[i]["task"] for i in ids])
            ratings = [s[i]["ratings"] for i in ids]
            h = hist(ratings)
            estimates = dict(
                gold=[gold[i]["parsed"]["probs"] for i in ids],
                witness=[pred[i]["probs"] for i in ids],
                constant=[h[tasks != t].mean(0) for t in tasks],
            )
            out[label] = score(
                estimates,
                ratings,
                tasks,
                [("gold", "witness"), ("gold", "constant"), ("witness", "constant")],
            )
    return out


def agreement(n, count):
    rows = load(n, f"witness_receipts{n}.jsonl")
    result = {}
    assert len(rows) == 9 * count
    for model in sorted({r["model"] for r in rows}):
        cert = index([r for r in rows if r["model"] == model])
        calls, attempts = predictions(n, model)
        assert len(cert) == 3 * count and len(calls) == 6 * count
        p = []
        key = "p_valid" if n == 85 else "p_sound"
        for i, r in cert.items():
            text = calls["M1_equiv__" + i]
            witness = calls["M1_RefFree_DualWitness__" + i]
            assert text["item_id"] == witness["item_id"] == i
            assert r["y"] == int(r["variant"] == "equiv_rewrite")
            assert witness[key] == r[key]
            p.append(text[key])
        y = np.array([r["y"] for r in cert.values()])
        tasks = np.array([r["task_id"] for r in cert.values()])
        assert set(Counter(tasks).values()) == {3} and y.sum() == count
        hard = (np.array(p) >= 0.5).astype(float)
        indicator = np.array([1 - int(r["certified"]) for r in cert.values()])
        assert np.all((0 <= np.array(p)) & (np.array(p) <= 1))
        result[model] = dict(
            attempts=attempts,
            items=len(y),
            defects=int((y == 0).sum()),
            disagreements=int((hard != indicator).sum()),
            raw_rps=np.mean((np.array(p) - y) ** 2),
            hard_rps=np.mean((hard - y) ** 2),
            cert_rps=np.mean((indicator - y) ** 2),
            hard_fa=int(((hard == 0) & (y == 1)).sum()),
            cert_fa=int(((indicator == 0) & (y == 1)).sum()),
            verified=int(((indicator == 0) & (y == 0)).sum()),
            delta=paired((indicator - y) ** 2 - (hard - y) ** 2, tasks),
        )
    assert len(result) == 3
    return result


def checks():
    h = hist([[0], [5], [0, 5]])
    np.testing.assert_array_equal(losses(h, h), [0, 0, 0.25])
    np.testing.assert_array_equal(losses(h[::-1], h), [0.25, 0, 0.5])
    np.testing.assert_array_equal(losses(h[[1, 0]], h[:2]), [1, 1])
    assert paired(np.zeros(3), ["x", "x", "y"])["ci95"] == [0.0, 0.0]
    assert paired(np.zeros(3), ["x", "x", "y"])["p_flip"] == 1
    x = np.tile(np.array([[-1.0] * 6, [1.0] * 6]), (3, 1))
    h = np.tile(h[:2], (3, 1))

    def train(features):
        q = base.fit_predict_family_B(
            features, h, h.cumsum(1)[:, :-1], h @ np.arange(6), features, "M4_rps", 0.0
        )
        return losses(q, h).mean()

    assert train(x) < 0.001 and abs(train(x * 0) - 0.25) < 0.001


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    checks()
    print("Score, pairing, blank-feature and tiny-fit controls passed", flush=True)
    for n in (72, 78):
        record(home(n) / "scripts" / f"run_exp{n}.py")
    path = HERE / "inputs.sha256"
    if path.exists():
        for row in path.read_text().splitlines():
            digest, name = row.split("  ", 1)
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise ValueError(f"Frozen input changed: {name}")
    output = dict(
        natural=natural(), scalar=agreement(81, 40), structured=agreement(85, 30)
    )
    print("Paired file and witness joins passed", flush=True)
    output["transfer"] = transfer()
    manifest = "".join(f"{sha}  {name}\n" for name, sha in sorted(MANIFEST.items()))
    if path.exists() and path.read_text() != manifest:
        raise ValueError("Input inventory changed")
    path.write_text(manifest)
    (HERE / "summary.json").write_text(
        json.dumps(output, indent=2, allow_nan=False) + "\n"
    )
    print("Done")

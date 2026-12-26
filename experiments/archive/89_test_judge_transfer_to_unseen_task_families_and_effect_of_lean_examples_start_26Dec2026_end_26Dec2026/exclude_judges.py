"""Source-only validation with each nonempty subset of frozen probability forecasts."""
from itertools import combinations
import json
from pathlib import Path
import numpy as np

import family

HERE = Path(__file__).resolve().parent
INPUTS = ("A_argon", "A_opus", "A_astra")
METHODS = ("M4_rps", "M2_pearson_recal", "M4_ce", "M4_brier")


def fit_ordinal(base, X_tr, emp_tr, F_tr, hm_tr, X_te, method: str, lam: float) -> np.ndarray:
    # Experiment 78 family B restricted to the used methods.
    # Only the two fixed-length initializers now depend on the input width.
    assert method in METHODS and X_tr.shape[1] in (2, 4, 6)
    mu = X_tr.mean(axis=0)
    sd = X_tr.std(axis=0) + 1e-8
    Ztr = (X_tr - mu) / sd
    Zte = (X_te - mu) / sd
    d = Ztr.shape[1]
    init_cuts = np.array([-2.0, 0.0, 0.0, 0.0, 0.0])

    if method == "M2_pearson_recal":
        # Ridge-regularized Pearson maximization (equivalent to unit-norm regularized direction)
        def loss_b(beta):
            s = Ztr @ beta
            return base.neg_pearson(s, hm_tr) + 0.01 * lam * float(np.sum(beta ** 2)) + 1e-4 * (float(np.sum(beta ** 2)) - 1.0) ** 2
        b0 = np.r_[np.ones(d // 2), np.zeros(d // 2)] / np.sqrt(d // 2)
        beta_opt, _ = base.fit_solve(loss_b, b0, bounds=[(-5.0, 5.0)] * d)
        s_tr = Ztr @ beta_opt
        s_te = Zte @ beta_opt
        # Leak-free in-fold ordinal recalibration on frozen Pearson scalar score
        def loss_head(p):
            a = float(np.exp(np.clip(p[0], -3.0, 3.0)))
            Q = base.ord_probs_from_score(a * s_tr, p[1:])
            return base.proper_loss(Q, emp_tr, F_tr, "rps")
        p_opt, _ = base.fit_solve(loss_head, np.concatenate([[0.0], init_cuts]))
        a = float(np.exp(np.clip(p_opt[0], -3.0, 3.0)))
        return base.ord_probs_from_score(a * s_te, p_opt[1:])
    else:
        loss_name = method.split("_")[1]
        def loss_all(x):
            beta = x[:d]
            cuts = x[d:]
            Q = base.ord_probs_from_score(Ztr @ beta, cuts)
            return base.proper_loss(Q, emp_tr, F_tr, loss_name) + 0.01 * lam * float(np.sum(beta ** 2))
        x0 = np.concatenate([np.r_[np.full(d // 2, 0.5), np.zeros(d // 2)], init_cuts])
        x_opt, _ = base.fit_solve(loss_all, x0)
        return base.ord_probs_from_score(Zte @ x_opt[:d], x_opt[d:])


def train(audit, x, hist, tasks, folds, src, dst, method):
    base = audit.base
    train_tasks = set(tasks[src])
    assert len(train_tasks) == 25 and train_tasks.isdisjoint(tasks[dst])
    assert set(folds[src]) == set(range(5)) and not (src & dst).any()
    calls, warnings = [], []
    original = base.minimize

    def tracked(*args, **kwargs):
        result = original(*args, **kwargs)
        calls.append(kwargs["method"])
        if not result.success:
            warnings.append((float(lam), fold, str(result.message)))
        return result

    def fit(a, b):
        assert not (a & b).any() and not (a & dst).any()
        assert set(tasks[a]).isdisjoint(tasks[b])
        h = hist[a]
        return audit.prob(fit_ordinal(base,
            x[a], h, h.cumsum(1)[:, :-1], h @ np.arange(6), x[b], method, lam))

    risk = []
    base.minimize = tracked
    try:
        for lam in base.LAM_GRID:
            validation = np.full_like(hist, np.nan, dtype=float)
            for fold in range(5):
                a, b = src & (folds != fold), src & (folds == fold)
                assert len(set(tasks[b])) == 5
                validation[b] = fit(a, b)
            risk.append(float(audit.losses(audit.prob(validation[src]), hist[src]).mean()))
        assert np.isfinite(risk).all()
        lam = base.LAM_GRID[next(i for i, v in enumerate(risk) if v <= min(risk) + 1e-12)]
        fold = "refit"
        prediction = fit(src, dst)
    finally:
        base.minimize = original
    return prediction, dict(penalty=float(lam), validation_rps=risk,
                            optimizer_calls=len(calls), warnings=warnings)


def score(audit, preds, h, groups, ratings, mask):
    scores = {}
    values = {}
    for key, q in preds.items():
        q = audit.prob(q[mask])
        assert len(q) == mask.sum()
        clip = np.maximum(1e-6, q)
        clip /= clip.sum(1, keepdims=True)
        values[key] = audit.losses(q, h[mask])
        scores[key] = dict(rps=float(values[key].mean()),
                           ce=float(-(h[mask]*np.log(clip)).sum(1).mean()),
                           tvd=float(abs(q - h[mask]).sum(1).mean()/2))
    paired = {}
    for key in ("average", "M2_pearson_recal"):
        diff = values["M4_rps"] - values[key]
        item = family.paired(diff, groups[mask])
        np.testing.assert_allclose(item["mean"], scores["M4_rps"]["rps"]-scores[key]["rps"],
                                   rtol=0, atol=1e-12)
        paired["M4_rps - " + key] = item
    return dict(files=int(mask.sum()), families=len(set(groups[mask])),
                ratings=int(ratings[mask].sum()), scores=scores, paired_rps=paired)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    audit, original, frozen, provenance = family.reproduce()
    records, forecasts, sources = audit.base.load_exp50()
    assert all(audit.MANIFEST[v["path"]] == v["sha256"] for v in sources.values())
    keys = sorted(records)
    tasks, folds, cohort = (np.array([records[i][k] for i in keys])
                            for k in ("task", "fold", "set"))
    h = audit.hist([records[i]["rats"] for i in keys])
    counts = np.array([len(records[i]["rats"]) for i in keys])
    mapping = family.families()
    groups = np.array([mapping[t] for t in tasks])
    p = {k: audit.prob([forecasts[k][i] for i in keys]) for k in INPUTS}
    output = {}
    for n in (3, 2, 1):
        for names in combinations(INPUTS, n):
            block = output["+".join(names)] = {}
            mu = np.column_stack([p[k] @ np.arange(6) for k in names])
            sd = np.column_stack([np.sqrt((p[k]*(np.arange(6)-m[:,None])**2).sum(1))
                                  for k, m in zip(names, mu.T)])
            x = np.column_stack([mu, sd])
            assert x.shape == (175, 2*n)
            for source, target in (("old", "new"), ("new", "old")):
                direction = source + "_to_" + target
                src, dst = cohort == source, cohort == target
                # Match the historical floor before normalization and after averaging.
                # A singleton retains its original probabilities.
                if n == 1:
                    avg = p[names[0]][dst]
                else:
                    avg = audit.prob([audit.base.norm_prob(np.mean(
                        [forecasts[k][i] for k in names], axis=0))
                        for i, keep in zip(keys, dst) if keep])
                preds = {"average": avg}
                choices = {}
                for method in METHODS:
                    preds[method], choices[method] = train(
                        audit, x, h, tasks, folds, src, dst, method)
                if n == 3:
                    assert np.array_equal(tasks[dst], original[target][2])
                    for method, values in preds.items():
                        np.testing.assert_allclose(values, original[target][0][method],
                                                   rtol=0, atol=1e-10)
                        if method != "average":
                            check = frozen[direction]["choices"][method]
                            for field in ("penalty", "validation_rps"):
                                np.testing.assert_allclose(choices[method][field], check[field],
                                                           rtol=0, atol=1e-10)
                unseen = ~np.isin(groups[dst], np.unique(groups[src]))
                assert unseen.sum() == (40 if target == "new" else 27)
                assert set(groups[dst][unseen]).isdisjoint(groups[src])
                result = block[direction] = {"choices": choices}
                for label, mask in (("all", np.ones_like(unseen)), ("unseen", unseen)):
                    result[label] = score(audit, preds, h[dst], groups[dst], counts[dst], mask)
                    if n == 3 and label == "all":
                        for k in preds:
                            for metric, v in result[label]["scores"][k].items():
                                np.testing.assert_allclose(v, frozen[direction]["scores"][k][metric],
                                                           rtol=0, atol=1e-10)
                print(names, direction, sum(len(c["warnings"]) for c in choices.values()),
                      "warnings", flush=True)
    assert len(output) == 7
    info = dict(reference_replay=provenance, subsets=output)
    (HERE/"excluded_judges.json").write_text(json.dumps(info, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()

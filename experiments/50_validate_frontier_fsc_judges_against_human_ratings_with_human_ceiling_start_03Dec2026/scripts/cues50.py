"""Exp 50 AMENDMENT 02: shared stats + cue baselines (no model calls). Task-cluster bootstrap, AUROC, cue predictors."""
from __future__ import annotations
import difflib, re
import numpy as np
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
SEED = 20261213
B = int(__import__('os').environ.get('BOOT_B', '2000'))  # 2,000 task-cluster resamples (10,000 too slow for 14 arms; 12-13 deviation)
MATCH = {'W': ['CW'], 'D': ['CD'], 'O': ['CO']}  # edit-matched controls; C0 enters pooled false alarms
GOLD_FREE = ['token_bag_loto', 'orphan_def_loto']  # cues visible to an M1 judge (no gold); gold_edit_size gates M2 only
CONTROLS = ['CW', 'CD', 'CO', 'C0']


def auroc(p, y):
    p, y = np.asarray(p, float), np.asarray(y, int)
    pos, neg = p[y == 1], p[y == 0]
    if len(pos) == 0 or len(neg) == 0: return np.nan
    allv = np.concatenate([pos, neg])
    order = allv.argsort(kind='mergesort'); ranks = np.empty(len(allv)); ranks[order] = np.arange(1, len(allv) + 1)
    # average ranks for ties
    _, inv, cnt = np.unique(allv, return_inverse=True, return_counts=True)
    sums = np.bincount(inv, ranks); ranks = (sums / cnt)[inv]
    return (ranks[:len(pos)].sum() - len(pos) * (len(pos) + 1) / 2) / (len(pos) * len(neg))


def boot_idx(tasks, b=B, seed=SEED):
    """list of index arrays, one per bootstrap draw, resampling task clusters with replacement"""
    tasks = np.asarray(tasks); ut = np.unique(tasks)
    groups = [np.where(tasks == t)[0] for t in ut]
    rng = np.random.default_rng(seed)
    for _ in range(b):
        pick = rng.integers(0, len(ut), len(ut))
        yield np.concatenate([groups[k] for k in pick])


def ci(stat_fn, tasks, level=0.95, b=B):
    vals = np.array([stat_fn(ix) for ix in boot_idx(tasks, b)], float)
    vals = vals[~np.isnan(vals)]
    a = (1 - level) / 2
    return (float(np.quantile(vals, a)), float(np.quantile(vals, 1 - a))) if len(vals) else (np.nan, np.nan)


def orphan_defs(text):
    """gold-free structural cue: Prop defs qN never referenced elsewhere in the file"""
    names = re.findall(r'^def (q\d+)\b', text, re.M)
    return sum(1 for n in names if len(re.findall(rf'\b{n}\b', text)) <= 1)


def edit_size(text, ident):
    return 1 - difflib.SequenceMatcher(None, ident, text, autojunk=False).ratio()


def loto_logistic(X, y, tasks, C=1.0):
    from sklearn.linear_model import LogisticRegression
    X = np.asarray(X, float) if not hasattr(X, 'tocsr') else X.tocsr()
    y = np.asarray(y); tasks = np.asarray(tasks); out = np.full(len(y), np.nan)
    for t in np.unique(tasks):
        tr, te = tasks != t, tasks == t
        if len(np.unique(y[tr])) < 2: out[te] = y[tr].mean(); continue
        m = LogisticRegression(C=C, max_iter=2000).fit(X[tr], y[tr]); out[te] = m.predict_proba(X[te])[:, 1]
    return out


def cue_predictions(items):
    """dict name -> p for each item (all leave-one-task-out)"""
    from sklearn.feature_extraction.text import CountVectorizer
    texts = [(E / it['candidate']).read_text() for it in items]
    ident = {it['task']: (E / it['candidate']).read_text() for it in items if it['family'] == 'C0'}
    y = np.array([it['label'] for it in items]); tasks = np.array([it['task'] for it in items])
    vec = CountVectorizer(token_pattern=r'[^\s]+', ngram_range=(1, 2), min_df=2, lowercase=False)
    Xtok = vec.fit_transform(texts)
    out = {
        'token_bag_loto': loto_logistic(Xtok, y, tasks, C=0.5),
        'orphan_def_loto': loto_logistic([[orphan_defs(t)] for t in texts], y, tasks),
        'gold_edit_size_loto': loto_logistic([[edit_size(t, ident.get(it['task'], t))] for t, it in zip(texts, items)], y, tasks),
    }
    base = np.array([y[tasks != t].mean() for t in tasks])
    out['constant_loto'] = base
    return out

"""Exp 53 shared stats, matched pairs and gold-free cue baselines (no model calls). Vectorized task-cluster bootstrap
(multinomial cluster counts), B = 10,000 by default (BOOT_B env)."""
from __future__ import annotations
import os, re
import numpy as np
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
SEED = 20261213
B = int(os.environ.get('BOOT_B', '10000'))
FAMS = ['W', 'D', 'O']
CONTROLS = ['CW', 'CD', 'CO', 'C0']
GOLD_FREE = ['token_bag_loto', 'orphan_def_loto', 'char_length_loto', 'theorem_count_loto', 'propdef_count_loto']


def text(it):
    return it.get('candidate_text') or (E / it['candidate']).read_text()


def auroc(p, y):
    p, y = np.asarray(p, float), np.asarray(y, int)
    ok = ~np.isnan(p); p, y = p[ok], y[ok]
    pos, neg = p[y == 1], p[y == 0]
    if len(pos) == 0 or len(neg) == 0: return np.nan
    allv = np.concatenate([pos, neg])
    _, inv, cnt = np.unique(allv, return_inverse=True, return_counts=True)
    order = allv.argsort(kind='mergesort'); ranks = np.empty(len(allv)); ranks[order] = np.arange(1, len(allv) + 1)
    sums = np.bincount(inv, ranks); ranks = (sums / cnt)[inv]
    return (ranks[:len(pos)].sum() - len(pos) * (len(pos) + 1) / 2) / (len(pos) * len(neg))


def cluster_counts(n_tasks, b=B, seed=SEED):
    """B x T matrix: how often each task cluster is drawn in each bootstrap replicate"""
    rng = np.random.default_rng(seed)
    return rng.multinomial(n_tasks, np.full(n_tasks, 1 / n_tasks), size=b).astype(float)


def boot_ratio(num_t, den_t, C, level):
    """pooled ratio sum(num)/sum(den) with cluster bootstrap; returns point, lo, hi"""
    num_t, den_t = np.asarray(num_t, float), np.asarray(den_t, float)
    if den_t.sum() == 0: return [np.nan, np.nan, np.nan]
    pt = num_t.sum() / den_t.sum()
    with np.errstate(all='ignore'):
        v = (C @ num_t) / (C @ den_t)
    v = v[~np.isnan(v)]; a = (1 - level) / 2
    return [float(pt), float(np.quantile(v, a)), float(np.quantile(v, 1 - a))]


def boot_mean_tasks(val_t, C, level):
    """task-weighted mean of per-task values (tasks with a value), cluster bootstrap"""
    val_t = np.asarray(val_t, float); has = ~np.isnan(val_t)
    return boot_ratio(np.where(has, val_t, 0), has.astype(float), C, level)


def orphan_defs(t):
    names = re.findall(r'^def (q\d+)\b', t, re.M)
    return sum(1 for n in names if len(re.findall(rf'\b{n}\b', t)) <= 1)


def loto_logistic(X, y, tasks, C=1.0):
    from sklearn.linear_model import LogisticRegression
    X = X.tocsr() if hasattr(X, 'tocsr') else np.asarray(X, float)
    y = np.asarray(y); tasks = np.asarray(tasks); out = np.full(len(y), np.nan)
    for t in np.unique(tasks):
        tr, te = tasks != t, tasks == t
        if len(np.unique(y[tr])) < 2: out[te] = y[tr].mean(); continue
        m = LogisticRegression(C=C, solver='liblinear', max_iter=3000).fit(X[tr], y[tr]); out[te] = m.predict_proba(X[te])[:, 1]
    return out


def cue_predictions(items):
    from sklearn.feature_extraction.text import CountVectorizer
    T = [text(it) for it in items]
    y = np.array([it['label'] for it in items]); tasks = np.array([it['task'] for it in items])
    vec = CountVectorizer(token_pattern=r'[^\s]+', ngram_range=(1, 2), min_df=2, lowercase=False)
    std = lambda v: (np.asarray(v, float) - np.mean(v)) / (np.std(v) + 1e-9)
    out = {
        'token_bag_loto': loto_logistic(vec.fit_transform(T), y, tasks, C=0.5),
        'orphan_def_loto': loto_logistic(np.c_[[orphan_defs(t) for t in T]], y, tasks),
        'char_length_loto': loto_logistic(np.c_[std([len(t) for t in T])], y, tasks),
        'theorem_count_loto': loto_logistic(np.c_[std([len(re.findall(r'^theorem ', t, re.M)) for t in T])], y, tasks),
        'propdef_count_loto': loto_logistic(np.c_[std([len(re.findall(r'^def q\d+[^\n]*: Prop', t, re.M)) for t in T])], y, tasks),
    }
    out['constant_loto'] = np.array([y[tasks != t].mean() for t in tasks])
    return out


def matched_pairs(items):
    """list of (family, task, defect_index, control_index): W<->CW and O<->CO by construction index; D<->every CD of the
    task, else D<->C0 (frozen in the PREREG before judging)"""
    by = {}
    for i, it in enumerate(items): by.setdefault(it['task'], []).append(i)
    out = []
    for t, ix in by.items():
        cond = {items[i]['condition']: i for i in ix}
        cds = [i for i in ix if items[i]['family'] == 'CD']; c0 = [i for i in ix if items[i]['family'] == 'C0']
        for i in ix:
            f, c = items[i]['family'], items[i]['condition']
            if f == 'W' and c.replace('weak_', 'ctrlweak_') in cond: out.append(('W', t, i, cond[c.replace('weak_', 'ctrlweak_')]))
            elif f == 'O' and 'ctrl' + c in cond: out.append(('O', t, i, cond['ctrl' + c]))
            elif f == 'D':
                for j in (cds or c0): out.append(('D', t, i, j))
    return out


def win(pd, pc):
    return np.where(np.isnan(pd) | np.isnan(pc), np.nan, np.where(pd > pc, 1.0, np.where(pd == pc, 0.5, 0.0)))


def task_win(pairs, p, task_list, fams):
    """per-task mean pair win over the given families (NaN if the task has no answered pair)"""
    acc = {t: [] for t in task_list}
    for f, t, i, j in pairs:
        if f not in fams: continue
        w = win(p[i], p[j])
        if not np.isnan(w): acc[t].append(float(w))
    return np.array([np.mean(acc[t]) if acc[t] else np.nan for t in task_list])

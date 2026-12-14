#!/usr/bin/env python3
"""Exp 53 Stage B analysis (frozen before any Stage B call). Per model (claude-opus-5-5, gpt-6-astra, gpt-6.1-sol):
code-body-blind M0s (new) vs M1 (Python + full Lean file; existing Amendment 02 scores, same items). Reports, in this
order: RPS (binary = Brier) and CE (clip [0.01, 0.99]) vs the leave-one-task-out constant, then matched-pair win rate
(task-weighted; W<->CW, O<->CO, D<->CD else C0 as in Amendment 02), catch rate (p>=0.5) per family, false-alarm rate on
controls, AUROC, tie rate; paired M1 - M0s differences with a task-cluster bootstrap (B = 10,000, seed 20261213, 95%).
Also the gold-free pattern parsers on the M0s strings. Descriptive only: no confirmatory claim (24 tasks)."""
import json, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stats53 import E, ROOT, auroc, matched_pairs, task_win, cluster_counts, boot_mean_tasks, boot_ratio  # noqa: E402
from patterns53 import FEATS  # noqa: E402
E50 = next((ROOT / 'experiments').glob('50_validate_frontier*'))
MODELS = ['claude-opus-5-5', 'gpt-6-astra', 'gpt-6.1-sol']


def load(path, mode):
    d = {}
    if Path(path).exists():
        for l in Path(path).read_text().splitlines():
            r = json.loads(l)
            if r.get('mode') == mode and r.get('status') == 'ok': d[r['id']] = r['p']
    return d


def main():
    bank = json.loads((E / 'results/stageB_m0s_bank.json').read_text())
    items = [dict(r, candidate_text=r['m0s_text']) for r in bank]
    ids = [r['id'] for r in items]; tasks = np.array([r['task'] for r in items]); y = np.array([r['label'] for r in items], float)
    tl = sorted(set(tasks)); T = len(tl); ti = np.array([tl.index(t) for t in tasks])
    C = cluster_counts(T)
    pairs = matched_pairs(items)
    const = np.array([y[tasks != t].mean() for t in tasks])
    out = dict(n_items=len(items), n_tasks=T, n_pairs={F: sum(p[0] == F for p in pairs) for F in 'WDO'}, B=int(C.shape[0]), models={}, parsers={})
    for fn, f in FEATS.items():
        sc = np.array([f(r['m0s_text']) for r in items])
        out['parsers'][fn] = {F: round(float(np.nanmean(task_win(pairs, sc, tl, [F]))), 3) for F in 'WDO' if any(p[0] == F for p in pairs)}

    def per_task(v):
        s = np.zeros(T); n = np.zeros(T); np.add.at(s, ti, v); np.add.at(n, ti, 1); return s, n

    def metrics(p):
        ok = ~np.isnan(p); pc = np.clip(p, 0.01, 0.99)
        rps = (p - y) ** 2; rc = (const - y) ** 2
        ce = -(y * np.log(pc) + (1 - y) * np.log(1 - pc)); cc = -(y * np.log(np.clip(const, .01, .99)) + (1 - y) * np.log(1 - np.clip(const, .01, .99)))
        res = dict(missing=int((~ok).sum()))
        s, n = per_task(np.where(ok, rps - rc, 0)); res['dRPS_vs_constant'] = boot_ratio(s, per_task(ok.astype(float))[0], C, .95)
        s, n = per_task(np.where(ok, ce - cc, 0)); res['dCE_vs_constant'] = boot_ratio(s, per_task(ok.astype(float))[0], C, .95)
        tw = task_win(pairs, p, tl, ['W', 'D', 'O']); res['win_all'] = boot_mean_tasks(tw, C, .95)
        for F in 'WDO': res[f'win_{F}'] = round(float(np.nanmean(task_win(pairs, p, tl, [F]))), 3)
        flag = (p >= 0.5).astype(float)
        for F in ['W', 'D', 'O']:
            m = np.array([r['family'] == F for r in items]) & ok; res[f'catch_{F}'] = f'{int(flag[m].sum())}/{int(m.sum())}'
        ctrl = (y == 0) & ok; s, _ = per_task(np.where(ctrl, flag, 0)); res['false_alarm'] = boot_ratio(s, per_task(ctrl.astype(float))[0], C, .95)
        res['auroc'] = round(float(auroc(p[ok], y[ok])), 3)
        res['tie_rate_pairs'] = round(float(np.mean([p[i] == p[j] for f, t, i, j in pairs if not (np.isnan(p[i]) or np.isnan(p[j]))])), 3)
        return res, tw, rps
    for m in MODELS:
        p1 = load(E50 / f'results/judge50/{m}.jsonl', 'M1'); p0 = load(E / f'results/stageB_judge/{m}.jsonl', 'M0s')
        if not p0: continue
        v1 = np.array([p1.get(i, np.nan) for i in ids]); v0 = np.array([p0.get(i, np.nan) for i in ids])
        r1, tw1, rps1 = metrics(v1); r0, tw0, rps0 = metrics(v0)
        both = ~np.isnan(tw1) & ~np.isnan(tw0)
        dwin = boot_mean_tasks(np.where(both, tw1 - tw0, np.nan), C, .95)
        okb = ~np.isnan(v1) & ~np.isnan(v0); s, _ = per_task(np.where(okb, rps1 - rps0, 0))
        drps = boot_ratio(s, per_task(okb.astype(float))[0], C, .95)
        out['models'][m] = dict(harness='Stanford AI API gateway', M1=r1, M0s=r0, M1_minus_M0s_win=dwin, M1_minus_M0s_RPS=drps,
                                spearman_M1_M0s=round(float(__import__('scipy.stats', fromlist=['spearmanr']).spearmanr(v1[okb], v0[okb])[0]), 3))
    (E / 'results/stageB_analysis.json').write_text(json.dumps(out, indent=1) + '\n')
    print(json.dumps(out, indent=1)[:6000])


if __name__ == '__main__':
    main()

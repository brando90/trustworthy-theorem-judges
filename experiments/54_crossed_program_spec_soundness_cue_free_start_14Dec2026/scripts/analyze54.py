#!/usr/bin/env python3
"""Exp 54 analysis, frozen before any judge call. 'gate': cue gate on the frozen primary set (no model).
'judges': proper scores first (dRPS, dCE vs constant 0.5 and vs the G3d aligner), then crossed win (4 within-task
edges, unweighted, ties 1/2), edge types, paired judge - best aligner, AUROC, Spearman/Pearson.
Bootstrap: task-cluster, B=10,000, seed 20261214, 95% percentile."""
from __future__ import annotations
import json, re, sys, zlib
from pathlib import Path
import numpy as np
E = Path(__file__).resolve().parents[1]
B, SEED = 10000, 20261214
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|[^\sA-Za-z_0-9]")
NUM = re.compile(r'(?<![\w.])\d+(?![\w.])')


def lits(s):
    return set(NUM.findall(s)) | set(re.findall(r"'.'", s)) | set(re.findall(r'"(?:\\.|[^"\\])*"', s))


def norm_lits(s):
    out = set()
    for x in lits(s):
        out.add(x)
        if x.isdigit(): out |= {str(int(x) + 1), str(max(0, int(x) - 1))}
    return out


def numval(v):
    try: return float(v.strip('()'))
    except ValueError: return float(len(v))


def disc_value(it):
    return re.findall(r'theorem obligation_\d+ : .+? = (.+?) := by sorry', it['spec_text'])[it['disc_obligation'] - 1]


def feats(it):
    P, S = it['program_text'], it['spec_text']
    disc = disc_value(it)
    pl = [int(x) for x in NUM.findall(P)] or [0]
    tp, ts = set(TOK.findall(P)), set(TOK.findall(S))
    m = it['mut_prog']; d = 1 if m['op'] in ('lit+1', 'char+1') else -1 if m['op'] == 'lit-1' else 0
    return dict(
        spec_len=len(S), spec_tok=len(TOK.findall(S)), val_mag=numval(disc), prog_len=len(P), prog_tok=len(TOK.findall(P)),
        prog_op=zlib.crc32(m['op'].encode()) % 97,
        g3a=len(lits(S) & norm_lits(P)) + (1 if (' < ' in P and ' ≤ ' in S) or (' ≤ ' in P and ' < ' in S) else 0),
        g3b=len(tp & ts) / max(1, len(tp | ts)),
        g3c=-min(abs(numval(disc) - k) for k in pl),
        g3e=d * numval(disc))


def tasks_of(items):
    T = sorted(set(i['task'] for i in items)); return T, {t: [i for i in items if i['task'] == t] for t in T}


def crossed(cells, s):
    """4 cells of one task; s: id -> score (higher = more defective). Returns (win over 4 edges, same-program, same-spec)."""
    c = {(i['program'], i['spec']): s.get(i['id'], np.nan) for i in cells}
    A, Bp = sorted(set(i['program'] for i in cells))
    SA, SB = 'S_' + A, 'S_' + Bp
    def w(d, ctl):
        x, y = c[d], c[ctl]
        if np.isnan(x) or np.isnan(y): return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    sp = [w((A, SB), (A, SA)), w((Bp, SA), (Bp, SB))]
    ss = [w((Bp, SA), (A, SA)), w((A, SB), (Bp, SB))]
    f = lambda v: np.nan if all(np.isnan(v)) else float(np.nanmean(v))
    return (float(np.mean(sp + ss)) if not any(np.isnan(sp + ss)) else np.nan, f(sp), f(ss))


def cmat(T):
    return np.random.default_rng(SEED).multinomial(T, [1 / T] * T, size=B).astype(float)


def boot_mean(v, C):
    v = np.asarray(v, float); has = ~np.isnan(v); vv = np.where(has, v, 0)
    pt = vv.sum() / has.sum()
    with np.errstate(all='ignore'): bs = (C @ vv) / (C @ has.astype(float))
    bs = bs[~np.isnan(bs)]
    return [round(float(pt), 4), round(float(np.quantile(bs, .025)), 4), round(float(np.quantile(bs, .975)), 4)]


def loto_logit(items, T):
    from sklearn.linear_model import LogisticRegression
    keys = ['g3a', 'g3b', 'g3c', 'g3e']; ctx = ['spec_len', 'val_mag', 'prog_len']
    rows = []
    for i in items:
        f = feats(i); rows.append([f[k] for k in keys + ctx] + [f[a] * f[b] for a in keys for b in ctx])
    X = np.array(rows, float); X = (X - X.mean(0)) / (X.std(0) + 1e-9)
    y = np.array([i['label'] for i in items]); tk = np.array([i['task'] for i in items]); p = np.zeros(len(items))
    for t in T:
        tr = tk != t
        p[~tr] = LogisticRegression(C=1.0, max_iter=5000).fit(X[tr], y[tr]).predict_proba(X[~tr])[:, 1]
    return {i['id']: float(p[k]) for k, i in enumerate(items)}


def gate(items):
    T, byt = tasks_of(items); C = cmat(len(T)); out = dict(n_tasks=len(T), n_items=len(items), rows={})
    F = {i['id']: feats(i) for i in items}
    for name in ['spec_len', 'spec_tok', 'val_mag', 'prog_len', 'prog_tok', 'prog_op', 'g3a', 'g3b', 'g3c', 'g3e']:
        for sign in (1, -1):
            s = {k: sign * v[name] for k, v in F.items()}
            out['rows'][f'{name}{"+" if sign > 0 else "-"}'] = boot_mean([crossed(byt[t], s)[0] for t in T], C)
    base = loto_logit(items, T)
    out['rows']['g3d_logit'] = boot_mean([crossed(byt[t], base)[0] for t in T], C)
    out['G1_pass'] = len(T) >= 30
    worst = max(max(v[0], 1 - v[0]) for v in out['rows'].values())
    out['worst_max_w_1mw'] = round(worst, 4)
    out['G2_G3_pass'] = worst <= 0.65
    out['gate_pass'] = bool(out['G1_pass'] and out['G2_G3_pass'])
    return out, base


def proper(p, y, q):
    pc, qc = np.clip(p, .01, .99), np.clip(q, .01, .99)
    rps = (p - y) ** 2 - (q - y) ** 2
    ce = -(y * np.log(pc) + (1 - y) * np.log(1 - pc)) + (y * np.log(qc) + (1 - y) * np.log(1 - qc))
    return rps, ce


def auroc(p, y):
    pos, neg = p[y == 1], p[y == 0]
    return float(np.mean([(a > b) + .5 * (a == b) for a in pos for b in neg]))


def judges(items, models):
    from scipy.stats import spearmanr, pearsonr
    T, byt = tasks_of(items); C = cmat(len(T)); ti = {t: k for k, t in enumerate(T)}
    _, base = gate(items)
    F = {i['id']: feats(i) for i in items}
    al = {n: {k: v[n] for k, v in F.items()} for n in ['g3a', 'g3b', 'g3c', 'g3e']}
    al.update({n + '_neg': {k: -v[n] for k, v in F.items()} for n in ['g3a', 'g3b', 'g3c', 'g3e']})
    al['g3d'] = base
    alw = {n: [crossed(byt[t], s)[0] for t in T] for n, s in al.items()}
    best = max(alw, key=lambda n: np.nanmean(alw[n]))
    out = dict(n_tasks=len(T), n_items=len(items), B=B, best_aligner=best, aligner_win={n: boot_mean(v, C) for n, v in alw.items()}, models={})
    y = np.array([i['label'] for i in items], float); tix = np.array([ti[i['task']] for i in items])
    def ratio(v, ok):
        s = np.zeros(len(T)); n = np.zeros(len(T)); np.add.at(s, tix, np.where(ok, v, 0)); np.add.at(n, tix, ok.astype(float))
        pt = s.sum() / n.sum()
        with np.errstate(all='ignore'): bs = (C @ s) / (C @ n)
        bs = bs[~np.isnan(bs)]; return [round(float(pt), 4), round(float(np.quantile(bs, .025)), 4), round(float(np.quantile(bs, .975)), 4)]
    for m in models:
        f = E / 'results/judge54' / f'{m}.jsonl'
        if not f.exists(): continue
        P = {}
        for l in f.read_text().splitlines():
            r = json.loads(l)
            if r.get('status') == 'ok': P[r['id']] = r['p']
        p = np.array([P.get(i['id'], np.nan) for i in items]); ok = ~np.isnan(p)
        if ok.sum() == 0: continue
        q0 = np.full(len(items), .5); qa = np.array([base[i['id']] for i in items])
        r0, c0 = proper(np.nan_to_num(p), y, q0); ra, ca = proper(np.nan_to_num(p), y, qa)
        cw = [crossed(byt[t], P) for t in T]; win = [c[0] for c in cw]
        edges_tied = []
        for t in T:
            vals = [P.get(i['id']) for i in byt[t]]
            if None not in vals: edges_tied.append(len(set(vals)) == 1)
        res = dict(harness='Stanford AI API gateway (stdlib streaming HTTP)', mode='M1L', n_ok=int(ok.sum()), missing=int((~ok).sum()),
                   dRPS_vs_constant=ratio(r0, ok), dCE_vs_constant=ratio(c0, ok), dRPS_vs_aligner=ratio(ra, ok), dCE_vs_aligner=ratio(ca, ok),
                   crossed_win=boot_mean(win, C), win_same_program=boot_mean([c[1] for c in cw], C), win_same_spec=boot_mean([c[2] for c in cw], C),
                   paired_win_minus_best_aligner=boot_mean([a - b for a, b in zip(win, alw[best])], C),
                   auroc=round(auroc(p[ok], y[ok]), 4), spearman=round(float(spearmanr(p[ok], y[ok])[0]), 4), pearson=round(float(pearsonr(p[ok], y[ok])[0]), 4),
                   catch=f'{int(((p >= .5) & (y == 1) & ok).sum())}/{int(((y == 1) & ok).sum())}',
                   false_alarm=ratio(((p >= .5) & (y == 0)).astype(float), ok & (y == 0)),
                   tasks_all4_tied=f'{sum(edges_tied)}/{len(edges_tied)}')
        lo_w, hi_w = res['crossed_win'][1], res['crossed_win'][2]
        if lo_w > .5 and res['paired_win_minus_best_aligner'][1] > 0 and res['dRPS_vs_constant'][2] < 0: lab = 'CONFIRMED'
        elif hi_w <= .60: lab = 'REFUTED'
        else: lab = 'INCONCLUSIVE'
        res['label'] = lab
        out['models'][m] = res
    return out


if __name__ == '__main__':
    bank = json.loads((E / 'results/bank54_frozen.json').read_text())
    which = sys.argv[2] if len(sys.argv) > 2 else 'primary'
    items = [i for i in bank if which == 'all' or i['set'] == which]
    if sys.argv[1] == 'gate':
        g, _ = gate(items); (E / f'results/gate54_{which}.json').write_text(json.dumps(g, indent=1) + '\n'); print(json.dumps(g, indent=1))
    else:
        o = judges(items, ['claude-opus-5-5', 'gpt-6-astra', 'gpt-6.1-sol'] + sys.argv[3:])
        (E / f'results/analysis54_{which}.json').write_text(json.dumps(o, indent=1) + '\n'); print(json.dumps(o, indent=1)[:8000])

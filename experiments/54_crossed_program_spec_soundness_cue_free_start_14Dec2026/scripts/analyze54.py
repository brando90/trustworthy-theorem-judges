#!/usr/bin/env python3
"""Exp 54 analysis (Amendment 01, plan-QA fixes; frozen before any judge call).
'gate': shortcut gate on the frozen primary set (no model). Every row is a judge-visible scorer; a row FAILS if its
  bootstrap 95% upper bound of crossed win exceeds 0.65 (both signs are tested, so lower bounds < 0.35 also fail).
'judges': proper scores first (dRPS, dCE vs constant 0.5 and vs the pre-specified G3d aligner), then crossed win (4
  within-task edges, unweighted, ties 1/2), edge types, paired judge - G3d and judge - G3h, AUROC, Spearman/Pearson.
Population: primary tasks whose 4 cells all have a parsed judge answer; missing reported; > 10% incomplete -> INCONCLUSIVE.
Bootstrap: task-cluster, B=10,000, seed 20261214, 95% percentile (aligner predictions held fixed: their fitting
uncertainty is not resampled). Decisions use unrounded values."""
from __future__ import annotations
import hashlib, json, re, sys
from pathlib import Path
import numpy as np
E = Path(__file__).resolve().parents[1]
B, SEED, CAP = 10000, 20261214, 0.65
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|[^\sA-Za-z_0-9]")
NUM = re.compile(r'(?<![\w.])\d+(?![\w.])')


def lits(s):
    return set(NUM.findall(s)) | set(re.findall(r"'.'", s)) | set(re.findall(r'"(?:\\.|[^"\\])*"', s))


def numval(v):
    try: return float(v.strip().strip('()'))
    except ValueError: return 0.0


def rhs_all(it):
    return re.findall(r'^theorem obligation_\d+ : .+ = (.+?) := by sorry$', it['spec_text'], re.M)


def feats(it):
    P, S, v = it['program_text'], it['spec_text'], it['disc_val_spec']
    pl = [int(x) for x in NUM.findall(P)]
    pln = set(pl) | {x + 1 for x in pl} | {max(0, x - 1) for x in pl}
    rl = lits(v); vn = numval(v)
    shared = [numval(x) for k, x in enumerate(rhs_all(it)) if k + 1 != it['disc_obligation']]
    tp, ts = set(TOK.findall(P)), set(TOK.findall(S))
    pc = set(re.findall(r"'(.)'", P)) | set(x[1:-1] for x in re.findall(r'"(?:\\.|[^"\\])*"', P) if len(x) > 2)
    pad = (pl + [0] * 6)[:6]
    f = dict(
        g3a=float(len({int(x) for x in NUM.findall(v)} & pln)),
        g3a_exact=float(len(set(TOK.findall(v)) & tp)),
        g3f=float(sum(1 for c in pc if c and c in v)),
        g3b=len(tp & ts) / max(1, len(tp | ts)),
        g3c=-min([abs(vn - k) for k in pl] or [0.0]),
        g3e=float(sum(pl)) * vn,
        val=vn, val_last=float(int(abs(vn)) % 10), val_par=float(int(abs(vn)) % 2), val_len=float(len(v)),
        resid=vn - (np.mean(shared) if shared else 0.0), spec_len=float(len(S)), prog_len=float(len(P)), lit_sum=float(sum(pl)))
    for k, x in enumerate(pad):
        f[f'pl{k}'] = float(x); f[f'pl{k}_x_val'] = float(x) * vn; f[f'pl{k}_x_last'] = float(x % 10) * f['val_last']
        f[f'pl{k}_eq_last'] = float(x % 10 == f['val_last'])
    return f


ALIGN = ['g3a', 'g3a_exact', 'g3f', 'g3b', 'g3c', 'g3e']
CTX = ['val', 'spec_len', 'prog_len', 'lit_sum']


def tasks_of(items):
    T = sorted(set(i['task'] for i in items)); return T, {t: [i for i in items if i['task'] == t] for t in T}


def crossed(cells, s):
    c = {(i['program'], i['spec']): s.get(i['id'], np.nan) for i in cells}
    A, Bp = sorted(set(i['program'] for i in cells)); SA, SB = 'S_' + A, 'S_' + Bp
    def w(d, ctl):
        x, y = c.get(d, np.nan), c.get(ctl, np.nan)
        if x is None or y is None or np.isnan(x) or np.isnan(y): return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    sp = [w((A, SB), (A, SA)), w((Bp, SA), (Bp, SB))]; ss = [w((Bp, SA), (A, SA)), w((A, SB), (Bp, SB))]
    if any(np.isnan(sp + ss)): return (np.nan, np.nan, np.nan)
    return (float(np.mean(sp + ss)), float(np.mean(sp)), float(np.mean(ss)))


def cmat(T):
    return np.random.default_rng(SEED).multinomial(T, [1 / T] * T, size=B).astype(float)


def boot_mean(v, C):
    v = np.asarray(v, float); has = ~np.isnan(v); vv = np.where(has, v, 0)
    pt = vv.sum() / has.sum()
    with np.errstate(all='ignore'): bs = (C @ vv) / (C @ has.astype(float))
    bs = bs[~np.isnan(bs)]
    return [float(pt), float(np.quantile(bs, .025)), float(np.quantile(bs, .975))]


def loto(items, T, kind):
    """leave-one-task-out learned aligner; standardisation fitted inside each training fold"""
    from sklearn.linear_model import LogisticRegression
    from sklearn.ensemble import RandomForestClassifier
    F = [feats(i) for i in items]
    if kind == 'g3d':
        X = np.array([[f[k] for k in ALIGN + CTX] + [f[a] * f[b] for a in ALIGN for b in CTX] for f in F], float)
    else:  # g3h: shallow nonlinear on position-sensitive literal x output-digit relations
        keys = sorted(k for k in F[0] if k.startswith('pl') or k in ('val', 'val_last', 'val_par', 'val_len', 'resid')) + ALIGN
        X = np.array([[f[k] for k in keys] for f in F], float)
    y = np.array([i['label'] for i in items]); tk = np.array([i['task'] for i in items]); p = np.zeros(len(items))
    for t in T:
        tr = tk != t
        if kind == 'g3d':
            mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-9
            m = LogisticRegression(C=1.0, max_iter=5000).fit((X[tr] - mu) / sd, y[tr]); p[~tr] = m.predict_proba((X[~tr] - mu) / sd)[:, 1]
        else:
            m = RandomForestClassifier(n_estimators=300, max_depth=3, random_state=SEED).fit(X[tr], y[tr]); p[~tr] = m.predict_proba(X[~tr])[:, 1]
    return {i['id']: float(p[k]) for k, i in enumerate(items)}


def gate(items):
    T, byt = tasks_of(items); C = cmat(len(T)); out = dict(n_tasks=len(T), n_items=len(items), cap=CAP, rows={}, by_operator={})
    F = {i['id']: feats(i) for i in items}
    names = ALIGN + ['val', 'val_last', 'val_par', 'val_len', 'resid', 'spec_len', 'prog_len', 'lit_sum']
    scorers = {}
    for n in names:
        for sign in (1, -1): scorers[f'{n}{"+" if sign > 0 else "-"}'] = {k: sign * v[n] for k, v in F.items()}
    learned = {'g3d_logit': loto(items, T, 'g3d'), 'g3h_forest': loto(items, T, 'g3h')}
    scorers.update(learned); scorers['g3d_logit_inv'] = {k: -v for k, v in learned['g3d_logit'].items()}
    scorers['g3h_forest_inv'] = {k: -v for k, v in learned['g3h_forest'].items()}
    for n, s in scorers.items():
        out['rows'][n] = boot_mean([crossed(byt[t], s)[0] for t in T], C)
    ops = {}
    for t in T: ops.setdefault(byt[t][0]['mut_prog']['op'], []).append(t)  # stratification only (hidden metadata, not a feature)
    for op, ts in ops.items():
        if len(ts) < 5: continue
        Co = cmat(len(ts))
        out['by_operator'][op] = dict(n_tasks=len(ts), worst={n: boot_mean([crossed(byt[t], s)[0] for t in ts], Co)[0] for n, s in scorers.items()})
        out['by_operator'][op]['max_w_1mw'] = max(max(w, 1 - w) for w in out['by_operator'][op]['worst'].values())
    out['failing_rows'] = sorted(n for n, v in out['rows'].items() if v[2] > CAP)
    out['G1_pass'] = len(T) >= 30
    out['G2_G3_pass'] = not out['failing_rows']
    out['gate_pass'] = bool(out['G1_pass'] and out['G2_G3_pass'])
    out['bank_sha256'] = hashlib.sha256((E / 'results/bank54_frozen.json').read_bytes()).hexdigest()
    return out, learned


def proper(p, y, q):
    pc, qc = np.clip(p, .01, .99), np.clip(q, .01, .99)
    rps = (p - y) ** 2 - (q - y) ** 2
    ce = -(y * np.log(pc) + (1 - y) * np.log(1 - pc)) + (y * np.log(qc) + (1 - y) * np.log(1 - qc))
    return rps, ce


def auroc(p, y):
    pos, neg = p[y == 1], p[y == 0]
    return float(np.mean([(a > b) + .5 * (a == b) for a in pos for b in neg]))


def judges(items_all, models):
    from scipy.stats import spearmanr, pearsonr
    Tall, _ = tasks_of(items_all)
    _, learned = gate(items_all)
    out = dict(n_tasks_primary=len(Tall), B=B, comparators=['constant 0.5', 'g3d_logit (pre-specified)', 'g3h_forest'], models={})
    for m in models:
        f = E / 'results/judge54' / f'{m}.jsonl'
        if not f.exists(): continue
        P = {}
        for l in f.read_text().splitlines():
            r = json.loads(l)
            if r.get('status') == 'ok': P[r['id']] = r['p']
        _, byt0 = tasks_of(items_all)
        comp = [t for t in Tall if all(i['id'] in P for i in byt0[t])]
        items = [i for i in items_all if i['task'] in comp]
        if not items: continue
        T, byt = tasks_of(items); C = cmat(len(T)); ti = {t: k for k, t in enumerate(T)}
        y = np.array([i['label'] for i in items], float); tix = np.array([ti[i['task']] for i in items])
        p = np.array([P[i['id']] for i in items])
        def ratio(v, mask=None):
            ok = np.ones(len(v), bool) if mask is None else mask
            s = np.zeros(len(T)); n = np.zeros(len(T)); np.add.at(s, tix, np.where(ok, v, 0)); np.add.at(n, tix, ok.astype(float))
            pt = s.sum() / n.sum()
            with np.errstate(all='ignore'): bs = (C @ s) / (C @ n)
            bs = bs[~np.isnan(bs)]; return [float(pt), float(np.quantile(bs, .025)), float(np.quantile(bs, .975))]
        qd = np.array([learned['g3d_logit'][i['id']] for i in items])
        r0, c0 = proper(p, y, np.full(len(items), .5)); rd, cd = proper(p, y, qd)
        cw = [crossed(byt[t], P) for t in T]; win = [c[0] for c in cw]
        aw = {n: [crossed(byt[t], s)[0] for t in T] for n, s in learned.items()}
        res = dict(harness='Stanford AI API gateway (stdlib streaming HTTP)', mode='M1L', tasks_complete=len(T), tasks_incomplete=len(Tall) - len(T),
                   dRPS_vs_constant=ratio(r0), dCE_vs_constant=ratio(c0), dRPS_vs_g3d=ratio(rd), dCE_vs_g3d=ratio(cd),
                   crossed_win=boot_mean(win, C), win_same_program=boot_mean([c[1] for c in cw], C), win_same_spec=boot_mean([c[2] for c in cw], C),
                   paired_win_minus_g3d=boot_mean([a - b for a, b in zip(win, aw['g3d_logit'])], C),
                   paired_win_minus_g3h=boot_mean([a - b for a, b in zip(win, aw['g3h_forest'])], C),
                   auroc=auroc(p, y), spearman=float(spearmanr(p, y)[0]), pearson=float(pearsonr(p, y)[0]),
                   catch=f'{int(((p >= .5) & (y == 1)).sum())}/{int((y == 1).sum())}', false_alarm=ratio(((p >= .5)).astype(float), y == 0),
                   tasks_all4_tied=int(sum(len(set(P[i['id']] for i in byt[t])) == 1 for t in T)))
        incomplete_frac = res['tasks_incomplete'] / max(1, len(Tall))
        if incomplete_frac > 0.10: lab = 'INCONCLUSIVE (incomplete responses)'
        elif (res['crossed_win'][1] > 0.60 and res['paired_win_minus_g3d'][1] > 0 and res['paired_win_minus_g3h'][1] > 0
              and res['dRPS_vs_constant'][2] < 0 and res['dRPS_vs_g3d'][2] < 0): lab = 'CONFIRMED'
        elif res['crossed_win'][2] <= 0.60: lab = 'REFUTED'
        else: lab = 'INCONCLUSIVE'
        res['label'] = lab; out['models'][m] = res
    return out


def r4(o):
    if isinstance(o, float): return round(o, 4)
    if isinstance(o, list): return [r4(x) for x in o]
    if isinstance(o, dict): return {k: r4(v) for k, v in o.items()}
    return o


if __name__ == '__main__':
    bank = json.loads((E / 'results/bank54_frozen.json').read_text())
    which = sys.argv[2] if len(sys.argv) > 2 else 'primary'
    items = [i for i in bank if which == 'all' or i['set'] == which]
    if sys.argv[1] == 'gate':
        g, _ = gate(items); (E / f'results/gate54_{which}.json').write_text(json.dumps(r4(g), indent=1) + '\n')
        print('gate_pass', g['gate_pass'], 'tasks', g['n_tasks'], 'failing', g['failing_rows'])
    else:
        o = judges(items, ['claude-opus-5-5', 'gpt-6-astra', 'gpt-6.1-sol'] + sys.argv[3:])
        (E / f'results/analysis54_{which}.json').write_text(json.dumps(r4(o), indent=1) + '\n')
        print(json.dumps({m: (v['label'], r4(v['crossed_win']), r4(v['dRPS_vs_constant'])) for m, v in o['models'].items()}))

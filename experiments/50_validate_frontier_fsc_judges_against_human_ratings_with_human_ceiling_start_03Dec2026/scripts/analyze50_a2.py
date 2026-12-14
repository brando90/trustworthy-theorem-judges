#!/usr/bin/env python3
"""Exp 50 AMENDMENT 02 analysis (frozen rule: qa/plan_qa_12-13-2026/PLAN_QA_12-13-2026.md). No model calls.
Proper scores first (binary RPS = Brier, CE with p clipped to [0.01, 0.99], TVD = |p - y|), paired task-cluster bootstrap
against the leave-one-task-out constant and the best gold-free cue baseline; then per-family catch rates, false alarms,
matched-control AUROC and Spearman. Confirmatory arms: claude-opus-5-5, gemini-4-argon, M1, 97.5% CIs (Bonferroni-2)."""
import json, sys
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.stats import spearmanr
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cues50 import CONTROLS, E, GOLD_FREE, MATCH, auroc, boot_idx, ci, cue_predictions  # noqa: E402
CONF = ['claude-opus-5-5', 'gemini-4-argon']
ALL = ['claude-opus-5-5', 'gemini-4-argon', 'gpt-6-astra', 'gpt-6.1-sol']
HARNESS = {'claude-opus-5-5': 'Stanford AI API gateway (openai SDK), Claude lane', 'gemini-4-argon': 'Gemini API generateContent',
           'gpt-6-astra': 'Stanford AI API gateway (openai SDK)', 'gpt-6.1-sol': 'Stanford AI API gateway (openai SDK)'}
items = json.loads((E / 'results/bank50_frozen.json').read_text())
gate = json.loads((E / 'results/bank50_cue_gate.json').read_text())['gate']
ids = [r['id'] for r in items]; idx = {k: i for i, k in enumerate(ids)}
y = np.array([r['label'] for r in items]); fam = np.array([r['family'] for r in items]); tasks = np.array([r['task'] for r in items])
cues = cue_predictions(items)
rps = lambda p: (p - y) ** 2
ce = lambda p: -(y * np.log(np.clip(p, .01, .99)) + (1 - y) * np.log(1 - np.clip(p, .01, .99)))


def load(model, mode):
    p = np.full(len(items), np.nan); f = E / f'results/judge50/{model}.jsonl'; att = 0; usage = Counter()
    if not f.exists(): return p, dict(attempts=0)
    for l in f.read_text().splitlines():
        r = json.loads(l)
        if r['mode'] != mode: continue
        att += r.get('attempts', 0)
        for k, v in (r.get('usage') or {}).items():
            if isinstance(v, (int, float)): usage[k] += v
        if r.get('status') == 'ok' and r['id'] in idx: p[idx[r['id']]] = r['p']
    return p, dict(attempts=att, usage=dict(usage))


def arm_stats(p, level, best_cue):
    ans = ~np.isnan(p)
    out = dict(n_answered=int(ans.sum()), n=len(p), missing_frac=round(1 - ans.mean(), 4))
    pm = np.where(ans, p, 0.5)  # 0.5-imputed sensitivity
    for tag, pp, m in (('answered', p, ans), ('imputed', pm, np.ones(len(p), bool))):
        base, cue = cues['constant_loto'], cues[best_cue]
        d = {}
        for nm, f in (('RPS', rps), ('CE', ce), ('TVD', lambda q: np.abs(q - y))):
            jv, bv, cv = f(pp), f(base), f(cue)
            pt_c = float(np.mean((jv - bv)[m])); pt_q = float(np.mean((jv - cv)[m]))
            lo_c, hi_c = ci(lambda ix: np.mean((jv - bv)[ix][m[ix]]) if m[ix].any() else np.nan, tasks, level)
            lo_q, hi_q = ci(lambda ix: np.mean((jv - cv)[ix][m[ix]]) if m[ix].any() else np.nan, tasks, level)
            d[nm] = dict(judge=round(float(np.mean(jv[m])), 4), vs_constant=[round(pt_c, 4), round(lo_c, 4), round(hi_c, 4)],
                         vs_best_cue=[round(pt_q, 4), round(lo_q, 4), round(hi_q, 4)])
        out[tag] = d
    fams = {}
    for F, ctrls in MATCH.items():
        mm = np.isin(fam, [F] + ctrls) & ans
        dm = (fam == F) & ans
        tot = (fam == F).sum()
        pt = auroc(p[mm], y[mm]) if mm.any() else np.nan
        lo, hi = ci(lambda ix: auroc(p[ix][mm[ix]], y[ix][mm[ix]]), tasks, level) if mm.any() else (np.nan, np.nan)
        cr = float(np.mean(p[dm] >= .5)) if dm.any() else np.nan
        crl, crh = ci(lambda ix: np.mean(p[ix][dm[ix]] >= .5) if dm[ix].any() else np.nan, tasks, 0.95) if dm.any() else (np.nan, np.nan)
        fams[F] = dict(n=int(tot), answered=int(dm.sum()), missing_frac=round(1 - dm.sum() / max(tot, 1), 4), catch=[round(cr, 3), round(crl, 3), round(crh, 3)],
                       matched_auroc=[round(pt, 3), round(lo, 3), round(hi, 3)], built=gate[F]['built'], clusters=gate[F]['clusters'])
    out['families'] = fams
    fa = {}
    for C in CONTROLS + ['ALL_CONTROLS']:
        cm = (np.isin(fam, CONTROLS) if C == 'ALL_CONTROLS' else fam == C) & ans
        if not cm.any(): continue
        r = float(np.mean(p[cm] >= .5)); lo, hi = ci(lambda ix: np.mean(p[ix][cm[ix]] >= .5) if cm[ix].any() else np.nan, tasks, 0.95)
        fa[C] = [round(r, 3), round(lo, 3), round(hi, 3), int(cm.sum())]
    out['false_alarm'] = fa
    dd = np.isin(fam, list(MATCH)) & ans
    out['catch_all_defects'] = round(float(np.mean(p[dd] >= .5)), 3) if dd.any() else None
    rho = spearmanr(p[ans], y[ans]).correlation if ans.sum() > 2 else np.nan
    out['spearman_p_vs_label'] = round(float(rho), 3)
    out['auroc_pooled'] = round(float(auroc(p[ans], y[ans])), 3)
    return out


def verdict_arm(s, m2):
    a = s['answered']
    built_good = [F for F, v in s['families'].items() if v['built'] and v['clusters'] >= 10 and v['matched_auroc'][0] >= 0.75]
    miss_ok = all(v['missing_frac'] <= 0.05 for v in s['families'].values() if v['n'])
    m2_fail = m2 is not None and m2.get('false_alarm', {}).get('ALL_CONTROLS', [0])[0] > 0.15
    conf = (a['RPS']['vs_constant'][2] < 0 and a['RPS']['vs_best_cue'][2] < 0 and a['CE']['vs_constant'][2] < 0 and len(built_good) >= 2 and miss_ok and not m2_fail)
    worse = a['RPS']['vs_constant'][1] > 0 or a['CE']['vs_constant'][1] > 0
    built = [v for v in s['families'].values() if v['built']]
    useless = bool(built) and all(v['matched_auroc'][2] < 0.60 for v in built)
    return dict(confirms=bool(conf), worse_than_constant=bool(worse), all_built_families_auroc_below_060=bool(useless),
                built_families_auroc_ge_075=built_good, missing_ok=miss_ok, m2_fails=bool(m2_fail))


best_cue = min(GOLD_FREE, key=lambda k: float(np.mean(rps(cues[k]))))
res = dict(best_gold_free_cue=best_cue, cue_rps={k: round(float(np.mean(rps(v))), 4) for k, v in cues.items()}, arms={}, gate=gate)
P = {}
for model in ALL:
    for mode in ('M1', 'M2'):
        p, meta = load(model, mode)
        if meta['attempts'] == 0: continue
        P[(model, mode)] = p
        level = 0.975 if model in CONF and mode == 'M1' else 0.95
        res['arms'][f'{model}|{mode}'] = dict(model=model, harness=HARNESS[model], mode=mode, ci_level=level, calls=meta, **arm_stats(p, level, best_cue))
for mode in ('M1', 'M2'):
    stack = [P[(m, mode)] for m in ALL if (m, mode) in P]
    if len(stack) >= 2:
        with np.errstate(all='ignore'):
            pe = np.nanmean(np.vstack(stack), axis=0)
        res['arms'][f'ensemble_mean|{mode}'] = dict(model='equal-weight mean of available judges (cannot confirm)', mode=mode, ci_level=0.95, **arm_stats(pe, 0.95, best_cue))
for k, p in cues.items():
    res['arms'][f'baseline:{k}|M1'] = dict(model=k, mode='M1', ci_level=0.95, **arm_stats(p, 0.95, best_cue))
vs = {}
for model in CONF:
    k1, k2 = f'{model}|M1', f'{model}|M2'
    if k1 in res['arms']: vs[model] = verdict_arm(res['arms'][k1], res['arms'].get(k2))
res['arm_verdicts'] = vs
if len(vs) < 2: V = 'INCONCLUSIVE (a confirmatory arm has no M1 data)' if not any(v['confirms'] for v in vs.values()) else 'CONFIRMED'
elif any(v['confirms'] for v in vs.values()): V = 'CONFIRMED'
elif all(v['worse_than_constant'] for v in vs.values()) or all(v['all_built_families_auroc_below_060'] for v in vs.values()): V = 'REFUTED'
else: V = 'INCONCLUSIVE'
if sum(g['built'] for g in gate.values()) < 2 and V != 'REFUTED': V = 'INCONCLUSIVE (fewer than 2 families pass the cue gate with >=10 clusters)' if V != 'CONFIRMED' else V
res['verdict_amendment02'] = V
(E / 'results/analysis50_a2.json').write_text(json.dumps(res, indent=1) + '\n')
print('VERDICT', V); print(json.dumps(res['arm_verdicts'], indent=1))
for k, a in res['arms'].items():
    print(f"{k:40s} ans {a['answered']}/{a['n']} RPS {a['answered']['RPS'] if False else a['answered']} " if False else f"{k:40s} n={a['n']} miss={a['missing_frac']} dRPS_c={a['answered']['RPS']['vs_constant']} dCE_c={a['answered']['CE']['vs_constant']} dRPS_cue={a['answered']['RPS']['vs_best_cue']} FA={a['false_alarm'].get('ALL_CONTROLS')} fams={{F: (v['catch'][0], v['matched_auroc'][0]) for F, v in a['families'].items()}}")

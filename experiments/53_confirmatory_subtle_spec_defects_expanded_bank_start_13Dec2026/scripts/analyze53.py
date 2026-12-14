#!/usr/bin/env python3
"""Exp 53 analysis (frozen rule: PREREG.md + qa/plan_qa_12-13-2026). No model calls.
Primary: M1, primary set, P1 matched-pair win rate (task-weighted, BUILT families) vs 0.5 and vs best gold-free cue; P2 dRPS vs
LOTO constant and vs best gold-free cue. Then CE (p clipped [0.01, 0.99], nats), TVD, catch, false alarms, matched AUROC,
Spearman/Pearson. Paired task-cluster bootstrap, B = BOOT_B (10,000), seed 20261213; 97.5% for confirmatory arms in M1."""
import json, os, sys
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.stats import spearmanr, pearsonr
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stats53 import B, CONTROLS, E, FAMS, GOLD_FREE, auroc, boot_mean_tasks, boot_ratio, cluster_counts, cue_predictions, matched_pairs, task_win  # noqa: E402
CONF = json.loads(os.environ.get('CONF_ARMS', '["claude-opus-5-5", "gemini-4-argon"]'))
ALL = json.loads(os.environ.get('ALL_ARMS', '["claude-opus-5-5", "gemini-4-argon", "gpt-6-astra", "gpt-6.1-sol"]'))
items_all = json.loads((E / 'results/bank53_frozen.json').read_text())
gate_all = json.loads((E / 'results/bank53_cue_gate.json').read_text())


def load(model, mode, ids):
    idx = {k: i for i, k in enumerate(ids)}; p = np.full(len(ids), np.nan); att = 0; usage = Counter(); harness = Counter()
    f = E / f'results/judge53/{model}.jsonl'
    if not f.exists(): return p, dict(attempts=0)
    for l in f.read_text().splitlines():
        r = json.loads(l)
        if r['mode'] != mode: continue
        att += r.get('attempts', 0); harness[r.get('harness', '?')] += 1
        for k, v in (r.get('usage') or {}).items():
            if isinstance(v, (int, float)): usage[k] += v
        if r.get('status') == 'ok' and r['id'] in idx: p[idx[r['id']]] = r['p']
    return p, dict(attempts=att, usage=dict(usage), harness=dict(harness))


def analyse(subset_name, keep):
    items = [it for it, k in zip(items_all, keep) if k]
    ids = [r['id'] for r in items]
    y = np.array([r['label'] for r in items]); fam = np.array([r['family'] for r in items]); tasks = np.array([r['task'] for r in items])
    tl = sorted(set(tasks)); ti = {t: k for k, t in enumerate(tl)}; tix = np.array([ti[t] for t in tasks])
    C = cluster_counts(len(tl))
    gate = gate_all['gate_primary' if subset_name == 'primary' else 'gate_all']
    built = [F for F in FAMS if gate[F]['built']]
    cues = cue_predictions(items)
    pairs = matched_pairs(items)
    per_task = lambda v, m: (np.bincount(tix, weights=np.where(m, v, 0), minlength=len(tl)), np.bincount(tix, weights=m.astype(float), minlength=len(tl)))
    rps = lambda p: (p - y) ** 2
    ce = lambda p: -(y * np.log(np.clip(p, .01, .99)) + (1 - y) * np.log(1 - np.clip(p, .01, .99)))
    tvd = lambda p: np.abs(p - y)
    best_rps = min(GOLD_FREE, key=lambda k: float(np.mean(rps(cues[k]))))
    pf_built = built if built else FAMS
    cue_w = {k: task_win(pairs, cues[k], tl, pf_built) for k in GOLD_FREE}
    best_win = max(GOLD_FREE, key=lambda k: float(np.nanmean(cue_w[k])) if np.any(~np.isnan(cue_w[k])) else -1)

    def arm(p, level):
        ans = ~np.isnan(p); out = dict(n=len(p), n_answered=int(ans.sum()))
        for tag, pp, m in (('answered', p, ans), ('imputed', np.where(ans, p, 0.5), np.ones(len(p), bool))):
            d = {}
            for nm, f in (('RPS', rps), ('CE', ce), ('TVD', tvd)):
                jv = f(pp); row = dict(judge=round(float(np.mean(jv[m])), 4))
                for bn, bp in (('vs_constant', cues['constant_loto']), ('vs_best_cue', cues[best_rps])):
                    n_, d_ = per_task(jv - f(bp), m); row[bn] = [round(x, 4) for x in boot_ratio(n_, d_, C, level)]
                d[nm] = row
            tw = task_win(pairs, pp, tl, pf_built); cw = cue_w[best_win]
            d['win_rate'] = [round(x, 4) for x in boot_mean_tasks(tw, C, level)]
            d['win_rate_minus_cue'] = [round(x, 4) for x in boot_mean_tasks(tw - cw, C, level)]
            d['win_rate_families'] = pf_built
            out[tag] = d
        fams = {}
        for F in FAMS:
            dm = (fam == F) & ans; tot = int((fam == F).sum())
            n_, d_ = per_task((p >= .5).astype(float), dm)
            twf = task_win(pairs, p, tl, [F])
            idx = sorted({i for pp_ in pairs if pp_[0] == F for i in pp_[2:]})
            fams[F] = dict(n=tot, answered=int(dm.sum()), missing_frac=round(1 - dm.sum() / max(tot, 1), 4),
                           catch=[round(x, 3) for x in boot_ratio(n_, d_, C, 0.95)], win_rate=[round(x, 3) for x in boot_mean_tasks(twf, C, 0.95)],
                           matched_auroc=round(float(auroc(p[idx], y[idx])), 3) if idx else None, clusters=gate[F]['clusters'], built=gate[F]['built'])
        out['families'] = fams
        fa = {}
        for Cn in CONTROLS + ['PRIMARY_CONTROLS']:
            cm = (np.isin(fam, CONTROLS) if Cn == 'PRIMARY_CONTROLS' else fam == Cn) & ans
            if not cm.any(): continue
            n_, d_ = per_task((p >= .5).astype(float), cm)
            fa[Cn] = [round(x, 3) for x in boot_ratio(n_, d_, C, level if Cn == 'PRIMARY_CONTROLS' else 0.95)] + [int(cm.sum())]
        out['false_alarm'] = fa
        out['auroc_pooled'] = round(float(auroc(p, y)), 3)
        out['spearman'] = round(float(spearmanr(p[ans], y[ans]).correlation), 3) if ans.sum() > 2 else None
        out['pearson'] = round(float(pearsonr(p[ans], y[ans])[0]), 3) if ans.sum() > 2 else None
        # FA by gold audit status (does the judge flag Lean-witnessed incomplete gold?)
        st = np.array([r['gold_audit_status'] for r in items])
        out['C0_flag_by_audit'] = {s: [int(((p >= .5) & (fam == 'C0') & (st == s) & ans).sum()), int(((fam == 'C0') & (st == s) & ans).sum())] for s in sorted(set(st))}
        return out

    def verdict(s):
        a = s['answered']; fa = s['false_alarm'].get('PRIMARY_CONTROLS', [np.nan] * 3)
        fam_ok = [F for F in built if s['families'][F]['win_rate'][0] >= 0.75]
        miss_ok = all(v['missing_frac'] <= 0.05 for v in s['families'].values() if v['n'])
        detect = (a['win_rate'][1] > 0.5 and a['win_rate_minus_cue'][1] > 0 and a['RPS']['vs_constant'][2] < 0 and a['RPS']['vs_best_cue'][2] < 0
                  and a['CE']['vs_constant'][2] < 0 and len(fam_ok) >= 2 and miss_ok)
        few_fa = fa[0] <= 0.15 and fa[2] <= 0.25
        refute = a['win_rate'][2] < 0.6 or a['RPS']['vs_constant'][1] > 0 or fa[1] > 0.25
        return dict(DETECT=bool(detect), FEW_FALSE_ALARMS=bool(few_fa), refute_component=bool(refute), families_win_ge_075=fam_ok, missing_ok=miss_ok,
                    refute_reasons=[n for n, c in (('win_upper<0.6', a['win_rate'][2] < 0.6), ('dRPS_lower>0', a['RPS']['vs_constant'][1] > 0), ('FA_lower>0.25', fa[1] > 0.25)) if c])

    res = dict(subset=subset_name, n_items=len(items), n_tasks=len(tl), built=built, best_rps_cue=best_rps, best_win_cue=best_win, B=B,
               cue_rps={k: round(float(np.mean(rps(v))), 4) for k, v in cues.items()},
               cue_win={k: round(float(np.nanmean(v)), 4) for k, v in cue_w.items()}, arms={})
    P = {}
    for model in ALL:
        for mode in ('M1', 'M2'):
            p, meta = load(model, mode, ids)
            if meta['attempts'] == 0: continue
            P[(model, mode)] = p
            level = 0.975 if (model in CONF and mode == 'M1') else 0.95
            res['arms'][f'{model}|{mode}'] = dict(model=model, mode=mode, ci_level=level, calls=meta, **arm(p, level))
    for mode in ('M1', 'M2'):
        st = [P[(m, mode)] for m in ALL if (m, mode) in P]
        if len(st) >= 2:
            with np.errstate(all='ignore'): pe = np.nanmean(np.vstack(st), axis=0)
            res['arms'][f'ensemble_mean|{mode}'] = dict(model='equal-weight mean (cannot confirm)', mode=mode, ci_level=0.95, **arm(pe, 0.95))
    for k in GOLD_FREE + ['constant_loto']:
        res['arms'][f'baseline:{k}|M1'] = dict(model=k, mode='M1', ci_level=0.95, **arm(cues[k], 0.95))
    vs = {m: verdict(res['arms'][f'{m}|M1']) for m in CONF if f'{m}|M1' in res['arms']}
    res['arm_verdicts'] = vs
    if any(v['DETECT'] and v['FEW_FALSE_ALARMS'] for v in vs.values()) and len(built) >= 2: V = 'CONFIRMED'
    elif len(vs) == len(CONF) and all(v['refute_component'] for v in vs.values()): V = 'REFUTED'
    else: V = 'INCONCLUSIVE' + (' (fewer than 2 BUILT families)' if len(built) < 2 else '')
    res['verdict'] = V
    return res


prim = np.array([it['primary'] for it in items_all])
out = dict(primary=analyse('primary', prim), sensitivity_all=analyse('all', np.ones(len(items_all), bool)))
(E / 'results/analysis53.json').write_text(json.dumps(out, indent=1) + '\n')
for nm, r in out.items():
    print('==', nm, 'VERDICT', r['verdict'], 'built', r['built'], 'items', r['n_items'], 'tasks', r['n_tasks'], 'best cues', r['best_rps_cue'], r['best_win_cue'])
    print(json.dumps(r['arm_verdicts']))
    for k, a in r['arms'].items():
        an = a['answered']
        print(f"{k:34s} n={a['n_answered']}/{a['n']} win={an['win_rate']} win-cue={an['win_rate_minus_cue']} dRPS_c={an['RPS']['vs_constant']} dRPS_cue={an['RPS']['vs_best_cue']} "
              f"dCE_c={an['CE']['vs_constant']} FA={a['false_alarm'].get('PRIMARY_CONTROLS')} catch={ {F: v['catch'][0] for F, v in a['families'].items()} }")

#!/usr/bin/env python3
"""Exp 50 AMENDMENT 02, descriptive add-on: within-task matched pairs. A defect is compared only with its own edit-matched
control (W_k vs CW_k, O pair j vs CO pair j; D vs every CD in the same task), so a task-level judgement about the gold spec
cancels. Reports win rate P(p_defect > p_control) (ties count 1/2). Also reports C0 flag agreement across judges, which shows
whether 'false alarms' on the unmodified Exp 51 gold specs concentrate on the same tasks. No model calls."""
import json, glob
from collections import defaultdict
from pathlib import Path
E = Path(__file__).resolve().parents[1]
fr = {r['id']: r for r in json.loads((E / 'results/bank50_frozen.json').read_text())}
P = defaultdict(dict)
for f in sorted(glob.glob(str(E / 'results/judge50/*.jsonl'))):
    m = Path(f).stem
    for l in open(f):
        r = json.loads(l)
        if r.get('status') == 'ok': P[(m, r['mode'])][r['id']] = r['p']
pairs = {'W': [], 'O': [], 'D': []}
for i, r in fr.items():
    ev, t = r['evidence'], r['task']
    if r['family'] == 'W': pairs['W'].append((i, i.replace('__weak_', '__ctrlweak_')))
    if r['family'] == 'O':
        c = [k for k, x in fr.items() if x['family'] == 'CO' and x['task'] == t and x['evidence'].get('pair') == ev.get('pair')]
        pairs['O'] += [(i, c[0])] if c else []
    if r['family'] == 'D':
        pairs['D'] += [(i, k) for k, x in fr.items() if x['family'] == 'CD' and x['task'] == t]
out = {}
for (m, mode), p in sorted(P.items()):
    row = {}
    for F, pr in pairs.items():
        pr = [(a, b) for a, b in pr if a in p and b in p]
        w = sum(1.0 if p[a] > p[b] else 0.5 if p[a] == p[b] else 0.0 for a, b in pr)
        row[F] = dict(pairs=len(pr), tasks=len({fr[a]['task'] for a, _ in pr}), win_rate=round(w / len(pr), 3) if pr else None)
    out[f'{m}|{mode}'] = row
c0 = defaultdict(dict)
for (m, mode), p in P.items():
    if mode != 'M1': continue
    for i, v in p.items():
        if fr[i]['family'] == 'C0': c0[fr[i]['task']][m] = v
agree = {t: sum(v >= .5 for v in d.values()) for t, d in sorted(c0.items())}
out['C0_M1_flags_per_task_(judges_of_4_flagging)'] = agree
out['C0_M1_tasks_flagged_by_all_4'] = sorted(t for t, n in agree.items() if n == 4)
(E / 'results/paired50_a2.json').write_text(json.dumps(out, indent=1) + '\n')
for k, v in out.items(): print(k, v)

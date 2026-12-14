#!/usr/bin/env python3
"""Exp 53 Stage B POST-HOC add-on (requested by results QA 12-14-2026, both reviewers): paired M1 - M0s false-alarm
rate on the 53 controls (p>=0.5), task-cluster bootstrap B=10,000, seed 20261213 (same C as stageB_analyze53.py).
Descriptive only; not pre-registered."""
import json, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stats53 import E, cluster_counts, boot_ratio  # noqa: E402
from stageB_analyze53 import load, E50, MODELS  # noqa: E402
bank = json.loads((E / 'results/stageB_m0s_bank.json').read_text())
ids = [r['id'] for r in bank]; tasks = np.array([r['task'] for r in bank]); y = np.array([r['label'] for r in bank], float)
tl = sorted(set(tasks)); T = len(tl); ti = np.array([tl.index(t) for t in tasks]); C = cluster_counts(T)
def per_task(v):
    s = np.zeros(T); np.add.at(s, ti, v); return s
out = dict(note='post-hoc, requested by results QA; descriptive', n_controls=int((y == 0).sum()), B=int(C.shape[0]), models={})
for m in MODELS:
    p1 = load(E50 / f'results/judge50/{m}.jsonl', 'M1'); p0 = load(E / f'results/stageB_judge/{m}.jsonl', 'M0s')
    v1 = np.array([p1.get(i, np.nan) for i in ids]); v0 = np.array([p0.get(i, np.nan) for i in ids])
    ok = (y == 0) & ~np.isnan(v1) & ~np.isnan(v0)
    d = np.where(ok, (v1 >= .5).astype(float) - (v0 >= .5).astype(float), 0)
    out['models'][m] = dict(harness='Stanford AI API gateway', n=int(ok.sum()), M1_minus_M0s_false_alarm=boot_ratio(per_task(d), per_task(ok.astype(float)), C, .95))
(E / 'results/stageB_fa_paired.json').write_text(json.dumps(out, indent=1) + '\n'); print(json.dumps(out))

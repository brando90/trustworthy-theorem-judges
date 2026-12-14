#!/usr/bin/env python3
"""Exp 50 AMENDMENT 02: merge Lean-validated parts -> results/bank50_frozen.json (+ sha256 of every candidate) and run the
pre-registered cue kill gate BEFORE any judge call: per family vs matched controls, every cue baseline must have a
task-cluster 95% AUROC upper bound <= 0.65, and the family needs >= 10 task clusters, else NOT_BUILT (descriptive only)."""
import hashlib, json, sys
from collections import Counter
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cues50 import E, GOLD_FREE, MATCH, auroc, ci, cue_predictions  # noqa: E402
parts = sorted((E / 'results/validated_parts').glob('*.json'))
items = [r for p in parts for r in json.loads(p.read_text())]
items.sort(key=lambda r: r['id'])
for r in items: r['sha256'] = hashlib.sha256((E / r['candidate']).read_bytes()).hexdigest()
cues = cue_predictions(items)
fam = np.array([r['family'] for r in items]); tasks = np.array([r['task'] for r in items]); y = np.array([r['label'] for r in items])
gate = {}
for F, ctrls in MATCH.items():
    m = np.isin(fam, [F] + ctrls)
    nclu = len(set(tasks[fam == F]))
    row = dict(n_defect=int((fam == F).sum()), n_control=int(np.isin(fam, ctrls).sum()), clusters=nclu, cues={})
    for name, p in cues.items():
        pm, ym, tm = p[m], y[m], tasks[m]
        pt = auroc(pm, ym)
        lo, hi = ci(lambda ix: auroc(pm[ix], ym[ix]), tm, b=2000) if nclu >= 2 else (np.nan, np.nan)
        row['cues'][name] = dict(auroc=None if np.isnan(pt) else round(float(pt), 3), ci95=[round(lo, 3), round(hi, 3)])
    passes = lambda names: all(row['cues'][k]['auroc'] is not None and row['cues'][k]['ci95'][1] <= 0.65 for k in names)
    row['built'] = bool(passes(GOLD_FREE) and nclu >= 10)  # M1 (confirmatory) gate: gold-free cues
    row['built_M2_gate'] = bool(passes(GOLD_FREE + ['gold_edit_size_loto']) and nclu >= 10)
    row['status'] = 'BUILT' if row['built'] else ('NOT_BUILT: fewer than 10 clusters' if nclu < 10 else 'NOT_BUILT: gold-free cue AUROC upper bound > 0.65')
    gate[F] = row
summary = dict(n_items=len(items), families=Counter(fam.tolist()), tasks=len(set(tasks)), gate=gate,
               confirmatory_analysis_allowed=sum(g['built'] for g in gate.values()) >= 2)
(E / 'results/bank50_frozen.json').write_text(json.dumps(items, indent=1, ensure_ascii=False) + '\n')
(E / 'results/bank50_cue_gate.json').write_text(json.dumps(summary, indent=1) + '\n')
print(json.dumps(summary, indent=1))

#!/usr/bin/env python3
"""Exp 53: merge Lean-validated parts -> results/bank53_frozen.json (candidate text + sha256), gold-completeness audit
(results/gold_audit53.json + GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md) and the pre-registered gold-free cue gate, all BEFORE any
judge call. Primary set = tasks whose gold is not INCOMPLETE_WITNESS. BUILT = >=10 primary clusters and every gold-free cue
has matched AUROC <= 0.65 and matched-pair win rate <= 0.65 (point estimates)."""
import hashlib, json, sys
from collections import Counter
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stats53 import E, FAMS, GOLD_FREE, auroc, cue_predictions, matched_pairs, task_win  # noqa: E402
summ = {p.name[:-13]: json.loads(p.read_text()) for p in (E / 'results/lean_receipts53').glob('*.summary.json')}
audit = {t: s['audit'] for t, s in summ.items()}
items = []
O2 = (E / 'results/validated_parts_o2').is_dir()  # O2 = template-matched O/CO rebuild (pre-judge cue fix, see PREREG addendum)
for p in sorted((E / 'results/validated_parts').glob('*.json')):
    if p.stem.startswith('a2audit__'): continue
    items += [r for r in json.loads(p.read_text()) if not (O2 and r['family'] in ('O', 'CO'))]
if O2:
    for p in sorted((E / 'results/validated_parts_o2').glob('*.json')):
        items += [dict(r, construction='O2') for r in json.loads(p.read_text()) if r['family'] in ('O', 'CO')]
items.sort(key=lambda r: r['id'])
for r in items:
    txt = (E / r['candidate']).read_text()
    r['candidate_text'] = txt; r['sha256'] = hashlib.sha256(txt.encode()).hexdigest()
    r['gold_audit_status'] = audit.get(r['task'], {}).get('status', 'UNDETERMINED')
    r['primary'] = r['gold_audit_status'] != 'INCOMPLETE_WITNESS'
    r.pop('gold_audit', None)
# keep only tasks contributing >= 1 verified defect (C0-only tasks add no pair)
dtasks = {r['task'] for r in items if r['family'] in FAMS}
items = [r for r in items if r['task'] in dtasks]
cues = cue_predictions(items)
fam = np.array([r['family'] for r in items]); tasks = np.array([r['task'] for r in items]); y = np.array([r['label'] for r in items])
prim = np.array([r['primary'] for r in items])
pairs = matched_pairs(items)


def gate(mask_items):
    out = {}
    tl = sorted(set(tasks[mask_items]))
    for F in FAMS:
        pf = [pp for pp in pairs if pp[0] == F and mask_items[pp[2]] and mask_items[pp[3]]]
        idx = sorted({i for pp in pf for i in pp[2:]})
        ncl = len({pp[1] for pp in pf})
        row = dict(n_defect=int(sum(1 for i in idx if fam[i] == F)), n_control=int(sum(1 for i in idx if fam[i] != F)), n_pairs=len(pf), clusters=ncl, cues={})
        for name, p in cues.items():
            a = auroc(p[idx], y[idx]) if idx else np.nan
            tw = task_win(pf, p, tl, [F]); w = float(np.nanmean(tw)) if np.any(~np.isnan(tw)) else np.nan
            row['cues'][name] = dict(matched_auroc=None if np.isnan(a) else round(float(a), 3), matched_win=None if np.isnan(w) else round(w, 3))
        ok = all(row['cues'][k]['matched_auroc'] is not None and row['cues'][k]['matched_auroc'] <= 0.65 and row['cues'][k]['matched_win'] <= 0.65 for k in GOLD_FREE)
        row['cue_ok'] = bool(ok); row['built'] = bool(ok and ncl >= 10)
        row['status'] = 'BUILT' if row['built'] else ('NOT_BUILT: fewer than 10 clusters' if ncl < 10 else 'NOT_BUILT: a gold-free cue exceeds 0.65')
        out[F] = row
    return out


g_prim, g_all = gate(prim), gate(np.ones(len(items), bool))
summary = dict(n_items=len(items), families=Counter(fam.tolist()), tasks=len(set(tasks)), primary_items=int(prim.sum()), primary_tasks=len(set(tasks[prim])),
               gate_primary=g_prim, gate_all=g_all, confirmatory_analysis_allowed=sum(g['built'] for g in g_prim.values()) >= 2)
(E / 'results/bank53_frozen.json').write_text(json.dumps(items, indent=1, ensure_ascii=False) + '\n')
(E / 'results/bank53_cue_gate.json').write_text(json.dumps(summary, indent=1) + '\n')
# gold audit report (new tasks + A2 tasks)
A2FLAG = {'task_04', 'task_08', 'task_12', 'task_13', 'task_14', 'task_23', 'task_24'}
rows = []
for t, a in sorted(audit.items()):
    a2 = t.startswith('a2audit__'); base = t.split('__', 1)[1] if a2 else t
    rows.append(dict(task=base, source='Exp 50 A2 (cs_set)' if a2 else 'Exp 53 new', a2_judge_flagged=a2 and base[:7] in A2FLAG, **a))
(E / 'results/gold_audit53.json').write_text(json.dumps(rows, indent=1) + '\n')
md = ['# Gold-spec completeness audit for human confirmation (Exp 53, generated before any judge call)', '',
      'Lean point-mutant evidence only (see PREREG). **No human audit has happened.** A human should confirm each line:',
      'for INCOMPLETE_WITNESS, that the listed mutant behavior is really wrong for the task (so the gold misses a requirement);',
      'for the A2 judge-flagged tasks, whether the judges\' incompleteness reasons are right.', '',
      '| task | source | A2 judges flagged | Lean audit status | differing mutants rejected / tried | example witness namespace |', '|---|---|---|---|---|---|']
for r in rows:
    if r['status'] == 'INCOMPLETE_WITNESS' or r['a2_judge_flagged']:
        md.append(f"| {r['task']} | {r['source']} | {'yes' if r['a2_judge_flagged'] else ''} | {r['status']} | {r.get('rejected', '')}/{r.get('differing_mutants', '')} | {(r.get('witnesses') or [''])[0]} |")
md += ['', 'Counts: ' + json.dumps(Counter((r['source'], r['status']) for r in rows).most_common())]
(E / 'GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md').write_text('\n'.join(md) + '\n')
print(json.dumps({k: v for k, v in summary.items() if not k.startswith('gate')}, indent=1))
for nm, g in (('primary', g_prim), ('all', g_all)):
    for F, r in g.items(): print(nm, F, r['status'], 'clusters', r['clusters'], 'pairs', r['n_pairs'], {k: (v['matched_auroc'], v['matched_win']) for k, v in r['cues'].items()})
print('audit', Counter((r['source'], r['status']) for r in rows))

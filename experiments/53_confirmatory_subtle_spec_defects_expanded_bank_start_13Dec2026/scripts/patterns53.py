#!/usr/bin/env python3
"""Exp 53 pre-judge pattern baselines (no model calls; plan-QA consensus 12-13-2026 must-fix): single-item, gold-free,
Python-free parsers that read only the candidate Lean file. A family whose pattern baseline has matched win >= 0.90 is
'locally checkable' (the defect is visible from the edit's shape alone) and cannot count as a subtle family.
  guard_gap  : for ((x <= a) -> P) and ((x >= b) -> P) slices, the number of uncovered integers b - a - 1 (W punctures one point)
  strength   : sum over all comparisons `X [+ i] REL Y [+ j]` of the implied offset (i - j + [strict]) oriented lo->hi
               (an over-strong edit of the same statement adds +1 at one comparison; an equivalent rewrite adds 0)
  decl_count : -(number of theorem + def declarations) (a drop deletes declarations; its control may not)
Applied to: the Exp 50 Amendment 02 frozen bank, the Exp 53 v1 proposals (first proposal per family per task), and the
Exp 53 O2 (template-matched) proposals. Matched pairs as in stats53.matched_pairs. Writes results/pattern_baselines53.json."""
import json, re, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stats53 import E, ROOT, auroc, matched_pairs, task_win, cluster_counts, boot_mean_tasks  # noqa: E402
FAM = {'identity': ('C0', 0), 'weak': ('W', 1), 'ctrlweak': ('CW', 0), 'drop': ('D', 1), 'ctrldrop': ('CD', 0), 'overcand': ('O', 1), 'ctrlovercand': ('CO', 0)}
NUM = r'(?:\d+)'


def guard_gap(t):
    L = r'\(?(-?\d+)\)?'
    gaps = [int(b) - int(a) - 1 for v, a, b in re.findall(rf'\(\(([^\s()]+) ≤ {L}\) → .*?\) ∧ \(\(\1 ≥ {L}\) →', t, re.S)]
    return float(max(gaps)) if gaps else 0.0


def strength(t):
    s = 0
    for m in re.finditer(rf'(\+ ({NUM}))?\)? (≤|<|≥|>) ([^\n]*?)(?=\s*(?:→|∧|∨|↔|:=|\)\s*$|$))', t, re.M):
        i = int(m.group(2) or 0); rel = m.group(3); rhs = m.group(4)
        mj = re.search(rf'\+ ({NUM})\)?\s*$', rhs); j = int(mj.group(1)) if mj else 0
        strict = rel in ('<', '>')
        s += (i - j + strict) if rel in ('≤', '<') else (j - i + strict)
    return float(s)


def decl_count(t):
    return -float(len(re.findall(r'^(?:theorem|def) ', t, re.M)))


FEATS = {'guard_gap': guard_gap, 'strength': strength, 'decl_count': decl_count}


def load_proposals(path, first_only=True):
    rows = json.loads(Path(path).read_text()); out = []
    seen = set()
    for r in rows:
        base = re.sub(r'_\d+$', '', r['condition']); f, y = FAM[base]
        if first_only and (r['task'], f) in seen: continue
        seen.add((r['task'], f))
        out.append(dict(r, family=f, label=y, candidate_text=(E / r['candidate']).read_text() if 'candidate_text' not in r else r['candidate_text']))
    return out


def evaluate(items, name, C_B=2000):
    pairs = matched_pairs(items); tl = sorted({r['task'] for r in items})
    C = cluster_counts(len(tl), b=C_B)
    y = np.array([r['label'] for r in items]); fam = np.array([r['family'] for r in items])
    res = dict(bank=name, n_items=len(items), n_tasks=len(tl), families={})
    for F in ('W', 'D', 'O'):
        pf = [p for p in pairs if p[0] == F]
        if not pf: continue
        idx = sorted({i for p in pf for i in p[2:]}); row = dict(pairs=len(pf), clusters=len({p[1] for p in pf}), feats={})
        for fn, f in FEATS.items():
            sc = np.array([f(r['candidate_text']) for r in items])
            tw = task_win(pf, sc, tl, [F]); w = boot_mean_tasks(tw, C, 0.95)
            row['feats'][fn] = dict(matched_auroc=round(float(auroc(sc[idx], y[idx])), 3), matched_win=[round(x, 3) for x in w])
        row['best_pattern_win'] = max(v['matched_win'][0] for v in row['feats'].values())
        row['locally_checkable'] = row['best_pattern_win'] >= 0.90
        res['families'][F] = row
    return res


if __name__ == '__main__':
    out = []
    a2 = json.loads(next((ROOT / 'experiments').glob('50_validate_frontier*')).joinpath('results/bank50_frozen.json').read_text())
    out.append(evaluate(a2, 'Exp 50 Amendment 02 frozen bank (judged)'))
    for nm, p in (('Exp 53 v1 proposals (first per family per task)', 'results/bank53_proposals_v1.json'), ('Exp 53 O2 proposals (first per family per task)', 'results/bank53_o2_proposals.json')):
        if (E / p).exists(): out.append(evaluate(load_proposals(E / p), nm))
    fz = E / 'results/bank53_frozen.json'
    if fz.exists(): out.append(evaluate(json.loads(fz.read_text()), 'Exp 53 Lean-validated bank (frozen)'))
    (E / 'results/pattern_baselines53.json').write_text(json.dumps(out, indent=1) + '\n')
    for r in out:
        print('##', r['bank'], 'items', r['n_items'], 'tasks', r['n_tasks'])
        for F, row in r['families'].items():
            print(' ', F, 'clusters', row['clusters'], 'locally_checkable', row['locally_checkable'], {k: (v['matched_auroc'], v['matched_win']) for k, v in row['feats'].items()})

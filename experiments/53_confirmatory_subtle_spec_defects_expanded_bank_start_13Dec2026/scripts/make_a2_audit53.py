#!/usr/bin/env python3
"""Exp 53: identity-only proposal rows for the 25 Exp 50/51 gold specs (Exp 50 A2 C0 files), so validate_bank53.py runs the
same Lean point-mutant gold-completeness audit on them (PROPS=results/a2_audit_proposals.json). No model call."""
import json
from pathlib import Path
E = Path(__file__).resolve().parents[1]; ROOT = E.parents[1]
E50 = next((ROOT / 'experiments').glob('50_validate_frontier_fsc*'))
frozen = json.loads((E50 / 'results/bank50_frozen.json').read_text())
rows = []
for r in frozen:
    if r['family'] != 'C0': continue
    code = r.get('candidate_text') or (E50 / r['candidate']).read_text()
    p = E / 'a2_audit' / r['task'] / 'identity.lean'; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(code)
    rows.append(dict(id=f"a2audit__{r['task']}__identity", task=f"a2audit__{r['task']}", condition='identity', candidate=str(p.relative_to(E)),
                     gold=str(p.relative_to(ROOT)), evidence=dict(kind='identity', label=0)))
(E / 'results/a2_audit_proposals.json').write_text(json.dumps(rows, indent=1) + '\n')
print(len(rows))

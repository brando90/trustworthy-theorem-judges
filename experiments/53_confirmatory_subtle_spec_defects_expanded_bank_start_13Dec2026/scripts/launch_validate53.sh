#!/bin/bash
# Exp 53: resumable parallel Lean validation on skampere1 (CPU). Skips tasks whose summary already exists.
cd "$(dirname "$0")/.." || exit 1
mkdir -p logs/validate
export PYTHONNOUSERSITE=1
P=${P:-12}
todo=$(for t in $(cat tasks.txt); do [ -s results/lean_receipts53/$t.summary.json ] || echo $t; done)
echo "$(date) todo $(echo $todo | wc -w)" >> logs/validate/launcher.log
echo $todo | tr ' ' '\n' | xargs -P $P -I{} sh -c 'python3 scripts/validate_bank53.py {} > logs/validate/{}.log 2>&1'
# gold audit of the 24 A2 tasks (identity only)
a2todo=$(python3 -c "import json;print(' '.join(r['task'] for r in json.load(open('results/a2_audit_proposals.json'))))")
a2left=$(for t in $a2todo; do [ -s results/lean_receipts53/$t.summary.json ] || echo $t; done)
echo $a2left | tr ' ' '\n' | PROPS=results/a2_audit_proposals.json xargs -P $P -I{} sh -c 'python3 scripts/validate_bank53.py {} > logs/validate/{}.log 2>&1'
echo "$(date) DONE" >> logs/validate/launcher.log

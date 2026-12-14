#!/bin/bash
# Exp 53 O2 (template-matched O/CO, pre-judge cue fix): validate only identity + O/CO candidates of tasks that have any.
cd "$(dirname "$0")/.." || exit 1
mkdir -p logs/validate_o2
export PYTHONNOUSERSITE=1 PROPS=results/bank53_o2_proposals.json RECEIPTS=results/lean_receipts53_o2 PARTS=results/validated_parts_o2
P=${P:-8}
todo=$(python3 -c "import json;print(' '.join(sorted({r['task'] for r in json.load(open('results/bank53_o2_proposals.json')) if r['condition']!='identity'})))")
left=$(for t in $todo; do [ -s results/lean_receipts53_o2/$t.summary.json ] || echo $t; done)
echo "$(date) todo $(echo $left | wc -w)" >> logs/validate_o2/launcher.log
echo $left | tr ' ' '\n' | xargs -P $P -I{} sh -c 'python3 scripts/validate_bank53.py {} > logs/validate_o2/{}.log 2>&1'
echo "$(date) DONE" >> logs/validate_o2/launcher.log

#!/bin/bash
# Exp 54: resumable parallel Lean eval/label on skampere1 (CPU). Usage: P=16 bash scripts/launch54.sh eval|label
cd "$(dirname "$0")/.." || exit 1
mkdir -p logs work
export PYTHONNOUSERSITE=1
export SRCROOT=${SRCROOT:-/lfs/skampere1/0/brando9/grok_ttj/e54src}  # Exp 53 source snapshot (gold sha256 checked per task)
P=${P:-16}; PH=$1
if [ "$PH" = eval ]; then
  todo=$(python3 -c "import json,sys;sys.path.insert(0,'scripts');import gen54;print(' '.join(t['task'] for t in json.load(open(gen54.E53/'results/source_tasks53.json')) if t['task'] not in gen54.EXCLUDE))")
  todo=$(for t in $todo; do [ -s work/$t/eval.json ] || echo $t; done)
else
  todo=$(python3 -c "import json;print(' '.join(sorted(set(i['task'] for i in json.load(open('results/bank54_proposals.json'))))))")
  todo=$(for t in $todo; do [ -s work/$t/label.json ] || echo $t; done)
fi
echo "$(date) $PH todo $(echo $todo | wc -w)" >> logs/launcher.log
echo $todo | tr ' ' '\n' | xargs -P $P -I{} sh -c "python3 scripts/gen54.py $PH {} > logs/$PH.{}.log 2>&1"
echo "$(date) $PH DONE" >> logs/launcher.log

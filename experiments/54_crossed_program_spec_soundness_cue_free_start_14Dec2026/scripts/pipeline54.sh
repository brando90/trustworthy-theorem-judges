#!/bin/bash
# Exp 54 pipeline (nohup on skampere1; survives agent interruptions). Waits for Lean labels, freezes, runs the gate,
# and ONLY if the gate passes on this frozen bank runs the three gateway judges, then the frozen analysis.
cd "$(dirname "$0")/.." || exit 1
PY=${PY:-/lfs/skampere1/0/brando9/grok_ttj/venv54/bin/python}
log() { echo "$(date) $*" >> logs/pipeline.log; }
while pgrep -u "$USER" -f "gen54.py label" > /dev/null; do sleep 20; done
log "labels done"; python3 scripts/gen54.py freeze >> logs/pipeline.log 2>&1
$PY scripts/analyze54.py gate primary >> logs/pipeline.log 2>&1
if ! $PY -c "import json,sys;sys.exit(0 if json.load(open('results/gate54_primary.json'))['gate_pass'] else 1)"; then log "GATE FAILED: stop, no judge call"; exit 0; fi
log "gate passed; judges start"
for m in claude-opus-5-5 gpt-6-astra gpt-6.1-sol; do
  JUDGE_HTTP=1 python3 scripts/run_judges54.py --model $m --workers 6 >> logs/judge_$m.log 2>&1 &
done
wait; log "judges done"
$PY scripts/analyze54.py judges primary >> logs/pipeline.log 2>&1
$PY scripts/analyze54.py judges sensitivity >> logs/pipeline.log 2>&1 || true
log "PIPELINE DONE"

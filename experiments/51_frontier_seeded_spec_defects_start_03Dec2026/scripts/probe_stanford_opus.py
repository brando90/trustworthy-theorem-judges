"""12-03-2026: one included Stanford Claude readiness probe; never Vals Claude."""
from run_judges import *
gate=CLI.ClaudeGate();start=stamp()
try:
 res=CLI.call_opus('claude-stanford','Return exactly READY. Do not use tools.',75,gate)
except subprocess.TimeoutExpired:res={'returncode':124,'text':'','error':'75s timeout'}
out={'date':'12-03-2026','started':start,'finished':stamp(),'model_requested':'claude-opus-5-5','harness':'Claude Code Stanford included-plan readiness probe, high','subscription_evidence':'plan-router current attestation 12-03-2026 07:50 UTC; overageStatus rejected, isUsingOverage false; expires 12-04-2026 15:50 UTC','result':res,'limit_events':gate.last,'gate_blocked':gate.blocked}
p=E/'results/availability/claude_stanford_readiness.json';p.write_text(json.dumps(out,indent=2));print(json.dumps({'returncode':res['returncode'],'text':res.get('text'),'blocked':gate.blocked,'limit_events':gate.last},indent=2))

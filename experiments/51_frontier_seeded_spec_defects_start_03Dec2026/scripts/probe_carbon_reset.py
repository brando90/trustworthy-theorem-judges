"""12-03-2026: one included-plan readiness recheck after the reset time in the brief."""
from run_judges import *
TARGET=datetime.datetime(2026,12,3,20,5,tzinfo=datetime.timezone.utc).timestamp()
out=E/'results/availability/gemini-4-carbon-high_reset_recheck_12-03-2026.json'
if out.exists():print(stamp(),'SKIP existing one-shot readiness receipt',flush=True);raise SystemExit(0)
while time.time()<TARGET:time.sleep(min(30,TARGET-time.time()))
started=stamp();print(started,'ONE readiness recheck; no specification or label supplied; timeout75s',flush=True)
try:response=call_agy(MODELS['carbon'],'Return exactly READY. Do not use tools.',60)
except subprocess.TimeoutExpired:response={'returncode':124,'error':'readiness timeout75s'}
record={'date':'12-03-2026','started':started,'finished':stamp(),'model_requested':MODELS['carbon'],'harness':'agy CLI high; included-plan readiness only','paid_cost_usd':0,**response};out.write_text(json.dumps(record,indent=2)+'\n');print(stamp(),'END readiness returncode',record['returncode'],flush=True)

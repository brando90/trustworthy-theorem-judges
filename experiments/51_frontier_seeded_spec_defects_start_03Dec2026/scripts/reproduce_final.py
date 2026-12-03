"""12-03-2026: bounded reproducibility check; no model calls or label reconstruction."""
from pathlib import Path
import datetime, hashlib, json, subprocess
from zoneinfo import ZoneInfo
E=Path(__file__).resolve().parents[1];ROOT=E.parents[1]
commands=['analyze.py','analyze_diagnostic.py','audit_forecasts.py','independent_numbers.py','analyze_smoke.py','audit_agy_runtime.py']
outputs=['analysis.json','family_metrics.csv','domain_diagnostic.json','forecast_audit.json','smoke_summary.json','agy_runtime_audit.json']
def now():return datetime.datetime.now(ZoneInfo('America/Los_Angeles')).isoformat()
def hashes():return {p:hashlib.sha256((E/'results'/p).read_bytes()).hexdigest() for p in outputs}
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
for name in commands:
 p=E/'scripts'/name
 assert subprocess.check_output(['git','show',commit+':'+str(p.relative_to(ROOT))],cwd=ROOT)==p.read_bytes(),name+' differs from committed code'
start=now()
with (E/'logs/recompute_check_12-03-2026.log').open('w') as log:
 for cycle in range(2):
  log.write(f'12-03-2026 cycle {cycle+1}: committed scripts, no model calls\n');log.flush()
  for name in commands:
   subprocess.run(['python3',str(E/'scripts'/name)],cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,check=True,timeout=300)
  if cycle==0:first=hashes()
  else:assert first==hashes(),'nondeterministic numerical outputs'
receipt={'date':'12-03-2026','status':'PASS','started':start,'finished':now(),'code_commit':commit,'exact_output_sha256':first,'unchanged':True,'note':'Two fresh numerical runs from all cached responses; no model calls, no labels changed.'}
(E/'results/recomputation_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))

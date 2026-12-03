"""12-03-2026: synthetic transport-budget test; no model or network call."""
import run_judges as R
from pathlib import Path
from types import SimpleNamespace
import tempfile,json,time
print('12-03-2026 SYNTHETIC transport control: no model or network calls')
R.CLI.codex_gate=lambda route:(True,{})
calls=[]
def fake(route,prompt,timeout):
 calls.append(1);return {'returncode':0,'text':'{"p_defective":0.5,"class":"other","reason":"Synthetic fixture."}','non_message_items':0}
R.CLI.call_astra=fake;R._MAX_CALLS=5;R._CALL_COUNT=0;R.DEADLINE=time.time()+60
with tempfile.TemporaryDirectory(prefix='exp51_transport_test_') as d:
 R.E=Path(d);(R.E/'p.py').write_text('def f(n): return n\n');code='theorem t : True := sorry\n';(R.E/'c.lean').write_text(code)
 row={'id':'synthetic_fixture','task':'synthetic_fixture','python':'p.py','candidate':'c.lean','gold':'c.lean','sha256':R.sha(code)}
 with R.concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(lambda rep:R.job(SimpleNamespace(model='astra'),row,'M1',0,rep),range(12)))
 records=[json.loads(p.read_text()) for p in (R.E/'results/cache').rglob('*.json')]
 assert len(calls)==5 and sum(len(r['attempts']) for r in records)==5
 assert sum(r['status']=='ok' for r in records)==5
print('12-03-2026 PASS: exact five-attempt budget under four concurrent workers; synthetic fixtures only')

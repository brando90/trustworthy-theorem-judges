"""12-03-2026: one preregistered-after-smoke exploratory domain clarification."""
import run_judges as R
from run_judges import *
from types import SimpleNamespace
R.DEADLINE=min(R.DEADLINE,datetime.datetime(2026,12,3,20,30,tzinfo=datetime.timezone.utc).timestamp())
log=E/'logs/astra_full_12-03-2026.log'
print(stamp(),'WAIT for original Astra full completion; diagnostic deadline 12:30 PST',flush=True)
while time.time()<R.DEADLINE:
 lines=log.read_text().splitlines()
 if lines and 'END astra' in lines[-1]:
  if 'True' in lines[-1]:print(stamp(),'STOP: original quota gate',flush=True);raise SystemExit(0)
  break
 time.sleep(20)
else:print(stamp(),'STOP: deadline before launch',flush=True);raise SystemExit(0)
bank=json.loads((E/'results/bank.json').read_text());freeze=json.loads((E/'results/FREEZE.json').read_text());assert sha((E/'results/bank.json').read_text())==freeze['bank_sha256']
R._MAX_CALLS=942
args=SimpleNamespace(model='astra');requests=[(r,'M1_domain_clarified',i,rep) for rep in range(3) for i,r in enumerate(bank)]
print(stamp(),'START diagnostic',len(requests),'requests',flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
 for _ in ex.map(lambda x:R.job(args,*x),requests):pass
print(stamp(),'END diagnostic stop_flag',R.STOP.is_set(),flush=True)

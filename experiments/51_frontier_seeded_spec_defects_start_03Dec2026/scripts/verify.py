"""12-03-2026: check frozen inputs, semantic receipts, response provenance, and recomputation."""
from build_bank import *
from run_judges import prompt,parse
import subprocess,collections
freeze=json.loads((E/'results/FREEZE.json').read_text());bank=json.loads((E/'results/bank.json').read_text())
assert sha((E/'results/bank.json').read_text())==freeze['bank_sha256']
for file,digest in freeze['files'].items():assert sha((E/file).read_text())==digest,file
byid={r['id']:(i,r) for i,r in enumerate(bank)};counts=collections.Counter()
for r in bank:
 receipt=json.loads((E/r['validation']['receipt']).read_text());assert receipt['returncode']==0,r['id']
 if r['evidence']['kind']=='ground_counterexample':assert 'GOLD=true' in receipt['stdout'] and 'MUTANT=false' in receipt['stdout']
 if r['evidence']['kind']=='wrong_program':
  w=(E/r['evidence']['witness']).read_text();assert 'sorry' not in w and 'axiom ' not in w
 if r['evidence']['kind']=='joint_contradiction':assert 'sorryAx' not in '\n'.join(x for x in receipt['stdout'].splitlines() if 'depends on axioms' in x)
 counts[r['evidence']['kind']]+=1
seen=set();responses=0
for file in (E/'results/cache').rglob('*.json'):
 record=json.loads(file.read_text());i,row=byid[record['item']];p=prompt(row,record['mode'],i)
 assert sha(p)==record['prompt_hash'];assert (file.parent/(record['cache_key']+'.prompt.txt')).read_text()==p
 key=sha(json.dumps([record['model_requested'],record['mode'],p,record['repeat']]))
 assert key==record['cache_key']==file.stem;assert key not in seen;seen.add(key)
 assert len(record['attempts'])<=2
 if record['status']=='ok':assert parse(record['attempts'][-1]['text'])==record['parsed'];responses+=1
print(json.dumps({'date':'12-03-2026','status':'PASS','bank_items':len(bank),'frozen_files':len(freeze['files']),'label_evidence':dict(counts),'cache_records':len(seen),'valid_responses':responses},indent=2))

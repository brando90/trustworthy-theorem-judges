"""12-03-2026: check frozen inputs, semantic receipts, response provenance, and recomputation."""
from build_bank import *
from run_judges import prompt,parse
import subprocess,collections
freeze=json.loads((E/'results/FREEZE.json').read_text());bank=json.loads((E/'results/bank.json').read_text())
assert sha((E/'results/bank.json').read_text())==freeze['bank_sha256']
assert subprocess.check_output(['git','show','b0954381:'+str((E/'PREREG.md').relative_to(ROOT))],cwd=ROOT).decode()==(E/'PREREG.md').read_text()
commit_times={commit:int(subprocess.check_output(['git','show','-s','--format=%ct',commit],cwd=ROOT)) for commit in ['b0954381','c7d75292','3ec306f9']}
import datetime
for file,digest in freeze['files'].items():assert sha((E/file).read_text())==digest,file
source_revision='67fcc2bae293057c5b25a29cf1ed9d28f6b909b7'
for source in json.loads((E/'results/source_manifest.json').read_text()):
 for path,digest in [(source['source_gold'],source['source_sha256']),(source['source_gold'].replace('gold_lean/reference.lean','python_source/source.py'),source['python_sha256'])]:
  original=subprocess.check_output(['git','show',source_revision+':'+path],cwd=ROOT).decode();assert sha(original)==digest,path
byid={r['id']:(i,r) for i,r in enumerate(bank)};counts=collections.Counter()
for r in bank:
 receipt=json.loads((E/r['validation']['receipt']).read_text());assert receipt['returncode']==0,r['id']
 if r['evidence']['kind']=='ground_counterexample':assert 'GOLD=true' in receipt['stdout'] and 'MUTANT=false' in receipt['stdout']
 if r['evidence']['kind']=='wrong_program':
  w=(E/r['evidence']['witness']).read_text();assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',w)
 if r['evidence']['kind']=='joint_contradiction':assert 'sorryAx' not in '\n'.join(x for x in receipt['stdout'].splitlines() if 'depends on axioms' in x)
 counts[r['evidence']['kind']]+=1
audit_dir=E/'results/witness_axiom_audit'
if (audit_dir/'summary.json').exists():
 audited=0;proofs=0
 for row in bank:
  if row['evidence']['kind']!='wrong_program':continue
  a=json.loads((audit_dir/(row['id']+'.json')).read_text());assert a['status']=='PASS' and a['receipt']['returncode']==0
  assert a['original_witness_sha256']==sha((E/row['evidence']['witness']).read_text())
  assert a['audit_source_sha256']==sha((audit_dir/(row['id']+'.lean')).read_text())
  assert set(a['axioms']) <= {'propext','Classical.choice','Quot.sound'}
  assert a['expected_proofs']==a['reported_proofs'];proofs+=a['reported_proofs'];audited+=1
 summary=json.loads((audit_dir/'summary.json').read_text());assert summary['status']=='PASS' and summary['certificates']==audited and summary['proofs']==proofs
seen=set();responses=0
for file in (E/'results/cache').rglob('*.json'):
 record=json.loads(file.read_text());i,row=byid[record['item']];p=prompt(row,record['mode'],i)
 started=datetime.datetime.fromisoformat(record['started']).timestamp();assert started>commit_times['b0954381'] and started>commit_times['c7d75292']
 if record['mode']=='M1_domain_clarified':assert started>commit_times['3ec306f9']
 assert sha(p)==record['prompt_hash'];assert (file.parent/(record['cache_key']+'.prompt.txt')).read_text()==p
 key=sha(json.dumps([record['model_requested'],record['mode'],p,record['repeat']]))
 assert key==record['cache_key']==file.stem;assert key not in seen;seen.add(key)
 assert len(record['attempts'])<=2
 if record['status']=='ok':
  assert parse(record['attempts'][-1]['text'])==record['parsed'];assert record['attempts'][-1].get('non_message_items',0)==0;responses+=1
print(json.dumps({'date':'12-03-2026','status':'PASS','bank_items':len(bank),'frozen_files':len(freeze['files']),'label_evidence':dict(counts),'cache_records':len(seen),'valid_responses':responses},indent=2))

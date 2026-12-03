"""12-03-2026: kernel dependency audit of existing semantic witness proofs; no judge call."""
from validate import *
ALLOWED={'propext','Classical.choice','Quot.sound'}
def audit(row):
 original=(E/row['evidence']['witness']).read_text();out=['-- 12-03-2026: axiom audit copy; frozen witness unchanged'];names=[]
 for i,c in enumerate(chunks(original)):
  if c.startswith('example '):c=c.replace('example ',f'theorem exp51_audit_refutation_{i} ',1)
  out.append(c)
  m=re.match(r'(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(\S+)',c)
  if m:names.append(m[1]);out.append('#print axioms '+m[1])
 code='\n\n'.join(out)+'\n';assert 'sorry' not in code and 'native_decide' not in code
 path=E/'results/witness_axiom_audit'/(row['id']+'.lean');put(path,code)
 receipt=call(path);reported=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',receipt['stdout']);deps=set(x.strip() for group in reported for x in group.split(',') if x.strip());n=receipt['stdout'].count('does not depend on any axioms')+len(reported)
 result={'date':'12-03-2026','item':row['id'],'original_witness_sha256':sha(original),'audit_source_sha256':sha(code),'expected_proofs':len(names),'reported_proofs':n,'axioms':sorted(deps),'status':'PASS' if receipt['returncode']==0 and n==len(names) and not deps-ALLOWED else 'FAIL','receipt':receipt};put(path.with_suffix('.json'),json.dumps(result,indent=2)+'\n');print(row['id'],result['status'],n,'proofs',sorted(deps),flush=True);return result
bank=json.loads((E/'results/bank.json').read_text());selected=[r for r in bank if r['evidence']['kind']=='wrong_program']
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:rows=list(ex.map(audit,selected))
summary={'date':'12-03-2026','model':'none; Lean 4.22.0 kernel dependency audit','purpose':'Existing wrong-program witness validity, not Lean-admission prediction','status':'PASS' if all(r['status']=='PASS' for r in rows) else 'FAIL','certificates':len(rows),'proofs':sum(r['reported_proofs'] for r in rows),'failures':[r['item'] for r in rows if r['status']!='PASS'],'allowed_standard_axioms':sorted(ALLOWED),'labels_changed':False}
put(E/'results/witness_axiom_audit/summary.json',json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2),flush=True)

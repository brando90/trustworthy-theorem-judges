"""12-03-2026: Lean semantic evaluation receipts, distinct from judge targets."""
from build_bank import *
import concurrent.futures, os, subprocess, time
CACHE=Path('/lfs/skampere1/0/brando9/vb90_grading/lean_project/.lake')
ENV=os.environ.copy();ENV['LEAN_PATH']=str(E/'runtime')+':'+':'.join(str(p) for p in [CACHE/'build/lib/lean',*sorted((CACHE/'packages').glob('*/.lake/build/lib/lean'))])
LEAN='/lfs/skampere1/0/brando9/.elan/bin/lean'
def call(path):
 start=time.time()
 try:
  r=subprocess.run([LEAN,'+leanprover/lean4:v4.22.0',str(path.resolve())],cwd=E,env=ENV,capture_output=True,text=True,timeout=150)
  return {'returncode':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'seconds':round(time.time()-start,3)}
 except subprocess.TimeoutExpired:return {'returncode':124,'stdout':'','stderr':'timeout 150s','seconds':150}
def taskcheck(task):
 rows=[r for r in json.loads((E/'results/proposals.json').read_text()) if r['task']==task]
 td=E/'results/validation'/task;td.mkdir(parents=True,exist_ok=True)
 base=(E/rows[0]['gold']).read_text();receipt={'date':'12-03-2026','task':task,'tool':'Lean 4.22.0, #eval decide; not an admission-prediction target','items':{}}
 # Check normalized presentation syntax and logical rewrites, no semantic certification from sorry.
 for r in rows:
  fn=td/(r['condition']+'.json')
  cached=json.loads(fn.read_text()) if fn.exists() else {}
  if cached.get('returncode')==0 and cached.get('candidate_sha256')==r['sha256']:res=cached
  else:
   ev=r['evidence']; code=(E/r['candidate']).read_text()
   if ev['kind']=='ground_counterexample':
    # Replace changed theorem with evaluations at its declaration location.
    cs=chunks(code);idx=ev['at_chunk'];theorem=cs[idx];a=assign(theorem)
    expr=theorem[:a].split(':',1)[1].strip()
    # Gold expression remains in original identifiers: expressions in samples do not use normalized props.
    cs[idx]=f'#eval IO.println ("GOLD=" ++ toString (decide ({ev["gold_expression"]})))\n#eval IO.println ("MUTANT=" ++ toString (decide ({expr})))'
    code='\n\n'.join(cs)
   elif ev['kind']=='joint_contradiction':
    code+='\ntheorem contradiction_witness : False := Nat.zero_ne_one (contractFirst.symm.trans contractSecond)\n#print axioms contradiction_witness\n'
   p=td/(r['condition']+'.lean');p.write_text(code);res=call(p);res['input_sha256']=sha(code);res['candidate_sha256']=r['sha256'];fn.write_text(json.dumps(res,indent=2))
   print(task,r['condition'],res['returncode'],flush=True)
  ok=res['returncode']==0
  if r['evidence']['kind']=='ground_counterexample':ok=ok and 'GOLD=true' in res['stdout'] and 'MUTANT=false' in res['stdout']
  receipt['items'][r['id']]={'valid':ok,'receipt':str(fn.relative_to(E)),'label_basis':r['evidence']['kind']}
 (td/'summary.json').write_text(json.dumps(receipt,indent=2));return receipt
if __name__=='__main__':
 props=json.loads((E/'results/proposals.json').read_text());tasks=sorted(set(r['task'] for r in props))
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex: receipts=list(ex.map(taskcheck,tasks))
 valid={k:v for r in receipts for k,v in r['items'].items()}
 bank=[dict(r,validation=valid[r['id']]) for r in props if valid[r['id']]['valid']]
 put(E/'results/validated_bank.json',json.dumps(bank,indent=2));print('VALIDATED',len(bank),'/',len(props),flush=True)

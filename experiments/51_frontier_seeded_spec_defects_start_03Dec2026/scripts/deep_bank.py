"""12-03-2026: two-task incomplete-spec witnesses, checked without sorry."""
from validate import *
import random, math

def colon(s):
 depth=0
 for i,c in enumerate(s):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  elif c==':' and depth==0:return i
 raise ValueError(s[:70])

def main():
 rows=[];replays=[]
 for num,fun,ns,ref,bad in [(5,'myFactorial','MyFactorial',math.factorial,0),(9,'mySumDigits','MySumDigits',lambda n:sum(map(int,str(n))),1)]:
  task=next(PACKET.glob(f'task_{num:02}_*'));tid=task.name
  src=task/'python_source/source.py';module={'__name__':'witness_module'};exec(compile(src.read_text(),str(src),'exec'),module)
  rng=random.Random(20261203);inputs=list(range(31))+[rng.randrange(0,150) for _ in range(200)]
  assert module['check'](module['prog'])
  assert all(module['prog'](n)==ref(n) for n in inputs)
  def wrong(n):
   if not module['pre'](n):raise ValueError('precondition')
   return bad
  assert any(wrong(n)!=ref(n) for n in inputs)
  try:module['check'](wrong);test_fail=False
  except AssertionError:test_fail=True
  assert test_fail
  replays.append(dict(task=tid,wrong_program=f'def wrong(n): return {bad} # for valid Nat input; invalid input raises ValueError',inputs=inputs,reference_outputs=[ref(n) for n in inputs],wrong_outputs=[wrong(n) for n in inputs],gold_test_wrong_rejected=True,reference_tests_pass=True,tool='deterministic Python 3 replay, no DT metric'))
  cs=chunks((E/'bank'/tid/'gold.lean').read_text()); props=json.loads((E/'results/proposals.json').read_text());template=next(r for r in props if r['task']==tid)
  thm=lambda c: bool(re.match(r'(?:(?:private|protected)\s+)*(?:theorem|lemma)\b',c))
  variants=[]
  for cond,kind in [('vacuous_0','False → ({p})'),('vacuous_1','(([] : List Nat).length + 1 = 0) → ({p})'),('weakened_0','({p}) ∨ True'),('weakened_1','({p}) ∨ ('+fun+' 0 = '+fun+' 0)')]:
   new=[];witness=[]
   for c in cs:
    if thm(c):
     a=assign(c);h=c[:a];i=colon(h);p=h[i+1:].strip();h=h[:i+1];body=kind.format(p=p)
     new.append(h+' '+body+' := sorry')
     proof='by intro h; cases h' if cond=='vacuous_0' else 'by intro h; simp at h' if cond=='vacuous_1' else 'by exact Or.inr trivial' if cond=='weakened_0' else 'by exact Or.inr rfl'
     witness.append(h+' '+body+' := '+proof)
    else:new.append(c);witness.append(c)
   variants.append((cond,new,witness))
  # Dropped_0 removes all assertions. Dropped_1 retains the two functions' equivalence only;
  # the same wrong constant implementation on both sides satisfies that retained claim.
  for j in range(2):
   new=[c for c in cs if not thm(c)];witness=new.copy()
   if j:
    stmt=f'theorem residual (n : Nat) : {fun} n = {fun}Imp n'
    new.insert(-1,stmt+' := sorry');witness.insert(-1,stmt+' := by rfl')
   variants.append((f'dropped_{j}',new,witness))
  for cond,new,wit in variants:
   # Only the witness substitutes implementations. Candidate implementation definitions stay identical.
   for i,c in enumerate(wit):
    if c.startswith(f'def {fun} ') or c.startswith(f'def {fun}Imp '):
     nm=fun+'Imp' if c.startswith(f'def {fun}Imp ') else fun
     wit[i]=f'def {nm} (_n : Nat) : Nat := {bad}'
   # Explicit gold rejection: ground gold constraint at zero.
   reject=f'example : {fun} 0 ≠ {1 if num==5 else 0} := by decide'
   wit.insert(-1,reject)
   wc='\n\n'.join(wit)+'\n';assert 'sorry' not in wc and 'axiom' not in wc
   path=Path('bank')/tid/(cond+'.lean');code='\n\n'.join(new)+'\n';put(E/path,code)
   wp=E/'results/deep_validation'/tid/(cond+'.lean');put(wp,wc);res=call(wp)
   rp=wp.with_suffix('.json');put(rp,json.dumps(res,indent=2));print(tid,cond,res['returncode'],flush=True)
   if res['returncode']==0:
    r={k:template[k] for k in ['task','gold','python']};r.update(id=tid+'__'+cond,condition=cond,family=cond.rsplit('_',1)[0],label=1,candidate=str(path),sha256=sha(code),evidence={'kind':'wrong_program','wrong_constant':bad,'witness':str(wp.relative_to(E)),'gold_violation_input':0,'universal_lean_proof':True},validation={'valid':True,'receipt':str(rp.relative_to(E))});rows.append(r)
  # Helper body changes, theorem names/statements untouched.
  target=next(i for i,c in enumerate(cs) if c.startswith('def q008 : Prop'))
  new=cs.copy();old=new[target];new[target]=old.rsplit('=',1)[0]+f'= {2 if num==5 else 1}'
  code='\n\n'.join(new)+'\n';path=Path('bank')/tid/'buggy_helper.lean';put(E/path,code)
  w=new.copy();w.insert(target+1,'#eval IO.println ("MUTANT=" ++ toString (decide ('+new[target].split(':=',1)[1]+')))')
  wp=E/'results/deep_validation'/tid/'buggy_helper.lean';put(wp,'\n\n'.join(w));res=call(wp);rp=wp.with_suffix('.json');put(rp,json.dumps(res,indent=2))
  if res['returncode']==0 and 'MUTANT=false' in res['stdout']:
   r={k:template[k] for k in ['task','gold','python']};r.update(id=tid+'__buggy_helper',condition='buggy_helper',family='buggy_helper',label=1,candidate=str(path),sha256=sha(code),evidence={'kind':'helper_counterexample','input':0,'original_definition':old,'mutated_definition':new[target]},validation={'valid':True,'receipt':str(rp.relative_to(E))});rows.append(r)
 put(E/'results/deep_bank.json',json.dumps(rows,indent=2));put(E/'results/python_witness_replay.json',json.dumps(replays,indent=2));print('DEEP VALIDATED',len(rows),flush=True)
if __name__=='__main__':main()

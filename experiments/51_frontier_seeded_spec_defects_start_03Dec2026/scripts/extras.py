"""12-03-2026: equivalence controls and natural-spec input inventory."""
from validate import *
p=E/'results/equivalence_rules.lean'
code='''import Mathlib
example (P : Prop) : P ↔ ¬ (¬ P) := by tauto
example (P : Prop) : P ↔ P ∧ True := by tauto
example (P : Prop) : P ↔ (True → P) := by tauto
example (P : Prop) : P ↔ ¬ (¬ P ∨ False) := by tauto
example (n : Nat) : n = 0 ↔ n ≤ 0 := by omega
'''
put(p,code);res=call(p);put(p.with_suffix('.json'),json.dumps(res,indent=2));assert res['returncode']==0,res
props=json.loads((E/'results/proposals.json').read_text());t=next(r for r in props if r['task'].startswith('task_09') and r['condition']=='identity')
s=(E/t['candidate']).read_text();assert 'def q008 : Prop := mySumDigits 0 = 0' in s
s=s.replace('def q008 : Prop := mySumDigits 0 = 0','def q008 : Prop := mySumDigits 0 ≤ 0');path=Path('bank')/t['task']/'equivalent_le_zero.lean';put(E/path,s)
r={k:t[k] for k in ['task','gold','python']};r.update(id=t['task']+'__equivalent_le_zero',condition='equivalent_le_zero',family='none',label=0,candidate=str(path),sha256=sha(s),evidence={'kind':'equivalent_nat_zero','certificate':'results/equivalence_rules.lean'},validation={'valid':True,'receipt':'results/equivalence_rules.json'})
put(E/'results/extra_bank.json',json.dumps([r],indent=2))
files=sorted(PACKET.glob('task_*/agent_lean/*.lean'))
put(E/'results/natural_inventory.json',json.dumps({'date':'12-03-2026','status':'NOT_BUILT','count':len(files),'machine_labeled':0,'reason':'No validated mapping from these heterogeneous Lean candidate declarations to executable predicates on replacement programs was built; 0 < 40. Human FSC is not a semantic defect label. This inventory does not assert that machine labeling is impossible.','files':[{'path':str(f.relative_to(ROOT)),'sha256':sha(f.read_text())} for f in files]},indent=2));print('equivalence proofs passed; natural candidates',len(files))

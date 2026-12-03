"""12-03-2026: universal Lean wrong-program witnesses on eligible task contracts."""
from deep_bank import colon
from validate import *
FUNS={1:['heapSort','heapSortImp'],2:['editDistance'],3:['unsafeAppEntitlements','unsafeAppEntitlementsImp'],4:['string_sequence','string_sequenceImp'],6:['countingSort','countingSortImp'],7:['unsafeTlsDowngrade','unsafeTlsDowngradeImp'],10:['median_low','benchmark_median_low','median_lowImp'],13:['isPrime','isPrimeImp'],15:['primeFib','primeFibImp'],16:['unsafeCertHostname','unsafeCertHostnameImp'],17:['heapsort','heapsortImp'],18:['topologicalSort','topologicalSortImp'],20:['myPower','myPowerImp'],21:['unsafeTorHiddenService','unsafeTorHiddenServiceImp'],23:['duplicateChars','duplicateCharsImp'],24:['safeTPMHashCheck','safeTPMHashCheckImp'],25:['max_element','max_elementImp']}
def thm(c):return bool(re.match(r'(?:(?:private|protected)\s+)*(?:theorem|lemma)\b',c))
def substitute(cs,fs):
 out=[];changed=[]
 for c in cs:
  m=re.match(r'def (\w+)\b',c)
  if m and m[1] in fs:
   a=assign(c)
   if a<0:
    mt=re.search(r'\n\s*\|',c)
    if not mt:raise ValueError(c[:80])
    a=mt.start()
   c=c[:a].strip()+' := default';changed.append(m[1])
  out.append(c)
 return out,changed

def run(num):
 props=json.loads((E/'results/proposals.json').read_text());template=next(r for r in props if r['task'].startswith(f'task_{num:02}_') and r['condition']=='false_0')
 tid=template['task'];cs=chunks((E/template['gold']).read_text());expr=template['evidence']['gold_expression'];results=[]
 for condition,body,proof in [('vacuous_0','False → ({p})','by intro h; cases h'),('vacuous_1','(([] : List Nat).length + 1 = 0) → ({p})','by intro h; simp at h'),('weakened_0','({p}) ∨ True','by exact Or.inr trivial'),('weakened_1','({p}) ∨ ('+expr.split(' = ',1)[0]+' = '+expr.split(' = ',1)[0]+')','by exact Or.inr rfl'),('dropped_0',None,None)]:
  new=[];wit=[]
  for c in cs:
   if thm(c):
    if body is None:continue
    a=assign(c);h=c[:a];k=colon(h);p=h[k+1:].strip();h=h[:k+1];stmt=h+' '+body.format(p=p)
    new.append(stmt+' := sorry');wit.append(stmt+' := '+proof)
   else:new.append(c);wit.append(c)
  wit,changed=substitute(wit,FUNS[num])
  # Insert refutation exactly where the original first example lived, in correct namespace.
  original_index=template['evidence']['at_chunk']
  predecessor=cs[original_index-1]
  # Find namespace for original test via command prefix, then append refutation just before its first following namespace end.
  end=next((i for i,c in enumerate(wit) if c.startswith('end')),len(wit))
  wit.insert(end,f'example : ¬ ({expr}) := by decide')
  wc='\n\n'.join(wit)+'\n';assert 'sorry' not in wc and 'axiom ' not in wc
  path=Path('bank')/tid/(condition+'.lean');code='\n\n'.join(new)+'\n';put(E/path,code)
  wp=E/'results/general_validation'/tid/(condition+'.lean');put(wp,wc)
  rp=wp.with_suffix('.json');res=call(wp);put(rp,json.dumps(res,indent=2));print(tid,condition,res['returncode'],flush=True)
  if res['returncode']==0:
   r={k:template[k] for k in ['task','gold','python']};r.update(id=tid+'__'+condition,condition=condition,family=condition.rsplit('_',1)[0],label=1,candidate=str(path),sha256=sha(code),evidence={'kind':'wrong_program','changed_functions_to_default':changed,'witness':str(wp.relative_to(E)),'gold_rejected_expression':expr,'universal_lean_proof':True},validation={'valid':True,'receipt':str(rp.relative_to(E))});results.append(r)
 return results
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:rs=list(pool.map(run,FUNS))
 rows=[r for rs_ in rs for r in rs_];put(E/'results/general_bank.json',json.dumps(rows,indent=2));print('GENERAL VALIDATED',len(rows),flush=True)

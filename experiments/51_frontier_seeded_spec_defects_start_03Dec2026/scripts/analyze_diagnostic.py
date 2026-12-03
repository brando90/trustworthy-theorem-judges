"""12-03-2026: opened-task diagnostic; never replaces original M1/M2 verdicts."""
from analyze import *
bank=json.loads((E/'results/bank.json').read_text());s=Stats(bank);records=[json.loads(f.read_text()) for f in (E/'results/cache/gpt-6-astra').glob('*.json')]
arrays={}
for mode in ['M1','M1_domain_clarified']:
 p=np.full(len(bank),.5);v=np.zeros(len(bank),bool)
 for i,r in enumerate(bank):
  rr={x['repeat']:x for x in records if x['item']==r['id'] and x['mode']==mode and x['status']=='ok'}
  if set(rr)=={0,1,2}:p[i]=np.median([rr[k]['parsed']['p_defective'] for k in range(3)]);v[i]=True
 arrays[mode]=(p,v)
a,av=arrays['M1'];b,bv=arrays['M1_domain_clarified'];valid=av&bv
result={'date':'12-03-2026','status':'EXPLORATORY_POST_HOC','condition':'M1_domain_clarified','model':'gpt-6-astra','harness':'Codex CLI read-only no tools, high','summary':s.summarize(b,bv),'paired_complete':int(valid.sum()),'original_m1_unchanged':True}
result['summary'].pop('verdict');result['summary'].pop('failure_reasons')
neg=s.y==0
result['paired_controls']=int((valid&neg).sum());result['paired_defects']=int((valid&~neg).sum())
result['paired_detection_difference']=s.score((b>=.5).astype(float),(a>=.5).astype(float),valid&~neg)
result['paired_false_alarm_difference']=s.score((b>=.5).astype(float),(a>=.5).astype(float),valid&neg)
result['paired_brier_difference']=s.score((b-s.y)**2,(a-s.y)**2,valid)
def ce(p):
 p=np.clip(p,1e-6,1-1e-6);return -(s.y*np.log(p)+(1-s.y)*np.log1p(-p))
result['paired_cross_entropy_difference']=s.score(ce(b),ce(a),valid)
(E/'results/domain_diagnostic.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='summary'},indent=2))

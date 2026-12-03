"""12-03-2026: descriptive fixed-smoke summary, not a replacement qualification rule."""
from analyze import E,Stats,np,json
bank=[r for r in json.loads((E/'results/bank.json').read_text()) if r['task'].startswith(('task_05_','task_09_'))]
records=[json.loads(p.read_text()) for p in (E/'results/cache').rglob('*.json')]
s=Stats(bank);out={'date':'12-03-2026','scope':'Fixed smoke selected before first calls; descriptive two-task estimates, no cross-model generalization. Full-bank verdicts remain in analysis.json.','items':len(bank),'tasks':s.tasks,'models':{}}
for model in ['gpt-6-astra','claude-opus-5-5-high']:
 out['models'][model]={}
 for mode in ['M2','M1']:
  p=np.full(len(bank),.5);valid=np.zeros(len(bank),bool)
  for i,r in enumerate(bank):
   rr={x['repeat']:x['parsed']['p_defective'] for x in records if x['model_requested']==model and x['mode']==mode and x['item']==r['id'] and x['status']=='ok'}
   if set(rr)=={0,1,2}:p[i]=np.median(list(rr.values()));valid[i]=True
  result=s.summarize(p,valid)
  result.pop('verdict');result.pop('failure_reasons')
  out['models'][model][mode]=result
(E/'results/smoke_summary.json').write_text(json.dumps(out,indent=2)+'\n')
print('12-03-2026 fixed-smoke descriptive summary; no model calls')

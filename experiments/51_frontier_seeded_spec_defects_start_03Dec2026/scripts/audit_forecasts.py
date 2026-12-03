"""12-03-2026: descriptive error ledger and preregistered M2 presentation controls."""
from analyze import *
bank=json.loads((E/'results/bank.json').read_text());records=[json.loads(f.read_text()) for f in sorted((E/'results/cache').rglob('*.json'))]
s=Stats(bank);out={'date':'12-03-2026','labels_unchanged':True,'models':{}}
for model in ['gpt-6-astra','claude-opus-5-5-high','gemini-4-carbon-high']:
 out['models'][model]={}
 for mode in ['M2','M1','M1_domain_clarified']:
  rows=[];p=np.full(len(bank),.5);valid=np.zeros(len(bank),bool)
  for i,r in enumerate(bank):
   rr={x['repeat']:x for x in records if x['model_requested']==model and x['mode']==mode and x['item']==r['id'] and x['status']=='ok'}
   if set(rr)!={0,1,2}:continue
   vals=[rr[k]['parsed']['p_defective'] for k in range(3)];p[i]=float(np.median(vals));valid[i]=True
   rows.append({'item':r['id'],'task':r['task'],'family':r['family'],'condition':r['condition'],'label':r['label'],'median':p[i],'probabilities':vals,'classes':[rr[k]['parsed']['class'] for k in range(3)],'reasons':[rr[k]['parsed']['reason'] for k in range(3)],'reference_label_error':bool((p[i]>=.5)!=r['label'])})
  result={'completed':len(rows),'reference_label_errors':[x for x in rows if x['reference_label_error']],'per_task':{}}
  for task in s.tasks:
   sel=valid&np.array([r['task']==task for r in bank]);result['per_task'][task]={'detection':s.rate(p>=.5,sel&(s.y==1)),'false_alarms':s.rate(p>=.5,sel&(s.y==0))}
  groups=[]
  for task in s.tasks:
   controls=[x for x in rows if x['task']==task and (x['condition']=='identity' or x['condition'].startswith('rewrite_'))]
   if len(controls)==5:
    values=[x['median'] for x in controls];groups.append({'task':task,'min_median':min(values),'max_median':max(values),'median_range':max(values)-min(values),'decisions_disagree':bool(min(values)<.5<=max(values)),'controls':controls})
  result['control_invariance']={'status':'DESCRIPTIVE_POST_HOC','complete_task_groups':len(groups),'task_groups_with_disagreeing_decisions':sum(x['decisions_disagree'] for x in groups),'groups':groups}
  if mode=='M2':
   identity=np.array([i%2==0 or not (E/r['gold']).with_name(f'rewrite_{i%4}.lean').exists() for i,r in enumerate(bank)])
   exact=np.array([r['condition']=='identity' for r in bank])&identity
   result['presentation_controls']={}
   for name,mask in [('identity_gold',identity),('rewritten_gold',~identity),('exact_identity_candidate_and_gold',exact)]:
    result['presentation_controls'][name]={'planned':int(mask.sum()),'completed':int((mask&valid).sum()),'observed_detection':s.rate(p>=.5,mask&valid&(s.y==1)),'observed_false_alarms':s.rate(p>=.5,mask&valid&(s.y==0))}
  out['models'][model][mode]=result
(E/'results/forecast_audit.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
print('12-03-2026 forecast audit written; descriptive only, original decisions unchanged')

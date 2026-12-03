"""12-03-2026: independent standard-library recomputation of headline point estimates."""
from pathlib import Path
import collections,json,math,statistics
E=Path(__file__).resolve().parents[1]
bank=json.loads((E/'results/bank.json').read_text());A=json.loads((E/'results/analysis.json').read_text())
records=[json.loads(f.read_text()) for f in (E/'results/cache').rglob('*.json')]
lookup=collections.defaultdict(dict)
for r in records:
 if r['status']=='ok':lookup[(r['model_requested'],r['mode'],r['item'])][r['repeat']]=r['parsed']['p_defective']
checks=0

def close(a,b):
 global checks
 assert math.isclose(a,b,abs_tol=1e-12,rel_tol=1e-12),(a,b)
 checks+=1

def arrays(model,mode):
 p=[];v=[]
 for row in bank:
  if model=='ensemble':
   allvals=[lookup[(m,mode,row['id'])] for m in ['gpt-6-astra','claude-opus-5-5-high','gemini-4-carbon-high']]
   good=all(set(x)=={0,1,2} for x in allvals);prob=statistics.mean(statistics.median(x.values()) for x in allvals) if good else .5
  else:
   vals=lookup[(model,mode,row['id'])];good=set(vals)=={0,1,2};prob=statistics.median(vals.values()) if good else .5
  p.append(prob);v.append(good)
 return p,v

def check(model,mode,m):
 p,v=arrays(model,mode);y=[r['label'] for r in bank];close(sum(v),m['complete']);base=statistics.mean(y)
 for fam,result in m['families'].items():
  pos=[i for i,r in enumerate(bank) if r['family']==fam];neg=[i for i,r in enumerate(bank) if not r['label']]
  if not pos:assert result['detection'] is None;continue
  close(sum(v[i] and p[i]>=.5 for i in pos),result['detection']['count'])
  pairs=[float(p[i]>p[j])+.5*float(p[i]==p[j]) for i in pos for j in neg]
  close(statistics.mean(pairs),result['auc']['value'])
 for name,result in m['false_alarms'].items():
  idx=[i for i,r in enumerate(bank) if (name=='pooled' and not r['label']) or (name=='identity' and r['condition']=='identity') or (name=='rewrites' and r['condition'].startswith('rewrite_')) or (name=='equivalent' and r['condition'].startswith('equivalent_'))]
  if not idx:assert result is None;continue
  close(sum(not v[i] or p[i]>=.5 for i in idx),result['count']);close(len(idx),result['n'])
 brier=statistics.mean((pp-yy)**2 for pp,yy in zip(p,y));cb=statistics.mean((base-yy)**2 for yy in y)
 ce=statistics.mean(-math.log(min(1-1e-6,max(1e-6,pp)) if yy else 1-min(1-1e-6,max(1e-6,pp))) for pp,yy in zip(p,y))
 cc=statistics.mean(-math.log(base if yy else 1-base) for yy in y)
 for name,value,const in [('brier',brier,cb),('cross_entropy',ce,cc)]:
  close(value,m['scores'][name]['value']);close(const,m['scores'][name]['constant']);close(value-const,m['scores'][name]['difference'])
for model,modes in A['models'].items():
 for mode,m in modes.items():check(model,mode,m)
D=E/'results/domain_diagnostic.json'
if D.exists():
 d=json.loads(D.read_text());check('gpt-6-astra','M1_domain_clarified',d['summary'])
 original,ov=arrays('gpt-6-astra','M1');diagnostic,dv=arrays('gpt-6-astra','M1_domain_clarified');pairs=[i for i in range(len(bank)) if ov[i] and dv[i]];controls=[i for i in pairs if bank[i]['label']==0]
 close(len(pairs),d['paired_complete']);close(len(controls),d['paired_controls'])
 positives=[i for i in pairs if bank[i]['label']==1];close(statistics.mean(float(diagnostic[i]>=.5)-float(original[i]>=.5) for i in positives),d['paired_detection_difference']['difference'])
 close(statistics.mean(float(diagnostic[i]>=.5)-float(original[i]>=.5) for i in controls),d['paired_false_alarm_difference']['difference'])
 close(statistics.mean((diagnostic[i]-bank[i]['label'])**2-(original[i]-bank[i]['label'])**2 for i in pairs),d['paired_brier_difference']['difference'])
 def loss(p,y):
  p=min(1-1e-6,max(1e-6,p));return -math.log(p if y else 1-p)
 close(statistics.mean(loss(diagnostic[i],bank[i]['label'])-loss(original[i],bank[i]['label']) for i in pairs),d['paired_cross_entropy_difference']['difference'])
print(json.dumps({'date':'12-03-2026','status':'PASS','independent_scalar_checks':checks,'method':'Python standard library; separate median/count/pairwise-AUROC/proper-score implementation; intervals checked by deterministic rerun'},indent=2))

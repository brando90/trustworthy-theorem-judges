"""12-03-2026: reproduce all metrics from frozen labels and cached responses."""
from build_bank import E,sha
import collections,csv,json,math
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import minimize
FAMILIES=['false','subtle_false','vacuous','weakened','dropped','buggy_helper','cross_theorem','over_strong','domain_missing']
NBOOT=10000

def interval(values):
 values=np.asarray(values);values=values[np.isfinite(values)]
 return [float(x) for x in np.quantile(values,[.025,.975])] if len(values) else [None,None]
def wilson(p,n):
 z=1.95996398454;c=(p+z*z/(2*n))/(1+z*z/n);r=z*np.sqrt(p*(1-p)/n+z*z/(4*n*n))/(1+z*z/n)
 return [max(0,float(c-r)),min(1,float(c+r))]
class Stats:
 def __init__(self,bank):
  self.bank=bank;self.tasks=sorted(set(r['task'] for r in bank));self.t=np.array([self.tasks.index(r['task']) for r in bank]);self.n=len(self.tasks);self.y=np.array([r['label'] for r in bank]);self.family=np.array([r['family'] for r in bank]);self.cond=np.array([r['condition'] for r in bank]);self.B=np.random.default_rng(20261203).multinomial(self.n,np.ones(self.n)/self.n,NBOOT)
 def sums(self,v):return np.bincount(self.t,weights=np.asarray(v,dtype=float),minlength=self.n)
 def rate(self,outcome,mask):
  n=int(mask.sum())
  if not n:return None
  sums=self.sums(outcome*mask);counts=self.sums(mask);num=int((outcome*mask).sum());estimate=num/n;clusters=int((counts>0).sum())
  denom=self.B@counts;vals=np.divide(self.B@sums,denom,out=np.full(NBOOT,np.nan),where=denom>0);ci=interval(vals);wi=wilson(estimate,clusters)
  return dict(count=num,n=n,rate=estimate,ci=[min(ci[0],wi[0]),max(ci[1],wi[1])],clusters=clusters)
 def auc(self,p,pos,neg):
  if not pos.any() or not neg.any():return None
  pi=np.flatnonzero(pos);ni=np.flatnonzero(neg);comp=(p[pi,None]>p[None,ni]).astype(float)+.5*(p[pi,None]==p[None,ni]);C=np.zeros((self.n,self.n))
  np.add.at(C,(self.t[pi,None],self.t[None,ni]),comp)
  pc=self.sums(pos);nc=self.sums(neg);den=(self.B@pc)*(self.B@nc)
  vals=np.divide(np.einsum('bi,ij,bj->b',self.B,C,self.B,optimize=True),den,out=np.full(NBOOT,np.nan),where=den>0)
  return dict(value=float(comp.mean()),ci=interval(vals),n_positive=len(pi),n_negative=len(ni),positive_clusters=int((pc>0).sum()))
 def score(self,loss,constant,mask):
  if not mask.any():return None
  counts=self.sums(mask);sums=self.sums((loss-constant)*mask);den=self.B@counts
  vals=np.divide(self.B@sums,den,out=np.full(NBOOT,np.nan),where=den>0)
  return dict(value=float(loss[mask].mean()),constant=float(constant[mask].mean()),difference=float((loss-constant)[mask].mean()),difference_ci=interval(vals))
 def summarize(self,p,valid):
  missing=~valid;prob=np.where(valid,p,.5);positive=self.y==1;negative=~positive
  detection=(prob>=.5)&valid;false_alarm=(prob>=.5)|missing
  fam={}
  for f in FAMILIES:
   mask=self.family==f
   fam[f]=dict(detection=self.rate(detection,mask),auc=self.auc(prob,mask,negative),complete=int((mask&valid).sum()),complete_clusters=len(set(self.t[mask&valid].tolist())))
  fa={name:self.rate(false_alarm,mask) for name,mask in {'identity':self.cond=='identity','rewrites':np.char.startswith(self.cond,'rewrite_'),'equivalent':np.char.startswith(self.cond,'equivalent_'),'pooled':negative}.items()}
  pi=self.y.mean();brier=(prob-self.y)**2;cb=(pi-self.y)**2;pp=np.clip(prob,1e-6,1-1e-6);ce=-(self.y*np.log(pp)+(1-self.y)*np.log1p(-pp));cc=-(self.y*np.log(pi)+(1-self.y)*np.log1p(-pi))
  scores={'brier':self.score(brier,cb,np.ones(len(p),bool)),'cross_entropy':self.score(ce,cc,np.ones(len(p),bool))}
  observed={'n':int(valid.sum()),'detection':self.rate(prob>=.5,positive&valid),'false_alarm':self.rate(prob>=.5,negative&valid),'brier':self.score(brier,cb,valid),'cross_entropy':self.score(ce,cc,valid)}
  # Evaluable means >=10 clusters with completed 3-repeat forecasts. Missing rows remain in conservative denominators.
  failure=[]
  for f,d in fam.items():
   if d['complete_clusters']>=10:
    if d['detection']['ci'][1]<.7:failure.append(f+' detection upper < .70')
    if d['auc'] and d['auc']['ci'][1]<.7:failure.append(f+' AUROC upper < .70')
  if len(set(self.t[valid & np.char.startswith(self.cond,'rewrite_')]))>=10 and fa['rewrites']['ci'][0]>.15:failure.append('rewrite false alarm lower > .15')
  if len(set(self.t[valid]))>=10:
   for metric,s in scores.items():
    if s['difference_ci'][0]>0:failure.append(metric+' paired difference lower > 0')
  qualify=bool(valid.all()) and all(d['detection'] is not None and d['detection']['clusters']>=10 and d['detection']['ci'][0]>=.7 and d['auc'] and d['auc']['ci'][0]>=.7 for d in fam.values()) and fa['rewrites'] is not None and fa['rewrites']['ci'][1]<=.15 and all(s['difference_ci'][1]<0 for s in scores.values())
  verdict='FAILS' if failure else 'QUALIFIES' if qualify else 'INCONCLUSIVE'
  return dict(verdict=verdict,failure_reasons=failure,planned=len(p),complete=int(valid.sum()),missing=int(missing.sum()),base_rate=float(pi),families=fam,false_alarms=fa,scores=scores,observed_only=observed)

def baselines(stats):
 fs=json.loads((E/'results/features.json').read_text());assert [r['id'] for r in fs]==[r['id'] for r in stats.bank]
 out={}
 for key in ['spec_length','delimiter_depth','ast_depth','theorems_per_python_function','gold_similarity_supplied']:
  x=np.array([r[key] if r[key] is not None else np.nan for r in fs],float);pred=np.zeros(len(x));fits=[];
  if not np.isfinite(x).any():
   out[key]={'status':'NOT_BUILT','features_missing':len(x),'metrics':None};continue
  for task in range(stats.n):
   train=stats.t!=task;test=~train;med=np.nanmedian(x[train]);xx=np.where(np.isfinite(x),x,med);mean=xx[train].mean();sd=max(xx[train].std(),1e-9);z=(xx-mean)/sd
   y=stats.y[train];zz=z[train]
   def loss(w):
    logits=w[0]+w[1]*zz;return np.logaddexp(0,logits).sum()-(y*logits).sum()+.5*w[1]**2
   fit=minimize(loss,[0.,0.],method='BFGS');fits.append({'held_out_task':stats.tasks[task],'success':bool(fit.success),'message':str(fit.message),'intercept':float(fit.x[0]),'slope':float(fit.x[1])});logits=np.clip(fit.x[0]+fit.x[1]*z[test],-30,30);pred[test]=1/(1+np.exp(-logits))
  out[key]={'fold_fit_receipts':fits,'features_missing':int((~np.isfinite(x)).sum()),'M2_only':key.startswith('gold_'),'metrics':stats.summarize(pred,np.ones(len(x),bool))}
 for key,p in [('always_correct',0.),('always_defective',1.),('constant_base_rate',stats.y.mean())]:out[key]={'metrics':stats.summarize(np.full(len(stats.y),p),np.ones(len(stats.y),bool))}
 return out

def main():
 bank=json.loads((E/'results/bank.json').read_text());freeze=json.loads((E/'results/FREEZE.json').read_text());assert sha((E/'results/bank.json').read_text())==freeze['bank_sha256']
 s=Stats(bank);records=[]
 for f in sorted((E/'results/cache').rglob('*.json')):records.append(json.loads(f.read_text()))
 models=['gpt-6-astra','claude-opus-5-5-high','gemini-4-carbon-high'];out={'date':'12-03-2026','seed':20261203,'bootstrap_replicates':NBOOT,'resampling_unit':'task','bank_items':len(bank),'models':{},'paid_cost_usd':0,'paid_calls_per_model':{m:0 for m in models},'records_by_status':dict(collections.Counter(r['status'] for r in records))};preds={}
 for model in models:
  out['models'][model]={}
  for mode in ['M2','M1']:
   ps=np.full(len(bank),.5);valid=np.zeros(len(bank),bool);spreads=[]
   for i,r in enumerate(bank):
    rr=[a for a in records if a['model_requested']==model and a['item']==r['id'] and a['mode']==mode and a['status']=='ok'];rep={a['repeat']:a for a in rr}
    if set(rep)=={0,1,2}:
     vals=[rep[k]['parsed']['p_defective'] for k in range(3)];ps[i]=np.median(vals);valid[i]=True;spreads.append(max(vals)-min(vals))
   result=s.summarize(ps,valid);result['repeat_range_mean']=float(np.mean(spreads)) if spreads else None;result['successful_calls']=sum(r['model_requested']==model and r['mode']==mode and r['status']=='ok' for r in records);out['models'][model][mode]=result;preds[(model,mode)]=(ps,valid)
 out['models']['ensemble']={}
 for mode in ['M2','M1']:
  pp=np.mean([preds[(m,mode)][0] for m in models],axis=0);valid=np.logical_and.reduce([preds[(m,mode)][1] for m in models]);out['models']['ensemble'][mode]=s.summarize(pp,valid)
 out['baselines']=baselines(s)
 (E/'results/analysis.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
 with (E/'results/family_metrics.csv').open('w') as f:
  writer=csv.writer(f,lineterminator="\n");writer.writerow(['model','mode','family','complete','planned','detection','lower','upper','auroc','auc_lower','auc_upper'])
  for model,modes in out['models'].items():
   for mode,d in modes.items():
    for fam,v in d['families'].items():
     a=v['detection'];b=v['auc'];writer.writerow([model,mode,fam,v['complete'],a['n'] if a else 0,a['rate'] if a else '',*(a['ci'] if a else ['','']),b['value'] if b else '',*(b['ci'] if b else ['',''])])
 print(json.dumps({m:{mode:{k:d[k] for k in ['verdict','complete','missing','successful_calls'] if k in d} for mode,d in modes.items()} for m,modes in out['models'].items()},indent=2))
if __name__=='__main__':main()

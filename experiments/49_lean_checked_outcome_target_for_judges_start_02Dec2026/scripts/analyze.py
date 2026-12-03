"""12-02-2026: independent proper scores and paired task-bootstrap evaluation."""
import argparse, json
import numpy as np
from scipy.optimize import minimize
from scipy.special import expit
from scipy.stats import rankdata
from common import EXP, SEED, dump
B=10000
EPS=1e-6

def probs(p):
    p=np.asarray(p,float); assert np.all(np.isfinite(p)) and np.min(p)>=0
    assert np.max(np.abs(p.sum(-1)-1))<1e-5
    return p/p.sum(-1,keepdims=True)
def human_losses(p,q):
    p=probs(p);q=probs(q)
    pc=p.cumsum(-1)[:,:-1];qc=q.cumsum(-1)[:,:-1]
    return np.stack(((qc*qc-2*qc*pc+pc).mean(-1),-(p*np.log(np.clip(q,EPS,1))).sum(-1),.5*np.abs(p-q).sum(-1)),axis=-1)
def binary_losses(y,q):
    q=np.asarray(q,float);qc=np.clip(q,EPS,1-EPS);y=np.asarray(y,float)
    return np.stack(((q-y)**2,-y*np.log(qc)-(1-y)*np.log1p(-qc),np.abs(q-y)),axis=-1)
def logistic(x,y,allx):
    if len(np.unique(y))<2:return np.full(len(allx),(sum(y)+.5)/(len(y)+1))
    X=np.column_stack((np.ones(len(x)),x))
    def fun(b):
        z=X@b
        return np.mean(np.logaddexp(0,z)-y*z)+.005*b[1]**2,X.T@(expit(z)-y)/len(y)+np.array([0,.01*b[1]])
    fit=minimize(fun,np.zeros(2),jac=True,method='BFGS',options={'gtol':1e-9})
    assert np.linalg.norm(fun(fit.x)[1])<1e-6,(fit.message,fit.x)
    return expit(fit.x[0]+fit.x[1]*allx)
def conditional_forecast(x,p,tr):
    marginal=p[tr].mean(0);q=np.empty_like(p)
    for c in np.unique(x):
        mask=tr & (x==c)
        q[x==c]=marginal if sum(mask) in (0,sum(tr)) else (p[mask].sum(0)+marginal)/(sum(mask)+1)
    return q

def interval(point,boots):
    b=np.asarray(boots);good=b[np.isfinite(b)]
    return dict(value=float(point) if np.isfinite(point) else None,lo=float(np.quantile(good,.025)) if len(good) else None,hi=float(np.quantile(good,.975)) if len(good) else None,finite=int(len(good)),draws=B)
def corr(x,y):
    x=np.asarray(x,float);y=np.asarray(y,float); varying=(np.ptp(x,axis=-1)>1e-14)&(np.ptp(y,axis=-1)>1e-14);x=x-x.mean(-1,keepdims=True);y=y-y.mean(-1,keepdims=True)
    den=np.sqrt((x*x).sum(-1)*(y*y).sum(-1))
    return np.divide((x*y).sum(-1),den,out=np.full(den.shape,np.nan),where=(den>1e-15)&varying)
def tau(x,y):
    a,b=np.triu_indices(x.shape[-1],1);sx=np.sign(x[...,a]-x[...,b]);sy=np.sign(y[...,a]-y[...,b]);den=np.sqrt((sx*sx).sum(-1)*(sy*sy).sum(-1))
    return np.divide((sx*sy).sum(-1),den,out=np.full(den.shape,np.nan),where=den>0)
def auc(y,q):
    n1=y.sum(-1);n0=y.shape[-1]-n1;r=rankdata(q,axis=-1);numer=(r*y).sum(-1)-n1*(n1+1)/2
    return np.divide(numer,n1*n0,out=np.full(np.shape(n1),np.nan),where=(n1*n0)>0)
def boot_weights(tasks):
    ts=sorted(set(tasks));groups=[np.flatnonzero(tasks==t) for t in ts]
    draws=np.random.default_rng(SEED).integers(0,len(ts),(B,len(ts)))
    counts=np.stack([(draws==i).sum(1) for i in range(len(ts))],axis=1)
    return np.stack([counts[:,ts.index(t)] for t in tasks],axis=1).astype(float)
def weighted_corr(x,y,w):
    z=w.sum(1);mx=(w*x).sum(1)/z;my=(w*y).sum(1)/z
    a=x-mx[:,None];b=y-my[:,None];den=np.sqrt((w*a*a).sum(1)*(w*b*b).sum(1))
    return np.divide((w*a*b).sum(1),den,out=np.full(len(w),np.nan),where=(den>1e-15)&((np.nanmax(np.where(w>0,x,np.nan),axis=1)-np.nanmin(np.where(w>0,x,np.nan),axis=1))>1e-14)&((np.nanmax(np.where(w>0,y,np.nan),axis=1)-np.nanmin(np.where(w>0,y,np.nan),axis=1))>1e-14))
def weighted_ranks(x,w):
    # Average ranks of literal repeated observations, including task multiplicities.
    ranks=np.empty_like(w);cum=np.zeros(len(w))
    for v in np.unique(x):
        mask=x==v;mass=w[:,mask].sum(1)
        ranks[:,mask]=(cum+(mass+1)/2)[:,None];cum+=mass
    return ranks
def summarize(losses,scalar,target,w,binary=False):
    ans={};z=w.sum(1)
    for name,L in losses.items():
        d={m:interval(L[:,j].mean(),w@L[:,j]/z) for j,m in enumerate(['RPS','CE','TVD'])}
        d['vs_CONST']={m:interval((L-losses['CONST'])[:,j].mean(),w@(L-losses['CONST'])[:,j]/z) for j,m in enumerate(['RPS','CE','TVD'])}
        x=scalar[name]
        d['Pearson']=interval(corr(x,target),weighted_corr(x,target,w))
        d['Spearman']=interval(corr(rankdata(x),rankdata(target)),weighted_corr(weighted_ranks(x,w),weighted_ranks(target,w),w))
        if binary:
            n1=w@target;n0=z-n1;num=(w*weighted_ranks(x,w)*target).sum(1)-n1*(n1+1)/2
            ab=np.divide(num,n1*n0,out=np.full(len(w),np.nan),where=n1*n0>0)
            d['AUROC']=interval(auc(target,x),ab)
        d['bias']=interval(np.mean(x-target),w@(x-target)/z)
        d['mean_forecast']=float(np.mean(x));d['mean_target']=float(np.mean(target));ans[name]=d
    return ans

def verdict(delta):
    if delta['hi'] is None:return 'INCONCLUSIVE'
    if delta['hi']<0:return 'SUPPORTED'
    if delta['lo']>0:return 'REFUTED'
    return 'NOT SUPPORTED'

def main(out):
    inputs=json.loads((EXP/'results/inputs.json').read_text());raw=json.loads((EXP/'results/lean_outcomes.json').read_text())['items']
    by={r['item']:r for r in raw};items=inputs['items'];assert len(items)==len(by)==100
    missing=[r['item'] for r in items if by[r['item']]['clean_y'] is None]
    planned_items=items
    items=[r for r in items if r['item'] not in missing]
    tasks=np.array([r['task'] for r in items]);split=np.array([r['split'] for r in items]);tr=split=='train';va=split=='val';te=split=='test'
    p=probs([np.array(r['counts'])/sum(r['counts']) for r in items]);y=np.array([by[r['item']]['clean_y'] for r in items],float)
    ratios=np.array([r['thm_ratio'] for r in items]);judges=sorted(inputs['forecasts']);grid=np.arange(6)
    q={j:probs([inputs['forecasts'][j][r['item']] for r in items]) for j in judges}
    q['CONST']=np.tile(p[tr].mean(0),(len(items),1))
    q['Lean_clean_conditional']=conditional_forecast(y,p,tr)
    q['theorem_ratio']=conditional_forecast((ratios>=1).astype(int),p,tr)
    shuffled=np.random.default_rng(SEED).permutation(y)
    q['shuffled_Lean_control']=conditional_forecast(shuffled,p,tr)
    human={j:human_losses(p,v) for j,v in q.items()}
    bq={j:logistic(q[j][tr]@grid/5,y[tr],q[j]@grid/5) for j in judges}
    bq['CONST']=np.full(len(items),(sum(y[tr])+.5)/(sum(tr)+1))
    bq['theorem_ratio']=logistic(ratios[tr],y[tr],ratios)
    bq['shuffled_Lean_control']=logistic(shuffled[tr],y[tr],shuffled)
    binary={j:binary_losses(y,v) for j,v in bq.items()}
    selected=min(judges,key=lambda j:(binary[j][va,0].mean(),j))
    ix=boot_weights(tasks[te])
    ht=summarize({j:L[te] for j,L in human.items()},{j:v[te]@grid for j,v in q.items()},p[te]@grid,ix)
    bt=summarize({j:L[te] for j,L in binary.items()},{j:v[te] for j,v in bq.items()},y[te],ix,True)
    human_means=np.array([human[j][te,0].mean() for j in judges]);binary_means=np.array([binary[j][te,0].mean() for j in judges])
    hb=np.stack([ix@human[j][te,0]/ix.sum(1) for j in judges],axis=1);bb=np.stack([ix@binary[j][te,0]/ix.sum(1) for j in judges],axis=1)
    t=interval(tau(human_means,binary_means),tau(hb,bb))
    g0=verdict(ht['Lean_clean_conditional']['vs_CONST']['RPS'])
    if g0=='SUPPORTED' and any(ht['Lean_clean_conditional']['vs_CONST'][m]['value']>0 for m in ['CE','TVD']):g0='NOT SUPPORTED'
    if len(judges)<3 or t['finite']<.9*B:h1='INCONCLUSIVE'
    elif t['value']>=.5 and t['lo']>0:h1='SUPPORTED'
    elif t['hi']<0:h1='REFUTED'
    else:h1='NOT SUPPORTED'
    summary=dict(date='12-02-2026',seed=SEED,draws=B,bootstrap='paired whole tasks; fixed training fits/validation selection',p_value='n/a',G0=g0,H1_operational=h1,H2_operational=verdict(bt[selected]['vs_CONST']['RPS']),H1_semantic='INCONCLUSIVE',H2_semantic='INCONCLUSIVE',semantic_reason='No hash-matched, non-degenerate semantic truth panel with human ratings located.',selected_frontier=selected,kendall_tau=t,human_test=ht,binary_test=bt,selection_validation_RPS={j:float(binary[j][va,0].mean()) for j in judges},counts={s:dict(tasks=len(set(tasks[split==s])),files=int(sum(split==s)),ratings=sum(r['n_ratings'] for r in items if r['split']==s),clean_positive=int(sum(y[split==s])),compiler_positive=sum(by[r['item']]['compile_y'] for r in items if r['split']==s)) for s in ['train','val','test']},all_clean_positive=int(sum(y)),all_compiler_positive=sum(r['compile_y'] or 0 for r in raw),missing_outcomes=missing,planned_files=len(planned_items),analyzed_files=len(items),cost=dict(model_calls=0,input_tokens=0,output_tokens=0,usd=0),controls=dict(binary_oracle_RPS=float(np.mean((y-y)**2)),binary_oracle_TVD=0.0,shuffled_target_seed=SEED),limitations=['Compilation is not semantic coverage.','Previously exposed human labels; diagnostic replication.','H3 demos used historical split; not newly disjoint from 69C test.','H4 Opus historical harness mixture retained.','Confidence intervals condition on training fits and selected judge.'])
    dump(out/'summary.json',summary)
    dump(out/'predictions.json',dict(date='12-02-2026',items=[dict(item=r['item'],task=r['task'],split=r['split'],clean_y=int(y[i]),human_probs=p[i].tolist(),human_forecasts={j:v[i].tolist() for j,v in q.items()},binary_forecasts={j:float(v[i]) for j,v in bq.items()}) for i,r in enumerate(items)]))
    print(json.dumps({k:summary[k] for k in ['G0','H1_operational','H2_operational','selected_frontier','kendall_tau','counts','all_clean_positive','all_compiler_positive']},indent=2))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=__import__('pathlib').Path,default=EXP/'results');main(ap.parse_args().out)

"""12-02-2026: explicitly post-hoc ordinary-compilation diagnostic; primary verdicts unchanged."""
from analyze import *

def main():
    source=json.loads((EXP/'results/inputs.json').read_text()); raw=json.loads((EXP/'results/lean_outcomes.json').read_text())['items']; by={r['item']:r for r in raw}
    items=[r for r in source['items'] if by[r['item']]['compile_y'] is not None]
    p=probs([np.array(r['counts'])/sum(r['counts']) for r in items]);y=np.array([by[r['item']]['compile_y'] for r in items],float)
    tasks=np.array([r['task'] for r in items]);splits=np.array([r['split'] for r in items]);tr=splits=='train';va=splits=='val';te=splits=='test';w=boot_weights(tasks[te]);grid=np.arange(6);js=sorted(source['forecasts'])
    q={j:probs([source['forecasts'][j][r['item']] for r in items]) for j in js}
    q['CONST']=np.tile(p[tr].mean(0),(len(items),1));q['ordinary_compile_conditional']=conditional_forecast(y,p,tr)
    ratio=np.array([r['thm_ratio'] for r in items]);q['theorem_ratio']=conditional_forecast((ratio>=1).astype(int),p,tr)
    hl={j:human_losses(p,a) for j,a in q.items()};bq={j:logistic(q[j][tr]@grid/5,y[tr],q[j]@grid/5) for j in js}
    bq['CONST']=np.full(len(items),(sum(y[tr])+.5)/(sum(tr)+1));bq['theorem_ratio']=logistic(ratio[tr],y[tr],ratio)
    bl={j:binary_losses(y,a) for j,a in bq.items()};sel=min(js,key=lambda j:(bl[j][va,0].mean(),j))
    ht=summarize({j:a[te] for j,a in hl.items()},{j:a[te]@grid for j,a in q.items()},p[te]@grid,w)
    bt=summarize({j:a[te] for j,a in bl.items()},{j:a[te] for j,a in bq.items()},y[te],w,True)
    hs=np.array([hl[j][te,0].mean() for j in js]);bs=np.array([bl[j][te,0].mean() for j in js])
    hb=np.stack([w@hl[j][te,0]/w.sum(1) for j in js],axis=1);bb=np.stack([w@bl[j][te,0]/w.sum(1) for j in js],axis=1)
    out=dict(date='12-02-2026',status='POST_HOC_EXPLORATORY_NOT_A_NEW_CONFIRMATORY_TEST',target='ordinary_compile_y',human_test=ht,binary_test=bt,selected_frontier=sel,kendall_tau=interval(tau(hs,bs),tau(hb,bb)),primary_verdicts_changed=False,new_calls_authorized_by_this_analysis=False,draws=B,seed=SEED)
    dump(EXP/'results/plain_compile_exploratory.json',out)
    print(json.dumps(dict(human_delta=ht['ordinary_compile_conditional']['vs_CONST'],selected=sel,binary_delta=bt[sel]['vs_CONST'],tau=out['kendall_tau']),indent=2))
if __name__=='__main__':main()

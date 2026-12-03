"""12-02-2026: freeze public, aggregate inputs and hash-bind native packet candidates."""
import csv, json, subprocess
from collections import Counter
from common import *

def main():
    hist=next((CJ/'experiments').glob('72*/results/ratings_item_hist_N_live.csv'))
    rows=list(csv.DictReader(hist.open())); assert len(rows)==100
    commitment=ROOT/'research_artifacts/09_human_rating_collection/preparation_11-09-2026/full_team_11-14-2026/COHORT_100_NATIVE_COMMITMENT.json'
    pins=json.loads(commitment.read_text())['candidate_sha256_by_item']
    tasks=sorted({r['task'] for r in rows},key=lambda t:hashlib.sha256(('exp69c|'+t).encode()).hexdigest())
    split={t:('train' if i<10 else 'val' if i<15 else 'test') for i,t in enumerate(tasks)}
    items=[]
    for r in rows:
        p=PACKET/r['candidate_file']; g=PACKET/r['task']/'gold_lean/reference.lean'
        assert sha(p)==pins[r['item_id']], r['item_id']
        assert r['split'] in (split[r['task']], 'validation' if split[r['task']]=='val' else '')
        items.append(dict(item=r['item_id'],task=r['task'],split=split[r['task']],path=str(p.relative_to(ROOT)),sha256=sha(p),gold_sha256=sha(g),counts=[int(r[f'c{k}']) for k in range(6)],n_ratings=int(r['n_ratings']),thm_ratio=min(1,thms(p.read_text())/max(1,thms(g.read_text())))))
    assert sum(r['n_ratings'] for r in items)==316
    forecasts={}; provenance=[]
    def record(p): provenance.append(dict(path=str(p),sha256=sha(p)))
    record(hist);record(commitment)
    h2=next((ROOT/'experiments').glob('28*/data_11-26-2026/judge_scores_h2_11-26-2026.csv'));record(h2)
    rr=list(csv.DictReader(h2.open()))
    for name in ['H2_astra','H2_opus']:
        pred={}
        for it in items:
            z=[int(float(r['score_0to5'])) for r in rr if r['item']==it['item'] and r['judge']==name]
            assert len(z)==3,(name,it['item'],len(z))
            pred[it['item']]=[(z.count(k)+.5)/6 for k in range(6)]
        forecasts[name]=pred
    forecasts['H3_astra_native_probs']={}
    for p in sorted((ROOT/'experiments').glob('27*/results/h3_features_*_11-24-2026.csv')):
        record(p)
        for r in csv.DictReader(p.open()):
            if r['item'].startswith('native-heavy'): forecasts['H3_astra_native_probs'][r['item']]=[float(r[f'p{k}']) for k in range(6)]
    for name in ['h4_codex_astra','h4_agy_opus','h4_agy_argon']:
        p=next((ROOT/'experiments').glob(f'28*/results/{name}_11-26-2026.jsonl'));record(p)
        forecasts[name]={r['id']:r['parsed']['probs'] for r in map(json.loads,p.read_text().splitlines()) if r.get('status')=='ok' and r['id'].startswith('native-heavy')}
    coverage={name:sum(it['item'] in d for it in items) for name,d in forecasts.items()}
    assert all(n==100 for n in coverage.values()),coverage
    for name,d in forecasts.items():
        for p in d.values(): assert len(p)==6 and min(p)>=0 and abs(sum(p)-1)<1e-5
    source=ROOT/'research_artifacts/prover_target/source/experiments'
    old=next(source.glob('145*/results/per_run.csv'));record(old)
    historical=list(csv.DictReader(old.open()))
    inventory=dict(date='12-02-2026',rated_tasks=len(tasks),rated_files=len(items),ratings=sum(r['n_ratings'] for r in items),forecasts=coverage,historical_tiny256_rows=len(historical),historical_tiny256_tasks=len({r['task'] for r in historical}),historical_target='counted_all5: operational only; exact proposition binding not established',exp44_present_at_start=False,verified_semantic_join_to_native_packet='not yet located',visible_tests_baseline='not located for native packet; theorem-count ratio used instead',sources=provenance)
    dump(EXP/'results/inputs.json',dict(date='12-02-2026',items=items,forecasts=forecasts))
    dump(EXP/'results/inventory.json',inventory)
    print(json.dumps({k:v for k,v in inventory.items() if k!='sources'},indent=2))
if __name__=='__main__': main()

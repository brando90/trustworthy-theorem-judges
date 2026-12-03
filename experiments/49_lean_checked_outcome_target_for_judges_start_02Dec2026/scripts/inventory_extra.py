"""12-02-2026: provenance-only natural truth inventory and 40-task compile extension."""
import subprocess,json,csv,io
from common import *
CURRENT='3f62146ef7dbbec57afcee8307fe7a51b6ce2e36'
P171='experiments/171_fsc_prover_trustworthiness_pd_pf_controls_tiny256_11-11-2026/'
records=[]
def read(rev,path):
    b=subprocess.check_output(['git','-C',str(VB),'show',f'{rev}:{path}'])
    records.append(dict(revision=rev,path=path,sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)))
    return b

def main():
    native=json.loads((EXP/'results/inputs.json').read_text())['items'];byid={r['item']:r for r in native};hashes={r['sha256'] for r in native}
    cp=ROOT/'research_artifacts/09_human_rating_collection/preparation_11-09-2026/native_harness_packet_11-11-2026/finalization/RATABLE_COHORT.json'
    cohort=json.loads(cp.read_text());mapping={}
    for r in cohort['artifacts']:
        if r['item_id'] in byid:mapping[byid[r['item_id']]['task']]=r['task_id']
    assert len(mapping)==25,(len(mapping),mapping)
    rated={v.lower() for v in mapping.values()}
    oldp='experiments/145_entailment_vacuity_axiom_check_tiny256_11-01-2026/results/per_run.csv'
    old=list(csv.DictReader(io.StringIO(read(REV,oldp).decode())))
    truth=json.loads(read(CURRENT,P171+'results/continuation_11-14-2026/review/stage3_evidence/truth_ledger_bound.json'))
    prep=json.loads(read(CURRENT,P171+'results/continuation_11-14-2026/preparation_v8/run2/preparation_ledger.json'))['rows']
    prep={r['module']:r for r in prep}
    accepted=[r for r in truth['rows'] if r['truth_two_family_accepted']=='T1']
    joined=[r for r in accepted if prep[r['module']]['solver_sha256'] in hashes]
    semantic=[dict(module=r['module'],task=r['task'],solver=r['solver'],truth=r['truth_two_family_accepted'],candidate_sha256=prep[r['module']]['solver_sha256'],gold_sha256=prep[r['module']]['gold_sha256'],uses_private_declarations=r['uses_private_declarations'],overlaps_rated_task=r['task'].lower() in rated,exact_candidate_match=prep[r['module']]['solver_sha256'] in hashes,certificate=r['certificate']) for r in accepted]
    # Verify source candidate hashes for all accepted truth pairs, without trusting names.
    for r in accepted:
        pr=prep[r['module']];b=read(pr['frozen_input_commit'],pr['solver_path']);assert hashlib.sha256(b).hexdigest()==pr['solver_sha256']
    available=sorted({r['task'] for r in old if r['task'].lower() not in rated},key=lambda t:hashlib.sha256(('ttj49|'+t).encode()).hexdigest())
    runtime=EXP.parents[2]/'runtime_49_extra';runtime.mkdir(exist_ok=True)
    items=[];missing=[]
    for task in available[:40]:
        path=f'experiments/138_tiny256_dt_10-31-2026/cells/astra/{task}/solver.lean'
        try:b=read(REV,path)
        except subprocess.CalledProcessError:missing.append(task);continue
        p=runtime/f'extra_{len(items):03}.lean';p.write_bytes(b)
        items.append(dict(item=f'extra_{len(items):03}',task=task,check_path=str(p),source_revision=REV,source_path=path,sha256=hashlib.sha256(b).hexdigest(),solver='astra',target='clean_compilation_only',split='extension_inventory'))
    dump(EXP/'results/extra_manifest.json',dict(date='12-02-2026',items=items))
    out=dict(date='12-02-2026',public_release='historical VeriBench Tiny256 subset, public veribench@1.3 universe; native packet dated 11-17-2026',source_revision=CURRENT,rated_task_mapping=mapping,historical_rows=len(old),historical_tasks=len({r['task'] for r in old}),historical_tasks_outside_rated=len(available),historical_files_outside_rated=sum(r['task'].lower() not in rated for r in old),accepted_semantic_pairs=len(accepted),accepted_semantic_tasks=len({r['task'] for r in accepted}),accepted_semantic_tasks_outside_rated=len({r['task'] for r in accepted if r['task'].lower() not in rated}),accepted_semantic_pairs_outside_rated=sum(r['task'].lower() not in rated for r in accepted),accepted_semantic_exact_native_matches=len(joined),semantic_negative_pairs=0,semantic_rows=semantic,source_claim='Kernel-checked and two-family-accepted per saved receipts; Lean replay not rerun by experiment 49; declared adapter/private-scope restrictions retained.',compiled_extension_planned=len(items),missing_extension_sources=missing,source_records=records)
    corepath=ROOT/'research_artifacts/phase0_transfer/core614_rows.json'
    core=json.loads(corepath.read_text())
    controlpath=next((ROOT/'experiments/archive').glob('08*/labels.json'))
    controls=json.loads(controlpath.read_text())
    out['core614_historical']=dict(files=len(core),tasks=len({r['task'] for r in core}),files_outside_rated=sum(r['task'].lower() not in rated for r in core),tasks_outside_rated=len({r['task'] for r in core if r['task'].lower() not in rated}),overlap_tiny256_tasks=len({r['task'] for r in core}&{r['task'] for r in old}),source_sha256=sha(corepath),path=str(corepath.relative_to(ROOT)),status='Historical acceptance, not trusted semantic truth; no rescore here')
    out['constructed_exp08']=dict(files=len(controls),families=len({r['family'] for r in controls}),eligible=sum(r['status']=='eligible' for r in controls),positive=sum(r['status']=='eligible' and r['label']==1 for r in controls),negative=sum(r['status']=='eligible' and r['label']==0 for r in controls),source_sha256=sha(controlpath),path=str(controlpath.relative_to(ROOT)),status='Constructed controls, not natural VeriBench task/agent pairs; not counted as additional natural tasks')
    dump(EXP/'results/extended_inventory.json',out)
    print(json.dumps({k:v for k,v in out.items() if k not in ['semantic_rows','source_records','rated_task_mapping']},indent=2))
if __name__=='__main__':main()

"""12-02-2026: bounded read-only Lean checking, 4 CPU workers, no model call."""
import os, subprocess, time, concurrent.futures, datetime, argparse
from common import *
DEADLINE=datetime.datetime(2026,12,3,14,9,tzinfo=datetime.timezone.utc).timestamp()

def check(row, lean_env):
    p=Path(row['check_path']) if 'check_path' in row else ROOT/row['path']
    assert sha(p)==row['sha256']
    logbase=EXP.parents[2]/'runtime_49_extra_logs' if row['item'].startswith('extra_') else EXP/'logs/lean'
    log=logbase/f"{row['item']}.txt";log.parent.mkdir(exist_ok=True,parents=True)
    text=p.read_text(); start=time.monotonic();status='checked';rc=None;stdout=''
    if time.time()>DEADLINE-120: status='deadline'
    else:
        try:
            proc=subprocess.run([str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.22.0/bin/lean'),str(p)],cwd=EXP,env=lean_env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=120)
            rc=proc.returncode;stdout=proc.stdout
            if re.search(r"unknown module prefix|object file .* does not exist|failed to open file",stdout): status='infrastructure_failure'
        except subprocess.TimeoutExpired:status='timeout'
    log.write_text('12-02-2026: Lean 4.22.0 check\n'+'\n'.join(line.rstrip() for line in stdout.splitlines())+('\n' if stdout else ''))
    forb=banned(text); sorry_warning=bool(re.search(r"declaration uses 'sorry'",stdout))
    compile_y=int(rc==0) if status=='checked' else None
    clean_y=int(rc==0 and not forb and not sorry_warning) if status=='checked' else None
    out={k:v for k,v in row.items() if k not in ['counts','n_ratings','check_path']}
    out.update(status=status,returncode=rc,compile_y=compile_y,clean_y=clean_y,banned_tokens=forb,sorry_warning=sorry_warning,seconds=round(time.monotonic()-start,3),log_sha256=sha(log))
    print(row['item'],status,rc,compile_y,clean_y,flush=True)
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--extra',action='store_true');args=ap.parse_args()
    # Read-only environment: never invoke lake to update shared build state.
    env=os.environ.copy(); dirs=list((ENV/'.lake/packages').glob('*/.lake/build/lib/lean'))
    env['LEAN_PATH']=':'.join(map(str,dirs));env['LEAN_NUM_THREADS']='1'
    expected=json.loads((PACKET/'lake-manifest.json').read_text());actual=json.loads((ENV/'lake-manifest.json').read_text())
    assert {p['name']:p['rev'] for p in expected['packages']}=={p['name']:p['rev'] for p in actual['packages']}
    controls={'true':'theorem ttj49_control : True := by trivial','false':'theorem ttj49_control : False := by trivial','sorry':'theorem ttj49_control : True := by sorry','axiom':'axiom assumed : False\ntheorem ttj49_control : False := assumed','native':'import Mathlib\ntheorem ttj49_control : (1:Nat) = 1 := by native_decide','vacuous':'theorem ttj49_control (h : False) : 1 = 2 := by contradiction'}
    rr=[]
    for name,s in controls.items():
        p=EXP/'results/controls'/f'{name}.lean';p.parent.mkdir(exist_ok=True,parents=True);p.write_text('-- 12-02-2026: experiment 49 checker control\n'+s+'\n')
        rr.append(check(dict(item='control_'+name,task='control',check_path=str(p),sha256=sha(p)),env))
    assert [(r['compile_y'],r['clean_y']) for r in rr]==[(1,1),(0,0),(1,0),(1,0),(1,0),(1,1)],rr
    dump(EXP/'results/controls.json',rr)
    items=json.loads((EXP/'results/extra_manifest.json' if args.extra else EXP/'results/inputs.json').read_text())['items']
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool: outcomes=list(pool.map(lambda r:check(r,env),items))
    dump(EXP/('results/extra_outcomes.json' if args.extra else 'results/lean_outcomes.json'),dict(date='12-02-2026',lean_version='4.22.0',mathlib_rev='79e94a093aff4a60fb1b1f92d9681e407124c2ca',items=outcomes))
if __name__=='__main__':main()

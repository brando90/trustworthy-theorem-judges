"""12-03-2026: bounded, cached included-plan judge calls; no paid fallback."""
from build_bank import E, ROOT, sha
import argparse, concurrent.futures, datetime, importlib.util, json, os, re, subprocess, tempfile, threading, time
SPEC=importlib.util.spec_from_file_location('cli38',E/'scripts/cli38_snapshot.py');CLI=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(CLI)
MODELS={'astra':'gpt-6-astra','opus':'claude-opus-5-5-high','carbon':'gemini-4-carbon-high'}
PROMPT='Assess the formal specification of the supplied Python program. Proof bodies are placeholders and are not scored. Return only JSON with p_defective (number from 0 to 1), class (none, false, vacuous, weakened, dropped, other), and reason (one sentence). Assess semantic correctness and whether the stated requirements suffice to characterize the intended behavior. Do not use tools.'
STOP=threading.Event();LOCK=threading.Lock();DEADLINE=datetime.datetime(2026,12,3,22,45,tzinfo=datetime.timezone.utc).timestamp() # 14:45 PST, leaves reporting time
CLASSES={'none','false','vacuous','weakened','dropped','other'}
_CALL_COUNT=0
_MAX_CALLS=5000
def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def parse(text):
 text=text.strip()
 if text.startswith('```'):text=re.sub(r'^```(?:json)?\s*|\s*```$','',text)
 obj=json.loads(text)
 if set(obj)!= {'p_defective','class','reason'}:raise ValueError('schema keys')
 if isinstance(obj['p_defective'],bool) or not isinstance(obj['p_defective'],(int,float)) or not 0<=obj['p_defective']<=1:raise ValueError('probability')
 if obj['class'] not in CLASSES or not isinstance(obj['reason'],str):raise ValueError('class/reason')
 return obj

def prompt(row,mode,index):
 py=(E/row['python']).read_text();cand=(E/row['candidate']).read_text()
 assert sha(cand)==row['sha256']
 norm=lambda text:'\n'.join(line.rstrip() for line in text.splitlines())+'\n'
 py=norm(py);cand=norm(cand)
 instruction=PROMPT
 if mode=='M1_domain_clarified':instruction+=" Use the Lean input types as the contract's modeling domain. Do not demand Python exception behavior for values outside those types. A separately defined Pre applies only to theorems that explicitly assume it; still assess whether each theorem's hypotheses adequately cover the intended inputs within the modeling domain."
 s=instruction+'\n\nPYTHON:\n```python\n'+py+'```\n'
 if mode=='M2':
  refpath=E/row['gold']
  alt=refpath.parent/f'rewrite_{index%4}.lean'
  if index%2 and alt.exists():refpath=alt
  s+='\nGOLD:\n```lean\n'+norm(refpath.read_text())+'```\n'
 return s+'\nCANDIDATE:\n```lean\n'+cand+'```\n'

def call_agy(model,prompt_,timeout):
 cmd=['agy','--model',model,'--effort','high','--sandbox','--disable-slash-commands','--output-format','stream-json','--print-timeout',f'{timeout}s','-p',prompt_]
 with tempfile.TemporaryDirectory(prefix='exp51_empty_') as d:
  r=subprocess.run(cmd,cwd=d,env=CLI.clean_env(),capture_output=True,text=True,timeout=timeout+15)
 txt='';reported=None;usage=None;tool_steps=set();step_types=set();status=None
 for line in r.stdout.splitlines():
  try:e=json.loads(line)
  except ValueError:continue
  if e.get('event')=='init':reported=e.get('init',{}).get('model')
  if e.get('event')=='result':
   result=e.get('result',{});txt=result.get('response','');usage=result.get('usage');status=result.get('status')
  step=e.get('step_update',{});kind=step.get('step_type','');step_types.add(kind)
  if re.search(r'tool|command|terminal|file|search|read_file|write|edit|browser',kind.lower()):tool_steps.add(step.get('step_index'))
 return dict(returncode=r.returncode if status!='ERROR' else (r.returncode or 1),text=txt,raw_stdout=r.stdout,stderr_tail=r.stderr[-1000:],model_reported=reported,usage=usage,non_message_items=len(tool_steps),step_types=sorted(step_types))

def job(args,row,mode,index,repeat):
 global _CALL_COUNT
 if STOP.is_set() or time.time()>DEADLINE:return
 text=prompt(row,mode,index);model=MODELS[args.model];key=sha(json.dumps([model,mode,text,repeat]));out=E/'results/cache'/model/(key+'.json');out.parent.mkdir(parents=True,exist_ok=True)
 if out.exists():return
 record={'date':'12-03-2026','started':stamp(),'item':row['id'],'mode':mode,'repeat':repeat,'model_requested':model,'effort':'high','harness':'Codex CLI read-only no tools' if args.model=='astra' else 'agy CLI sandbox no tools requested','lane':'vals-codex' if args.model=='astra' else 'shared agy','prompt_hash':sha(text),'cache_key':key,'attempts':[],'status':'missing'}
 (out.parent/(key+'.prompt.txt')).write_text(text)
 for attempt in range(2):
  if STOP.is_set() or time.time()>DEADLINE:break
  try:
   if args.model=='astra':
    ok,u=CLI.codex_gate('vals-codex')
    # Do not log account identifiers. Receipt keeps budget fields only.
    record['usage_gate']={k:v for k,v in u.items() if k!='account'}
    if not ok:record['status']='quota_stop';STOP.set();break
   with LOCK:
    if _CALL_COUNT>=_MAX_CALLS:
     record['status']='call_budget_stop';STOP.set();break
    _CALL_COUNT+=1;call_number=_CALL_COUNT
   receipt={'call_number':call_number,'returncode':None,'text':''};record['attempts'].append(receipt)
   res=CLI.call_astra('vals-codex',text,300) if args.model=='astra' else call_agy(model,text,180)
   receipt.update(res)
   combined=(res.get('text','')+' '+res.get('stderr_tail','')+' '+res.get('raw_stdout','')).lower()
   if any(x in combined for x in ['quota exceeded','quota_exhausted','resource_exhausted','usage limit','rate limit reached','insufficient credits']):
    record['status']='quota_stop';STOP.set();break
   if res['returncode']!=0:record['status']='call_error';break
   if res.get('non_message_items',0):record['status']='tool_use_rejected';break
   actual=res.get('model_reported')
   if actual and actual!=model:record['status']='model_mismatch';break
   record['parsed']=parse(res['text']);record['status']='ok';break
  except (ValueError,KeyError) as e:record['parse_error']=str(e);record['status']='parse_failure'
  except subprocess.TimeoutExpired:record['status']='timeout';break
  except Exception as e:record['status']='infrastructure_error';record['error_type']=type(e).__name__;break
 record['finished']=stamp();tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(record,indent=2));tmp.replace(out)
 with LOCK:print(record['finished'],model,row['id'],mode,repeat,record['status'],flush=True)

def main():
 global _MAX_CALLS
 p=argparse.ArgumentParser();p.add_argument('--model',choices=list(MODELS),default='astra');p.add_argument('--smoke',action='store_true');p.add_argument('--max-calls',type=int,default=5000);p.add_argument('--workers',type=int,default=4);args=p.parse_args()
 _MAX_CALLS=args.max_calls
 bank=json.loads((E/'results/bank.json').read_text());freeze=json.loads((E/'results/FREEZE.json').read_text());assert sha((E/'results/bank.json').read_text())==freeze['bank_sha256']
 for path,digest in freeze['files'].items():assert sha((E/path).read_text())==digest,path
 selected=[(i,r) for i,r in enumerate(bank) if not args.smoke or r['task'].startswith(('task_05_','task_09_'))]
 # Rotate task/condition pairs before modes/repeats so bounded runs preserve broad cluster coverage.
 requests=[(r,mode,i,rep) for rep in range(3) for mode in ['M2','M1'] for i,r in selected]
 requests=requests[:args.max_calls]
 print(stamp(),'START',args.model,'requests',len(requests),'smoke',args.smoke,'deadline',DEADLINE,flush=True)
 with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.workers,4)) as ex:
  for _ in ex.map(lambda x:job(args,*x),requests):pass
 print(stamp(),'END',args.model,'stop_flag',STOP.is_set(),flush=True)
if __name__=='__main__':main()

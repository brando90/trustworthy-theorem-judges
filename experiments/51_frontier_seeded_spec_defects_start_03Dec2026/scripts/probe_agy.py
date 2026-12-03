"""12-03-2026: two bounded included-plan readiness probes, not spec judgments."""
from run_judges import *
def probe(model):
 start=stamp();cmd=['agy','--model',model,'--effort','high','--sandbox','--disable-slash-commands','--output-format','stream-json','--print-timeout','60s','-p','Return exactly READY. Do not use tools.']
 try:
  with tempfile.TemporaryDirectory(prefix='exp51_probe_') as d:r=subprocess.run(cmd,cwd=d,env=CLI.clean_env(),capture_output=True,text=True,timeout=75)
  out=dict(date='12-03-2026',started=start,finished=stamp(),model_requested=model,harness='agy CLI readiness probe; included plan',returncode=r.returncode,stdout=r.stdout,stderr=r.stderr)
 except subprocess.TimeoutExpired:out=dict(date='12-03-2026',started=start,finished=stamp(),model_requested=model,returncode=124,error='75s timeout')
 p=E/'results/availability'/f'{model}.json';p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(out,indent=2));print(model,out['returncode'],flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:list(ex.map(probe,['claude-opus-5-5-high','gemini-4-carbon-high']))

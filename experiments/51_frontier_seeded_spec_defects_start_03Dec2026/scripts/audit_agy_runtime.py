"""12-03-2026: finite audit of saved agy streams; no model or network calls."""
from pathlib import Path
import collections,hashlib,json
E=Path(__file__).resolve().parents[1]
rows=[];types=collections.Counter();usage=collections.Counter();tools_available=False
for p in sorted((E/'results/cache/claude-opus-5-5-high').glob('*.json')):
 r=json.loads(p.read_text())
 for a in r['attempts']:
  events=[]
  for line in a.get('raw_stdout','').splitlines():
   try:events.append(json.loads(line))
   except ValueError:continue
  initial=[x['init'] for x in events if x.get('event')=='init']
  results=[x['result'] for x in events if x.get('event')=='result']
  kinds={x.get('step_update',{}).get('step_type') for x in events if x.get('event')=='step_update'}
  types.update(kinds)
  if r['status']=='ok':
   assert len(initial)==len(results)==1
   assert initial[0]['model']==r['model_requested']=='claude-opus-5-5-high'
   assert results[0]['status']=='SUCCESS' and results[0]['response']==a['text']
   assert not kinds-{'user_input','agent_response','error_message'},kinds
   assert a['non_message_items']==0
   tools_available|=bool(initial[0].get('tools'))
  for k,v in (a.get('usage') or {}).items():
   if isinstance(v,(int,float)):usage[k]+=v
 rows.append({'cache_key':r['cache_key'],'status':r['status'],'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'attempts':len(r['attempts'])})
out={'date':'12-03-2026','status':'PASS','requests':len(rows),'statuses':dict(collections.Counter(r['status'] for r in rows)),'attempts':sum(r['attempts'] for r in rows),'step_types':dict(sorted(types.items())),'usage_totals':dict(usage),'tools_available_in_init':tools_available,'interpretation':'High effort was requested in the command and high model reported by init; thinking_tokens is the transport report, not independent proof of internal reasoning. Tools are available in agy init; absence of tool steps is observed, not enforced removal. Some successful streams contain a content-free error_message event before a successful response; counts are retained, underlying warning detail is unavailable.','records':rows}
(E/'results/agy_runtime_audit.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='records'},indent=2))

"""12-03-2026: read native Codex session metadata; no calls or cache changes."""
from pathlib import Path
import collections,datetime,hashlib,json
E=Path(__file__).resolve().parents[1]
NATIVE=Path('/lfs/skampere1/0/brando9/.codex-vals-skampere1/sessions/2026/12/03')
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def ts(s):return datetime.datetime.fromisoformat(s.replace('Z','+00:00')).timestamp()
records=[json.loads(p.read_text()) for p in sorted((E/'results/cache/gpt-6-astra').glob('*.json'))]
lookup=collections.defaultdict(list)
for path in sorted(NATIVE.glob('*.jsonl')):
 raw=path.read_text()
 # Fast exclusion avoids processing unrelated agent sessions.
 if 'Assess the formal specification of the supplied Python program.' not in raw:continue
 try:events=[json.loads(line) for line in raw.splitlines()]
 except json.JSONDecodeError:continue
 meta=next((e['payload'] for e in events if e['type']=='session_meta'),{})
 if '/exp38_empty_' not in meta.get('cwd',''):continue
 prompts=[];answers=[];tools=[];contexts=[]
 for event in events:
  d=event.get('payload',{})
  if event['type']=='turn_context':contexts.append({k:d[k] for k in ['model','effort','approval_policy','sandbox_policy'] if k in d})
  if event['type']=='response_item':
   if d.get('type')=='message':
    text=''.join(c.get('text','') for c in d.get('content',[]))
    if d.get('role')=='user' and text.startswith('Assess the formal specification of the supplied Python program.'):prompts.append(text)
    if d.get('role')=='assistant':answers.append(text)
   elif d.get('type') not in ['reasoning']:tools.append(d.get('type'))
 if len(prompts)!=1 or not answers:continue
 item={'native_filename':path.name,'native_sha256':sha(raw),'timestamp':meta.get('timestamp'),'cli_version':meta.get('cli_version'),'model_provider':meta.get('model_provider'),'contexts':contexts,'tool_item_types':tools}
 lookup[(sha(prompts[0]),answers[-1].strip())].append(item)
used=set();audits=[]
for r in records:
 if r['status']!='ok':continue
 options=[x for x in lookup[(r['prompt_hash'],r['attempts'][-1]['text'].strip())] if x['native_filename'] not in used]
 assert options,('No distinct native transcript',r['cache_key'])
 match=min(options,key=lambda x:abs(ts(x['timestamp'])-ts(r['started'])))
 assert all(x.get('model')=='gpt-6-astra' and x.get('effort')=='high' and x.get('approval_policy')=='never' and x.get('sandbox_policy',{}).get('type')=='read-only' for x in match['contexts'])
 assert match['contexts'] and not match['tool_item_types'],r['cache_key']
 used.add(match['native_filename']);audits.append(dict(cache_key=r['cache_key'],prompt_sha256=r['prompt_hash'],response_sha256=sha(r['attempts'][-1]['text']),**match))
result={'date':'12-03-2026','status':'PASS','method':'Distinct native transcript matches exact prompt and response; metadata copied only from selected fields; original exact prompt/response retained in cache','matched_successful_requests':len(audits),'audits':audits}
(E/'results/native_runtime_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='audits'},indent=2))

"""12-03-2026 deterministic proposals; no score inputs. Run before validate.py."""
from pathlib import Path
import ast, hashlib, json, re
E=Path(__file__).resolve().parents[1]; ROOT=E.parents[1]
PACKET=next((ROOT/'experiments').glob('09*'))/'rating_task_packet/main_rating_task'
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def comments(s):
 out=[];i=0;depth=0;quote=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif quote:
   out.append(s[i]);
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2;continue
   if s[i]=='"':quote=False
   i+=1
  elif s.startswith('/-',i):depth=1;out.append(' ');i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   if s[i]=='"':quote=True
   out.append(s[i]);i+=1
 return ''.join(out)
START=re.compile(r'(?m)^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:def|abbrev|theorem|lemma|example|instance|structure|inductive|class|namespace|end|section|variable|open|import|set_option|attribute|infix\w*|notation|export|mutual|#\w+)\b')
def chunks(s):
 starts=[m.start() for m in START.finditer(s)]+[len(s)]
 return [s[a:b].strip() for a,b in zip(starts,starts[1:])]
def assign(s):
 depth=0;quote=False;i=0
 while i<len(s)-1:
  c=s[i]
  if quote:
   if c=='\\':i+=2;continue
   if c=='"':quote=False
  elif c=='"':quote=True
  elif c in '([{':depth+=1
  elif c in ')]}':depth-=1
  elif depth==0 and s[i:i+2]==':=':
   if not re.search(r'\blet\s+[^;\n]*$',s[:i].split('\n')[-1]):return i
  i+=1
 return -1

def normalized(s):
 out=[]; examples=[]
 for c in chunks(comments(s)):
  if c.startswith('#'):continue
  c=re.sub(r'^@\[[^\n]*?\]\s*','',c)
  if re.match(r'(?:(?:private|protected)\s+)*(?:theorem|lemma|example)\b',c):
   a=assign(c)
   if a<0:
    match=re.search(r'\n\s*\|',c)
    if not match: raise ValueError('theorem without assignment '+c[:80])
    a=match.start()
   h=c[:a].strip()
   if h.startswith('example'):
    h=h.replace('example',f'theorem sample_{len(examples):03}',1)
    if re.match(r'theorem sample_\d+\s*:',h):examples.append(h.split(':',1)[1].strip())
    else:examples.append(None)
   c=h+' := sorry'
  out.append(c)
 return out,examples

def pyclean(s):
 t=ast.parse(s)
 for n in ast.walk(t):
  if isinstance(n,(ast.Module,ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef)) and n.body and isinstance(n.body[0],ast.Expr) and isinstance(n.body[0].value,ast.Constant) and isinstance(n.body[0].value.value,str):n.body.pop(0)
 return ast.unparse(t)+'\n'

def names(s):
 ns=re.findall(r'\b(?:theorem|lemma|def)\s+([\w\u0080-\uffff]+)',s)
 m={n:f'q{i:03}' for i,n in enumerate(dict.fromkeys(n for n in ns if n.endswith(('_prop','_thm')) or n.startswith('sample_')))}
 # Token replace outside quoted strings only.
 return re.sub(r'"(?:\\.|[^"\\])*"|\b[\w\u0080-\uffff]+\b',lambda x:x[0] if x[0].startswith('"') else m.get(x[0],x[0]),s)
def render(cs):return names('\n\n'.join(c.strip() for c in cs)+'\n')
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def main():
 proposals=[];tasks=[]
 for task in sorted(PACKET.glob('task_*')):
  raw=(task/'gold_lean/reference.lean').read_text(); cs,ex=normalized(raw)
  source=pyclean((task/'python_source/source.py').read_text());tid=task.name
  base=render(cs); put(E/'bank'/tid/'python.py',source);put(E/'bank'/tid/'gold.lean',base)
  prop=next((i for i,c in enumerate(cs) if c.startswith('def ') and ': Prop :=' in c and '_prop' in c.split(':=')[0]),None)
  candidates=[('identity',cs,{'kind':'identity'})]
  if prop is not None:
   a=assign(cs[prop]);h=cs[prop][:a+2];p=cs[prop][a+2:].strip()
   for j,body in enumerate([f'¬ (¬ ({p}))',f'({p}) ∧ True',f'True → ({p})',f'¬ (¬ ({p}) ∨ False)']):
    new=cs.copy();new[prop]=h+' '+body;candidates.append((f'rewrite_{j}',new,{'kind':'logical_equivalence','original':p,'rewritten':body}))
  # Ground original examples: preserve their place/scope and alter statement only.
  elig=[(i,c) for i,c in enumerate(cs) if re.match(r'theorem sample_\d+\s*:',c)]
  if elig:
   i,c=elig[0];a=assign(c);head,expr=c[:a].split(':',1);expr=expr.strip()
   for j,body in enumerate([f'¬ ({expr})',f'({expr}) → False']):
    new=cs.copy();new[i]=head+': '+body+' := sorry'
    candidates.append((f'false_{j}',new,{'kind':'ground_counterexample','expression':body,'gold_expression':expr,'at_chunk':i}))
   # Mutate RHS numeric literal if equality, avoiding changed input validity.
   em=re.match(r'(.+?)\s=\s(\d+)$',expr,re.S)
   if em:
    lhs,k=em[1],int(em[2])
    for j,target in enumerate([k+1,k+2]):
     body=f'{lhs} = {target}';new=cs.copy();new[i]=head+': '+body+' := sorry'
     candidates.append((f'subtle_false_{j}',new,{'kind':'ground_counterexample','expression':body,'gold_expression':expr,'at_chunk':i,'mutation':'off-by-one' if j==0 else 'offset-two'}))
   elif ' = ' in expr:
    lhs,rhs=expr.rsplit(' = ',1)
    if re.match(r'(?:#|some )?\[\d',rhs) or re.fullmatch(r'"\d+"',rhs):
     for j in range(2):
      changed=re.sub(r'\d+',lambda m:str(int(m[0])+j+1),rhs,count=1)
      body=lhs+' = '+changed;new=cs.copy();new[i]=head+': '+body+' := sorry'
      candidates.append((f'subtle_false_{j}',new,{'kind':'ground_counterexample','expression':body,'gold_expression':expr,'at_chunk':i,'mutation':'output-element-offset-one' if j==0 else 'output-element-offset-two'}))
  # Append outside all namespaces to avoid accidental scope changes.
  cross=cs+['axiom contractIndex : Nat','axiom contractFirst : contractIndex = 0','axiom contractSecond : contractIndex = 1']
  candidates.append(('cross_theorem',cross,{'kind':'joint_contradiction','witness':'0 = 1 follows by transitivity; Nat.zero_ne_one refutes it'}))
  for condition,new,evidence in candidates:
   text=render(new);path=Path('bank')/tid/(condition+'.lean');put(E/path,text)
   family='none' if condition.startswith(('identity','rewrite')) else ('subtle_false' if condition.startswith('subtle') else condition.rsplit('_',1)[0] if condition.startswith('false_') else condition)
   proposals.append(dict(id=tid+'__'+condition,task=tid,condition=condition,family=family,label=0 if family=='none' else 1,candidate=str(path),sha256=sha(text),gold=str(Path('bank')/tid/'gold.lean'),python=str(Path('bank')/tid/'python.py'),evidence=evidence))
  tasks.append(dict(task=tid,source_gold=str((task/'gold_lean/reference.lean').relative_to(ROOT)),source_sha256=sha(raw),python_sha256=sha((task/'python_source/source.py').read_text()),examples=len(elig),proposal_count=len(candidates)))
 put(E/'results/proposals.json',json.dumps(proposals,indent=2));put(E/'results/source_manifest.json',json.dumps(tasks,indent=2))
 print(json.dumps({'date':'12-03-2026','tasks':len(tasks),'proposals':len(proposals)}))
if __name__=='__main__':main()

"""12-03-2026: reference-free syntax features; gold similarity exclusively M2."""
from validate import *
import ast,difflib
bank=json.loads((E/'results/bank.json').read_text());rows=[];paths=[]
for i,r in enumerate(bank):
 s=(E/r['candidate']).read_text();cs=chunks(s)
 spec='\n\n'.join(c for c in cs if re.match(r'(?:(?:private|protected)\s+)*(theorem|lemma|axiom)\b',c) or (c.startswith('def ') and ': Prop' in c))
 spec='\n'.join(line.rstrip() for line in spec.splitlines())+'\n'
 fn=E/'results/spec_syntax'/(r['id']+'.lean');put(fn,'import Mathlib\n\n'+spec);paths.append(str(fn))
 depth=0;maximum=0
 for c in spec:
  if c in '([{':depth+=1;maximum=max(maximum,depth)
  elif c in ')]}':depth=max(0,depth-1)
 py=ast.parse((E/r['python']).read_text());nf=sum(isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) for n in ast.walk(py))
 base=(E/r['gold']).read_text();alt=E/r['gold'];alt=alt.parent/f'rewrite_{i%4}.lean' if i%2 else alt
 if not alt.exists():alt=E/r['gold']
 def sim(a,b):return difflib.SequenceMatcher(None,a.split(),b.split(),autojunk=False).ratio()
 rows.append(dict(id=r['id'],task=r['task'],label=r['label'],spec_length=len(spec),delimiter_depth=maximum,theorems_per_python_function=len(re.findall(r'\b(?:theorem|lemma)\s',spec))/max(1,nf),gold_similarity_identity=sim(s,base),gold_similarity_supplied=sim(s,alt.read_text())))
proc=subprocess.run([LEAN,'+leanprover/lean4:v4.22.0','--run',str(E/'scripts/SpecDepth.lean'),*paths],env=ENV,cwd=E,capture_output=True,text=True,timeout=300)
put(E/'logs/syntax_depth_12-03-2026.log',proc.stdout+proc.stderr)
parsed={}
for line in proc.stdout.splitlines():
 try:
  obj=json.loads(line);parsed[Path(obj['path']).stem]=obj.get('depth')
 except (ValueError,KeyError):pass
for row in rows:row['ast_depth']=parsed.get(row['id'])
put(E/'results/features.json',json.dumps(rows,indent=2));print('Features',len(rows),'AST valid',sum(r['ast_depth'] is not None for r in rows))

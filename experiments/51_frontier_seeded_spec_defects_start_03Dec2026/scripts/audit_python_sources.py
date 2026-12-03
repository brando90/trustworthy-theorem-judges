"""12-03-2026: post-hoc source test replay; no new labels or judge calls."""
from pathlib import Path
import datetime,hashlib,json,subprocess,sys,tempfile
E=Path(__file__).resolve().parents[1];rows=[]
for path in sorted((E/'bank').glob('*/python.py')):
 with tempfile.TemporaryDirectory(prefix='exp51_source_audit_') as tmp:
  r=subprocess.run([sys.executable,'-I','-B',str(path)],cwd=tmp,capture_output=True,text=True,timeout=20)
 rows.append({'task':path.parent.name,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'command':'python3 -I -B frozen_python_source.py','returncode':r.returncode,'stdout':r.stdout,'stderr':r.stderr})
path=E/'bank/task_12_mean_absolute_deviation/python.py'
probe="import json,runpy;f=runpy.run_path("+repr(str(path))+ ")['mean_absolute_deviation'];out={'valid_seed_input':[1.0,2.0,3.0],'valid_seed_output':f([1.0,2.0,3.0])};\ntry:out['empty_output']=f([])\nexcept Exception as e:out['empty_exception_type']=type(e).__name__\nprint(json.dumps(out))"
r=subprocess.run([sys.executable,'-I','-B','-c',probe],capture_output=True,text=True,timeout=20);assert r.returncode==0
domain=[]
for task,fn,value in [('task_01_heap_sort','heap_sort',[0,-1]),('task_06_counting_sort','counting_sort',[0,-1]),('task_04_integer_string_sequence','string_sequence',-1)]:
 path=E/'bank'/task/'python.py';code="import json,runpy;m=runpy.run_path("+repr(str(path))+");v="+repr(value)+";print(json.dumps({'input':v,'pre':m['pre'](v) if 'pre' in m else None,'output':m["+repr(fn)+"](v)}))"
 q=subprocess.run([sys.executable,'-I','-B','-c',code],capture_output=True,text=True,timeout=20);assert q.returncode==0;domain.append({'task':task,**json.loads(q.stdout)})
result={'date':'12-03-2026','status':'POST_HOC_SOURCE_AUDIT','model':'none; deterministic Python','labels_changed':False,'source_checks_passed':sum(r['returncode']==0 for r in rows),'source_checks_planned':len(rows),'source_checks':rows,'mad_domain_probe':json.loads(r.stdout),'valid_python_inputs_outside_lean_nat_domain':domain,'interpretation':'Sibling source audit motivated the empty-list probe after original Astra scores. Frozen false mutants use [1,2,3], not empty input. Lean gold separately states an empty-list result and Pre=True; Python raises ZeroDivisionError. This limits interpreting reference-negative controls as independently correct Python specifications.'}
(E/'results/python_source_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='source_checks'},indent=2))

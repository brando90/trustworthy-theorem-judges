"""12-03-2026: build packet-local dependencies in this experiment's own runtime."""
from validate import *
import shutil
records=[]
for name in ['heapsort_max_heapify','heapsort_build_heap']:
 source=PACKET/'veribench/cs_set'/f'{name}.lean';p=E/'runtime/veribench/cs_set'/source.name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,p)
 r=subprocess.run([LEAN,'+leanprover/lean4:v4.22.0','-o',str(p.with_suffix('.olean')),str(p)],cwd=E/'runtime',env=ENV,capture_output=True,text=True,timeout=180)
 p.with_suffix('.log').write_text(r.stdout+r.stderr);records.append(dict(date='12-03-2026',source=str(source.relative_to(ROOT)),sha256=sha(source.read_text()),returncode=r.returncode))
 assert r.returncode==0,(name,r.stdout[-200:])
put(E/'results/runtime.json',json.dumps(records,indent=2));print(records)

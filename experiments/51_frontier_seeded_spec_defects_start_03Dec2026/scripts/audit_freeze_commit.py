"""12-03-2026: verify selected labels, witnesses, receipts and features against the pre-call Git freeze."""
from pathlib import Path
import hashlib,json,subprocess
E=Path(__file__).resolve().parents[1];ROOT=E.parents[1];commit='c7d75292';bank=json.loads((E/'results/bank.json').read_text());paths={'results/bank.json','results/features.json','results/source_manifest.json'}
for r in bank:
 paths.update([r['candidate'],r['python'],r['gold'],r['validation']['receipt']])
 if r['evidence']['kind']=='wrong_program':paths.add(r['evidence']['witness'])
 source=Path(r['validation']['receipt']).with_suffix('.lean')
 if (E/source).exists():paths.add(str(source))
p=subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
checked={}
for relative in sorted(paths):
 source=str((E/relative).relative_to(ROOT));p.stdin.write((commit+':'+source+'\n').encode());p.stdin.flush();header=p.stdout.readline().split();assert len(header)==3 and header[1]==b'blob',relative
 original=p.stdout.read(int(header[2]));assert p.stdout.read(1)==b'\n';current=(E/relative).read_bytes();assert original==current,relative;checked[relative]=hashlib.sha256(current).hexdigest()
p.stdin.close();assert p.wait()==0
result={'date':'12-03-2026','status':'PASS','pre_call_freeze_commit':commit,'files_checked':len(checked),'purpose':'Byte equality to the bank commit, including semantic evidence and baseline features outside FREEZE.json file list','sha256':checked}
(E/'results/freeze_commit_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='sha256'},indent=2))

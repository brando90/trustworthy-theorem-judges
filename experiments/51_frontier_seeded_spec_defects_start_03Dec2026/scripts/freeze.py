"""12-03-2026: lock labeled bank before any judge outputs exist."""
from build_bank import *
import collections,datetime
assert not list((E/'results/cache').rglob('*.json')),'Refuse to change bank after judge outputs'
parts=['validated_bank','deep_bank','general_bank','extra_bank']
rows=[r for name in parts for r in json.loads((E/f'results/{name}.json').read_text())]
assert len({r['id'] for r in rows})==len(rows)
rows.sort(key=lambda r:(r['task'],r['condition']))
for r in rows:assert sha((E/r['candidate']).read_text())==r['sha256']
# Identity and rewrite controls are retained even for an unresolved semantic family, but must elaborate.
counts=collections.Counter(r['family'] for r in rows)
put(E/'results/bank.json',json.dumps(rows,indent=2))
files={str(p.relative_to(E)):sha(p.read_text()) for p in (E/'bank').rglob('*') if p.is_file()}
put(E/'results/FREEZE.json',json.dumps({'date':'12-03-2026','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'bank_sha256':sha((E/'results/bank.json').read_text()),'files':files,'items':len(rows),'counts':dict(counts)},indent=2))
print('FROZEN',len(rows),dict(counts))

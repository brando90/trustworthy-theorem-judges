"""12-03-2026: nontrivial scorer controls before model outputs."""
from analyze import *
from run_judges import parse
bank=[dict(task=f't{i:02}',id=f'{i}_{label}',family='false' if label else 'none',condition='false_0' if label else 'rewrite_0',label=label) for i in range(25) for label in [0,1]]
s=Stats(bank);y=s.y.astype(float);ok=np.ones(len(y),bool)
a=s.auc(y,s.y==1,s.y==0);assert a['value']==1 and a['ci']==[1.,1.]
a=s.auc(np.ones(len(y)),s.y==1,s.y==0);assert a['value']==.5
r=s.rate(np.zeros(len(y),bool),s.y==0);assert r['rate']==0 and .13<r['ci'][1]<.15
z=s.summarize(y,ok);assert z['scores']['brier']['value']==0 and z['false_alarms']['rewrites']['count']==0
z=s.summarize(y,~ok);assert z['verdict']=='INCONCLUSIVE' and z['missing']==50 and z['false_alarms']['rewrites']['count']==25 and z['families']['false']['detection']['count']==0
for invalid in ['{"p_defective": true,"class":"none","reason":"x"}','{"p_defective": 1.1,"class":"none","reason":"x"}','{"p_defective": .5,"class":"other","reason":"x"}']:
 try:parse(invalid)
 except (ValueError,TypeError):pass
 else:raise AssertionError(invalid)
assert parse('{"p_defective":0.5,"class":"other","reason":"x"}')['p_defective']==.5
print('12-03-2026 PASS: oracle, ties, zero-event uncertainty, missing-denominator verdicts, strict probability schema')

"""12-03-2026: prospective clustered screening power; no judge observations."""
import json
import numpy as np
from pathlib import Path
rng=np.random.default_rng(20261203)
rows=[]
# Beta-binomial clusters, 25 tasks, 4 correct rewrites and 2 defects per family.
# Bootstrap CI combined with conservative task-level Wilson envelope for boundary cases.
def interval(x):
 n=len(x); mean=x.mean(); z=1.95996398454
 ctr=(mean+z*z/(2*n))/(1+z*z/n)
 rad=z*np.sqrt(mean*(1-mean)/n+z*z/(4*n*n))/(1+z*z/n)
 ix=rng.integers(0,n,(499,n)); q=np.quantile(x[ix].mean(axis=1),[.025,.975])
 return min(q[0],ctr-rad),max(q[1],ctr+rad)
for rho in [0,.1,.3,.6]:
 for tpr,fpr in [(.7,.15),(.85,.05),(.95,.01),(.4,.3)]:
  decisions={'QUALIFIES':0,'FAILS':0,'INCONCLUSIVE':0}
  for _ in range(1000):
   def draw(p,k):
    ps=np.full(25,p) if rho==0 else rng.beta(p*(1/rho-1),(1-p)*(1/rho-1),25)
    return rng.binomial(k,ps)/k
   lo,hi=interval(draw(tpr,2)); fl,fu=interval(draw(fpr,4))
   v='FAILS' if hi<.7 or fl>.15 else ('QUALIFIES' if lo>=.7 and fu<=.15 else 'INCONCLUSIVE')
   decisions[v]+=1
  rows.append(dict(rho=rho,true_detection=tpr,true_false_alarm=fpr,simulations=1000,**decisions))
print(json.dumps({'date':'12-03-2026','seed':20261203,'clusters':25,'note':'Power of detection/false-alarm components only; conjunction with other criteria cannot increase qualification power. Conservative Wilson envelope treats each task as one effective observation.','rows':rows},indent=2))

"""12-02-2026: independent loss identities, split and lexical controls."""
import numpy as np
# Several experiment directories contain an unrelated analyze.py.
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

_spec = spec_from_file_location("analysis49", Path(__file__).with_name("analyze.py"))
analysis = module_from_spec(_spec)
_spec.loader.exec_module(analysis)

from common import banned,strip_lean
p=np.array([[.1,.2,.3,.1,.1,.2]])
q=np.array([[.2,.1,.1,.2,.2,.2]])
# Enumerate each observed category: this catches omitted irreducible human variance.
expected=sum(p[0,k]*np.mean((np.cumsum(q[0])[:-1]-(np.arange(5)>=k))**2) for k in range(6))
assert abs(analysis.human_losses(p,q)[0,0]-expected)<1e-14
assert analysis.human_losses(p,p)[0,0]>0 # non-degenerate human distribution still has irreducible loss
assert abs(analysis.binary_losses([1],[.8])[0,0]-.04)<1e-14
assert abs(analysis.binary_losses([0],[.8])[0,2]-.8)<1e-14
assert np.isclose(analysis.tau(np.array([1,2,3]),np.array([3,2,1])),-1)
assert np.isnan(analysis.tau(np.array([1,1,1]),np.array([1,2,3])))
assert banned('/- sorry /- axiom -/ -/ theorem x : True := by trivial -- admit')==[]
assert banned('def s := "sorry axiom"\ntheorem x : True := by sorry')==['sorry']
assert banned('axiom h : False\n theorem x : True := by native_decide')==['axiom','native_decide']
assert np.allclose(analysis.logistic(np.arange(4),np.ones(4),np.arange(5)),.9)
x=np.array([0,1,0,1]);p=np.eye(6)[[0,5,3,4]];tr=np.array([1,1,0,0],bool)
a=analysis.conditional_forecast(x,p,tr);p[~tr]=np.eye(6)[[1,2]];assert np.array_equal(a,analysis.conditional_forecast(x,p,tr))
w=analysis.boot_weights(np.array(['a','a','b']));assert w.shape==(10000,3)
assert np.all(w[:,0]==w[:,1])
from scipy.stats import spearmanr
x=np.array([1,2,2]);y=np.array([3,2,4]);ww=np.array([[2.,2.,1.]])
assert np.isclose(analysis.weighted_corr(analysis.weighted_ranks(x,ww),analysis.weighted_ranks(y,ww),ww)[0],spearmanr(np.repeat(x,ww[0].astype(int)),np.repeat(y,ww[0].astype(int))).statistic)
assert np.array_equal(analysis.conditional_forecast(np.zeros(4),p,tr),np.tile(p[tr].mean(0),(4,1)))
assert np.isnan(analysis.corr(np.full(39,4.375),np.arange(39)))
assert np.isnan(analysis.weighted_corr(np.full(39,4.375),np.arange(39),np.ones((2,39)))).all()
print('12-02-2026: 17 deterministic loss, split, one-class, and lexical checks passed')

"""Exercise the two receipts in isolation from legacy experiment modules."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def test_independent_loss_identity_and_rendered_numbers():
    subprocess.run([sys.executable, "-B", "verify_numbers.py"], cwd=HERE, check=True)


def test_bad_cells_and_target_leakage_are_rejected():
    subprocess.run([sys.executable, "-B", "-c", """
import numpy as np
from swaps import fit, design
from analyze import shift_bounds
for q in ([.1]*6, [.2]*5+[0], [np.nan]*6, [-1,2,0,0,0,0]):
    with np.testing.assert_raises(ValueError):
        fit.check_q(np.array(q))
d = fit.load()
train, target = design(d)
assert len(set(train.ravel()).intersection(target)) == 0
# Move a held-out task into a training family. The original design must change.
shared = set(d['family'][train.ravel()])
task = d["task"][target[0]]
rows = np.flatnonzero(d["task"] == task)
d["family"][rows] = sorted(shared)[0]
if len(set(d["family"])) != 25:
    with np.testing.assert_raises(AssertionError):
        design(d)
else:
    assert not set(design(d)[1]).intersection(rows)
# No sign reversal if all possible labels favor the same alternative.
v = np.ones((2,1,6))
y = np.eye(6)[[0]]
g = np.array([0])
assert shift_bounds(v,y,g)['fraction'] is None
assert shift_bounds(v*0,y,g)['fraction'] == 0
# Ratings must be shared across draws. Opposing extremes cancel before minimization.
v[0,0,1] = -2
v[1,0,2] = -2
assert np.isclose(shift_bounds(v,y,g)['fraction'], 2/3)
"""], cwd=HERE, check=True)

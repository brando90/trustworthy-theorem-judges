"""TLDR: Exp 52 numerical sanity check of the derivation — on random data, Pearson is invariant to judge -> a + b*judge (b>0) and flips for b<0, Spearman is invariant to strictly increasing maps, while mean bias, MSE, ICC(A,1) and CCC move; writes results/simulation.json."""
import json
from pathlib import Path
import numpy as np
from scipy import stats
import sys; sys.path.insert(0, str(Path(__file__).parent))
from analyze import icc_a1, lin_ccc

RES = Path(__file__).resolve().parents[1] / "results"; RES.mkdir(exist_ok=True)
rng = np.random.default_rng(0)
worst_r, worst_flip, worst_rho, rows = 0.0, 0.0, 0.0, []
for t in range(2000):
    n = int(rng.integers(5, 500)); h = rng.uniform(1, 5, n); j = h + rng.normal(0, rng.uniform(0.1, 2), n)
    a, b = rng.normal(0, 3), rng.uniform(0.05, 5)
    r0 = stats.pearsonr(h, j)[0]
    worst_r = max(worst_r, abs(stats.pearsonr(h, a + b * j)[0] - r0))
    worst_flip = max(worst_flip, abs(stats.pearsonr(h, a - b * j)[0] + r0))
    worst_rho = max(worst_rho, abs(stats.spearmanr(h, np.tanh(j / 3) + j ** 3)[0] - stats.spearmanr(h, j)[0]))
h = rng.uniform(1, 5, 1000); j = h + rng.normal(0, 0.5, 1000)
for c in [0, 0.25, 0.5, 1.0, 2.0]:
    jj = j + c
    rows.append(dict(shift=c, pearson=stats.pearsonr(h, jj)[0], spearman=stats.spearmanr(h, jj)[0], bias=float(np.mean(jj - h)),
                     mse=float(np.mean((jj - h) ** 2)), icc_a1=icc_a1(h, jj), ccc=lin_ccc(h, jj)))
out = dict(trials=2000, max_abs_dpearson_affine_bpos=worst_r, max_abs_err_sign_flip_bneg=worst_flip,
           max_abs_dspearman_monotone=worst_rho, shift_table=rows)
(RES / "simulation.json").write_text(json.dumps(out, indent=1, default=float)); print(json.dumps(out, indent=1, default=float))

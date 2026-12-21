**Reviewer 2 — Exp 60 Results Mega QA (v4)**

**Required fixes**
1. §3c, Opus paired M1L−M0L clipped cross-entropy. Correct `−0.9461 [−0.9960, −0.8979]` to **`−0.9461 [−0.9968, −0.8975]`** per `summary60.json`.
2. H60b and §4.3. Opus 10-bin expected calibration error is `0.293472…`, rounding to **0.293**, not 0.294.
3. H60b. Clarify `36/36` overall and `18/18` per stratum.
4. §4.1. The reconstructed cue’s **upper confidence bound** exceeds 0.65. Its overall point estimate is 0.5833. Avoid claiming demonstrated above-threshold leakage or elimination of all n-gram cues.

**Verified**
- 162/164 numerical entries in §3 match, including ranked probability scores, clipped cross-entropy (ε=10⁻⁶), exact Clopper–Pearson intervals, correlations, strata and pairwise contrasts.
- Independently reproduced all 46 implemented gate rows at `0.5000 [0.5000, 0.5000]` overall and in both strata.
- Independently reproduced Amendment-01 mismatch and post-hoc upper bounds **0.7222 overall, 0.8889 Q, 0.6944 V**.
- Both frozen bank hashes match. Verified 36 tasks, 144 cells, 72 stub groups and 64 byte-distinct prompts.
- H60a appropriately caveated, H60b NOT CONFIRMED, H60c Opus-only descriptive. Synthetic six-per-template limitation and seven parser reruns disclosed.
- Proper scores lead the results tables. All three models and Stanford AI API gateway harness are identified.
- Raw gateway usage and parser reruns cannot be independently verified from the bundled JSON.

**TLDR-end:** [Exp 60: Reviewer 2 Results Mega QA] Minor corrections remain. The substantive conclusions survive them.

VERDICT: ACCEPT-WITH-FIXES
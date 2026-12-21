## Reviewer 2 — Exp 60 Results Mega QA

**Pin:** bundle `/tmp/exp60_results_bundle_v4.md` vs `summary60.json` + `gate60_round1.json` (`n_tasks=36`, `B=10000`, `seed=20261221`, `eps=1e-6`).

**Numbers:** Gate PASS — 46/46 scorers `0.5000 [0.5000, 0.5000]` overall/Q/V. M1L/M0L RPS, clipped CE, 10-bin ECE, exact CP CIs (`36/36→[0.903,1]`, `0/36→[0,0.097]`, `18/18→[0.815,1]`), Spearman/Pearson, Q/V strata, pairwise contrasts, and paired ΔRPS all match JSON at reported precision. Astra/Sol M1L CE `0.0000` is the 4-dp display of the `~1e-6` eps floor — OK.

**One mismatch:** Opus paired `M1L−M0L` ΔCE CI in `results.md` is `−0.9461 [−0.9960, −0.8979]`; `summary60.json` bootstrap is `−0.9461 [−0.9968, −0.8975]`. Point estimate OK; CI wrong (looks like naive `point − M0L_CE_CI`, not paired bootstrap). Does not change H60a/b/c.

**Prior blockers:** All resolved — non-empty results; `n_tasks=36`; 10-bin ECE labeled; H60b **NOT CONFIRMED** as pre-registered; H60c Opus-only descriptive; synthetic 6/template caveat; 7-item curly-brace parser disclosure; 72 groups / 64 byte-distinct M0L; Amendment-01 `num_order_align` mismatch + UBs `0.7222` / `0.8889` / `0.6944`.

**Reporting:** Proper scores (RPS, clipped CE) first; models + Stanford AI API gateway harness named.

**Fix:** Correct Opus paired ΔCE CI to `[−0.9968, −0.8975]`.

**VERDICT: ACCEPT-WITH-FIXES**

**TLDR-end:** [exp60: Results Mega QA] ACCEPT-WITH-FIXES — one Opus paired ΔCE CI typo; all blockers cleared.

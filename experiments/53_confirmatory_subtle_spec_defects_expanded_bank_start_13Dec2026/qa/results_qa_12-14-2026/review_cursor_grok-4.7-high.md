**ACCEPT-WITH-FIXES.** The Stage B table matches the JSON, and "confirmatory test not run" matches `confirmatory_analysis_allowed: false`. Three lead sentences claim more than those files show.

### (1) Numbers

Point estimates, intervals, catch strings, area under the receiver operating characteristic (AUROC), tie rates, and Spearman values match at the printed precision, with two exceptions.

- Sol's paired win upper bound is 0.2375. The table prints +0.237. At three decimals that is +0.238. The lower end, −0.1125, is printed −0.113, so the ends are rounded in opposite directions.
- Astra M1 Δ ranked probability score (ΔRPS) is [+0.00034, +0.389], printed as [+0.000, +0.389]. The interval lies above zero. Astra and Sol Δ cross-entropy intervals also lie entirely above zero in both modes, so both are worse than the leave-one-task-out constant.

Half-values are pushed up: Opus M0s declaration win 0.725 prints as 0.73; Astra M0s weakening win 0.625 prints as 0.63.

Frozen-bank pattern wins match: weakening guard-gap 1.000 [1, 1] (16 pairs), offset strength 1.000 [1, 1] (35), declaration count 0.983 [0.944, 1.000] (29). Amendment 02 weakening 1.000 (2 clusters) and offset 0.958 [0.875, 1.000] (6 clusters) match. The primary gate matches: 15 / 26 / 31 pairs; token-bag wins 0.867 / 1.000 / 0.435; only offset is `built: true`.

Declaration catch is x/7 while `n_pairs.D` is 11. Weakening (3) and offset (8) match their catch denominators. "53 controls" equals 71 − (3+7+8).

Absent from the pasted JSON, so not cleared: the 45 / 27 / 8 split, "down from 0.93", the gold-audit table, "0 of 7", and the gateway token totals. $1.53 is the right arithmetic if 6,827 thinking tokens are billed at $20 per million.

### (2) Headline

"INCONCLUSIVE (not run)" is the right confirmatory call: one built family, and no Experiment 53 judge scores in these files.

"Single-site families are locally checkable" holds on the frozen Experiment 53 bank. It fails for Amendment 02 declarations: best pattern win 0.70 [0.50, 1.00], `locally_checkable: false`. The bottom line quotes Amendment 02 weakening and offset and omits declarations. "~100%" covers 0.983 and hides 0.70.

### (3) Stage B

The pre-specified label is unresolved for all three models, for different reasons. Opus meets code-body-blind win ≥ 0.85, and its paired upper bound is 0.118 > 0.10. Astra (0.755) and Sol (0.764) miss the 0.85 bar. No paired-win lower bound is above 0. The same rule on RPS, signs reversed, is also unresolved: every paired ΔRPS interval includes 0.

"Just as well without the program" and "the program mainly lowers false alarms" are a fourth label. Sol's paired win point estimate is +0.069. Stubbing the body drops Astra weakening win from 1.00 to 0.63 and Sol from 1.00 to 0.75. Catch also drops when the program is present (Opus weakening 2/3 vs 3/3; declaration catch 3/7 vs 4/7 for Opus and 4/7 vs 6/7 for Astra and Sol). Opus AUROC is higher without the program (0.851 vs 0.790). False-alarm point estimates fall (0.34 vs 0.47, 0.43 vs 0.64, 0.42 vs 0.66); the intervals overlap, and the JSON has no paired false-alarm interval.

### (4) Before arXiv

Keep the gate and the "not run" verdict. In `results.md` and the paper, print unresolved for win and for RPS for each model, delete the mechanism sentences, and keep the frozen cue list separate from the later pattern parsers. State that Amendment 02 declarations are not locally checkable. Show Astra and Sol losing to the constant on cross-entropy. Print the two bounds in (1) at full precision, and define the declaration catch unit. Leave gold claims out until a human audit exists.

### (5) Protocol

The Stage B pre-registration says the run cannot change a verdict and allows only "spec text suffices", "the program helped", or "unresolved at 24 tasks", including RPS with signs reversed. The Stage B bullets and section 6 add a mechanism verdict. False alarms were a pre-specified metric; they were not the finding.

Stopping the confirmatory arm matches the gate. Amendment 01's full text was not in the paste. The writeup says the pattern parsers were added after plan review, then treats them as the pre-registered "(win − best cue win) > 0" test. On the frozen gate an oracle still clears weakening (1 − 0.867 = 0.133) and offset (best listed cue 0.50). Only declaration's listed cues sit at 1.000. On the pattern parsers an oracle still clears declarations (1 − 0.983 = 0.017).

**ACCEPT-WITH-FIXES**

1. Replace every Stage B mechanism sentence with unresolved-at-24-tasks on win and on RPS, per model.
2. Delete the oracle impossibility line; report frozen-gate margins and pattern margins separately.
3. State Amendment 02 declarations are not locally checkable (0.70 [0.50, 1.00]).
4. Print Astra M1 ΔRPS as [+0.00034, +0.389] and Sol's paired win as [−0.1125, +0.2375].
5. Define the declaration catch unit (x/7 with 11 pairs) and drop numbers absent from these files.

[p 9/10] Cut the Stage B mechanism wording back to the two unresolved labels.  
[p 8/10] Split the frozen cue gate from the post-review pattern parsers before any paper draft.  
[p 7/10] Reprint the two mis-rounded bounds and define the declaration denominator.

**TLDR-end:** [ttj: exp53 review]

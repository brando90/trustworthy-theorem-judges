# Exp 54 results QA — Cursor CLI (grok-4.7-high), run 03:08–03:20 PT on the Mac; retrieved 06:00 PT

Reviewed the first results.md draft at commit 0183530 (the prompt is `~/grok_ttj_tmp/e54/results_prompt.md`).

**ACCEPT-WITH-FIXES.** The primary CONFIRMED label matches Amendment 01 on the unrounded round-2 numbers. The shared ranked-probability-score interval, the “≤ 0.57” gate sentence, and the Experiment 50/53 gloss should not go into the paper as written. Results quality assurance is still pending, which this draft already says.

**(1) Numbers.** Checked against `analysis54_primary.json`, both gate files, `analysis54_sensitivity.json`, `bank54_frozen.json` (164 cells), and the three judge logs at commit `0183530`.

These match. There are 32 primary tasks and 128 cells. Opus Δ ranked probability score (ΔRPS) versus the constant 0.5 is −0.2495 [−0.2496, −0.2493]; Astra and Sol are −0.2500. Opus Δ cross-entropy is −0.672 [−0.674, −0.669]. Crossed win and both edge types are 1, with 0 primary mismatches in the logs. Paired gaps are +0.484 [0.430, 0.547] and +0.453 [0.391, 0.512]. Catch is 64/64 and the false-alarm rate is 0. Spearman correlations are 0.882, 0.996, and 1.000; Pearson correlations are at least 0.9998. Round-1 G3h, the leave-one-task-out forest, is 0.582 [0.496, 0.664], and it is the only failing row. Round-2 G3h is 0.547 [0.488, 0.609]. Equal-length right-hand sides are 26/32. Sources are 16 easy, 15 HumanEval, and 1 realcode. The operator counts 48 / 6 / 3 / 7 are the 64 programs. Sensitivity is 9 tasks: Opus completed 8, with one parse failure (`easy__25_longest_palindromic_substring__PM11_SM2`, two attempts); Astra and Sol are 9/9. Token totals match the logs.

Wrong or overstated:

- ΔRPS versus the G3d logistic aligner is not −0.273 [−0.291, −0.257] for all three. Opus is −0.2727 [−0.2914, −0.2575]. Astra and Sol are −0.2733 [−0.292, −0.258].
- “Every other row’s upper bound ≤ 0.57” is false. G3d’s upper bound is 0.5703. The cap is 0.65, so the gate still passes.
- Those paired intervals are one minus the aligner intervals, copied across models because every judge won every edge.
- Crossed-win [1.000, 1.000] is a bootstrap of a constant. For 32/32 tasks, a two-sided 95% Clopper–Pearson lower bound is 0.891.
- −0.25 is the best ΔRPS, the gap from a perfect Brier score to the constant 0.5. Astra and Sol hit it.
- `by_operator` labels each task with the first cell’s operator only (literal +1: 16 tasks, literal −1: 8). The bank has literal +1 on 27 programs and literal −1 on 21. Leave those task counts out of the paper.

Astra and Sol Δ cross-entropy −0.683 is the point estimate. The interval is degenerate at −0.6831.

**(2) CONFIRMED, and the second look.** On unrounded primary values the rule holds for every model: crossed-win lower bound 1 > 0.60, paired lower bounds 0.430 and 0.391 are both positive, both ΔRPS upper bounds are negative, and 0 of 32 tasks are incomplete. The confirmatory test is Opus. Astra and Sol carry the same label descriptively, which the pre-registration allows and which the bottom line currently flattens into one confirmation.

Round 1 is the first stored gate and fails only G3h. Judge calls come after `gate_pass`. Amendments 02–04 predate that file and do not use shortcut scores. Amendment 03 did widen the proof tactics after 18 tier-1 tasks, and Amendment 04 did relax equal length and the two-shared-obligation rule after 23, in order to clear the 30-task bar.

The forking-path issue is the gate. Amendment 05 minimizes ±1 literal overlap, exact right-hand-side echo, and nearest-literal distance, the gate’s own shallow features, after G3h was the row that failed. The second look keeps the 0.65 cap and the stop rule. That is the one allowed redesign. It is weak evidence that no shortcut remains, because the bank was chosen to shrink those features. CONFIRMED is the right label for the echo-balanced bank.

**(3) Could a perfect score be leakage?** A spec-only or program-only cue cannot produce it. All 32 tasks put each program text and each spec text on both labels, and the two specs differ by exactly one line. The discriminating obligation is index 1, 2, 3, or 4 on 7, 11, 4, and 10 tasks. Task ids, comments, tests, and `def Pre` are absent from the judge-visible text. The label bit agrees with value match on every cell, and neither discriminating value equals the canonical value. Registered aligners top out at a G3h upper bound of 0.609.

The pasted reasons, plus `MyFibonacci`, `longest_valid_parentheses`, and `humaneval_8` for all three models, compute the mutant, including where the equation contradicts the familiar function (Fibonacci of 4 equals 1; `"(())"` has length 3). A memorized gold specification would have false-alarmed there. A scan of primary reasons for gold, canonical, and name cues found none. The residual risk is the one Codex named: a task-specific association that a depth-3 forest can miss. The reasons read here are evaluations. Four primary tasks have only one shared obligation, so “a set of obligations” is thin there.

**(4) What the paper may say.** On 32 short Lean programs, after one pre-registered echo-balancing that kept shallow aligners under 0.65, Opus separated true from false concrete equations on every cell (64/64 catches, 0/64 false alarms); Astra and Sol matched. The interval sits at 1 because the statistic is constant; the binomial lower bound is 0.891. Median program length is 6 lines and the maximum is 36.

Beside Experiments 50 and 53, say that those judges miss dropped obligations and over-flag correct specifications when no gold proof is shown. Experiment 54 shows that an inability to evaluate one ground equation on a short program is a poor account of those misses. Quantifiers, invariants, completeness, and any ranking of the three models stay outside the claim.

**(5) Pre-registration violations.** The Amendment 04 equal-length readout is absent from `results.md` and from `analyze54.py`. Those 26 tasks sit inside a perfect primary set, so the missing table is also a ceiling. The folder and pre-registration title still say “cue-free” after Amendment 01 dropped that word. The operator table uses the first cell only. The Codex substitute for the agy review, skipping Gemini, and omitting Python are disclosed and match the pre-registration text.

1. [p 10/10] Publish the two ΔRPS-versus-G3d intervals, and replace “≤ 0.57” with G3d’s upper bound 0.570.
2. [p 9/10] Report 32/32 with lower bound 0.891, and state that the paired gaps are one minus the aligner.
3. [p 9/10] Add the pre-specified 26-task equal-length subset.
4. [p 8/10] Keep Opus as the confirmatory test, and use the narrower Experiment 50/53 sentence above.
5. [p 8/10] Call the gate pass one adaptive re-selection, and drop “cue-free” from the title.

**TLDR-end:** [ttj: exp 54 results review] CONFIRMED stands for Opus on the echo-balanced concrete-equation bank; fix the shared ΔRPS interval, the 0.57 gate sentence, the degenerate interval at 1, the missing equal-length table, and the Experiment 50/53 gloss before it enters the paper.

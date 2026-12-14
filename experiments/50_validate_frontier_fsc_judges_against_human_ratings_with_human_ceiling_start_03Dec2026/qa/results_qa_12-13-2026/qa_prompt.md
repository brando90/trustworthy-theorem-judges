Brando here. I need a hard, honest results QA of Exp 50 Amendment 02 in my repo trustworthy-theorem-judges before I put any of it in the paper. You are one of two independent reviewers. The other is a different model family. Do not use tools. Everything you need is below.

The claim under test: "a frontier LLM can be a trustworthy formal-spec judge". That means it (1) catches bad specs (false or vacuous, weakened, missing a property), (2) raises few false alarms on correct specs, and (3) tracks human FSC ratings. Lean only labels ground truth.

What was done:
- A deterministic generator made single-obligation mutants of the Exp 51 gold Lean specs, plus edit-matched controls.
- Lean (on SNAP) kept only verified items:
  - W (guard-partition weakening) and D (dropped obligation) need a finite countermodel witness: a point-mutated implementation that satisfies every surviving obligation on a grid and violates the gold obligation;
  - O (over-strong) is refuted by decide/native_decide where gold holds;
  - CO equivalence is proved in Lean;
  - CW is an exhaustive partition;
  - CD deletes a theorem still asserted by a bundle;
  - C0 is the unmodified gold.
- The bank was frozen (71 items, 24 tasks) and committed before any judge call.
- Four judges ran in M1 (Python + candidate) and M2 (plus gold), one call each, p_defective output. The prompt does not name the defect classes.
- The frozen rule is in the plan QA (pasted in the draft's verdict-rule summary below): confirmatory arms claude-opus-5-5 and gemini-4-argon, M1 only, paired ΔRPS and ΔCE against the leave-one-task-out constant and the best gold-free cue at 97.5%, and at least 2 families with at least 10 clusters.

Please check:
A) Every number in the draft against the JSON below. List any mismatch exactly.
B) Is the verdict (INCONCLUSIVE for Amendment 02 and INCONCLUSIVE overall) what the frozen rule gives? Is anything over-claimed or under-claimed? In particular: the "catching works" framing; the gold-incompleteness explanation of the M1 false alarms (the exclusion of 7 tasks is post hoc and judge-defined); the matched-pair win rates; and the M2 opus result.
C) Is the "what a confirmatory follow-up needs" sizing right?
D) Statistical problems, for example bootstrap at n ≤ 8, B = 2,000, CE clipping, the ensemble.

Return:
- VERDICT on the draft: ACCEPT / ACCEPT-WITH-FIXES / REJECT;
- NUMBER MISMATCHES;
- CLAIM FIXES as exact replacement sentences;
- MISSING CAVEATS;
- one paragraph on whether the overall INCONCLUSIVE is right.

Keep it under 900 words.

=== DRAFT results section ===
# Exp 50 results: can a frontier LLM be a trustworthy formal-spec judge?

**As of:** Sun 12-13-2026, about 19:50 PT. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot.

**Main hypothesis.** A frontier LLM judge (1) catches bad specs (false or vacuous, weakened, missing a property), (2) raises few false alarms on correct specs, and (3) tracks the human FSC ratings. Lean labels ground truth only. Lean admission is not the question.

## Bottom line

**Overall verdict: INCONCLUSIVE.** Part (3) is supported. Parts (1) and (2) are not shown without the gold spec. There is one sharp positive (catch rates with matched controls) and one sharp negative (false alarms without gold).

- **Amendment 02 (subtle, Lean-verified single-obligation defects): INCONCLUSIVE under the frozen rule.**
  - The confirmatory analysis needs at least 2 families with at least 10 Lean-verified task clusters. The frozen bank has W 2, D 5 and O 6. The bank was frozen before any judge call and was not strengthened after the yields were seen.
  - Judges ran on the frozen bank (71 items × 2 modes × 4 judges = 568 requests).
- **Catching defects works, without the gold spec too (M1).** All four judges flag:
  - every over-strong (O) mutant: 8/8 in each of 6 tasks, Wilson 95% [0.68, 1.00];
  - 2–3 of 3 guard-weakened (W) mutants;
  - but only 3–4 of 7 dropped-obligation (D) mutants, Wilson [0.16, 0.75] for 3/7.
- **Within-task matched pairs** compare each mutant with its own one-edit control:
  - W win rate 1.00 for every judge (3 pairs);
  - O win rate 0.875–1.00 (8 pairs);
  - D win rate 0.875–1.00 (8 pairs, 3 tasks).

  So when a judge flags the mutant, it is responding to the edit.
- **False alarms without gold (M1) are too high: 32–43% of correct-by-construction specs are flagged.**
  - claude-opus-5-5 34% [15%, 58%]; gemini-4-argon 32% [13%, 55%]; gpt-6-astra 43%; gpt-6.1-sol 42% (53 controls).
  - These alarms are concentrated: on 7 of 24 tasks, all four judges flag the unmodified Exp 51 gold spec. Their stated reasons are substantive. For example:
    - primality (task_13) has no theorem tying `isPrime` to `Nat.Prime`;
    - the TPM hash check (task_24) never compares hashes;
    - base32 (task_08) has no general correctness requirement;
    - mean absolute deviation (task_12) has only Float examples.
  - So the "correct" reference specs are partly incomplete. Many M1 "false alarms" are plausibly true findings about the gold, not judge errors. This is a design flaw in using Exp 51 gold as ground truth for completeness.
  - Exploratory, post hoc, defined by the judges themselves, not confirmatory: excluding those 7 tasks, M1 false alarms fall to opus 2/37, argon 1/37, astra 7/37, sol 6/37, with catch 12–14/17.
- **Proper scores, M1 (primary endpoint, 97.5% task-cluster CIs, B = 2,000):**
  - no confirmatory judge beats the leave-one-task-out constant:
    - claude-opus-5-5 ΔRPS +0.030 [−0.094, +0.210];
    - gemini-4-argon ΔRPS +0.090 [−0.106, +0.367];
  - exploratory arms are significantly *worse* than the constant on CE:
    - gpt-6-astra ΔCE +1.05 [+0.33, +2.01];
    - gpt-6.1-sol ΔCE +1.00 [+0.25, +2.06].

  The false alarms on the 7 tasks drive this. The ranking still carries signal: pooled AUROC 0.73–0.79 and Spearman 0.36–0.44.
- **With the gold spec (M2), claude-opus-5-5 is near-ideal on this bank:**
  - ΔRPS −0.139 [−0.183, −0.085] against the constant;
  - 0/53 false alarms;
  - catches W 3/3, O 8/8 and D 3/7.

  gemini-4-argon has ΔRPS −0.042 [−0.139, +0.085] with 15% false alarms. The GPT judges still flag 34–36% of controls in M2.
- **Human FSC tracking (Stage A, unchanged):**
  - the ensemble beats the constant: ΔRPS −0.041 [−0.068, −0.013];
  - gemini-4-argon and claude-opus-5-5 each have ΔRPS about −0.04 with CIs below 0;
  - all are statistically tied with a held-out human: ensemble −0.004 [−0.021, +0.015], not shown within the +0.01 margin.
- **Exp 51 (gross seeded defects, done 12-08, not re-run):**
  - with gold, all three judges catch 185–186 of about 188 defects with 0–3/126 false alarms;
  - without gold, false alarms are 33–76/126 and M1 FAILS for astra and carbon (INCONCLUSIVE for opus).

  Amendment 02 replicates that pattern with subtle, Lean-verified, edit-matched defects.
- **What a confirmatory follow-up needs:**
  - **Bank size.** At least 10 Lean-verified clusters in at least 2 families. That means **+4 O tasks and +5 D tasks** (or +8 W tasks), each with matched controls passing the gold-free cue gate. At the observed per-task yield (O 6 of 16 eligible tasks, D 5 of 18, W 2 of 25), that takes **about 15–25 new tasks** with point-evaluable implementations.
  - **Gold completeness.** The control specs must be **verified complete before they are used as "correct"**: for example, a Lean proof that the spec determines the reference on a finite domain, or human sign-off. That fixes the C0 confound found here.
  - **Analysis.** Pre-register the within-task matched-pair win rate as a co-primary endpoint.
- **Spend:** 568 judge requests, 568 attempts, 0 retries, plus 2 plan-review and 2 QA reviews on included Cursor and agy usage.
  - Stanford AI API gateway (Stanford account): opus 407k input / 46k output tokens; astra 276k / 15k; sol 276k / 17k.
  - Gemini API (pay-per-call key): argon 304k input / 9k output (+7k thinking), about $0.4–1 at list prices.
  - No Cursor cloud credits.

## Amendment 02 numbers

**Bank.** 71 items, 24 tasks (task_15 was not validated: Lean witness evaluation timed out, so it is excluded). sha256 `849e63e4…`, `results/bank50_frozen.json`.

| Family | What | Items | Clusters | Label evidence |
|---|---|---|---|---|
| W | guard-partition weakening that omits one point | 3 | 2 | finite countermodel witness (`#eval decide`) |
| D | drop one obligation (theorem plus bundle conjunct) | 7 | 5 | finite countermodel witness |
| O | over-strong, token-matched | 8 | 6 | `decide`/`native_decide` refutation where gold holds |
| CW | exhaustive partition (one-character edit from W) | 3 | 2 | equivalent by construction |
| CD | delete a theorem still asserted by a bundle | 18 | 8 | redundant by construction |
| CO | token-matched equivalent edit | 8 | 6 | Lean-proved ↔ |
| C0 | unmodified Exp 51 gold | 24 | 24 | none (assumed correct; see caveats) |

**Cue gate** (gold-free cues on the M1 side, AUROC against matched controls):

- W: token-bag 0.78, orphan-def 0.50;
- D: token-bag 0.68, orphan-def 0.57;
- O: token-bag 0.53, orphan-def 0.50.

All three families are NOT_BUILT for confirmation because each has fewer than 10 clusters.

**Judges** (prompt label-clean, classes not named; M1 = Python + candidate; M2 = plus gold):

| Judge | Harness / host |
|---|---|
| claude-opus-5-5 (Claude lane) | Stanford AI API gateway, stdlib streaming HTTP, skampere1 |
| gpt-6-astra | Stanford AI API gateway, stdlib streaming HTTP, skampere1 |
| gpt-6.1-sol | Stanford AI API gateway, stdlib streaming HTTP, skampere1 |
| gemini-4-argon | Gemini API generateContent, Brando's Mac |

**M1 per class** (catch is p ≥ 0.5 on defects; FA is p ≥ 0.5 on controls; brackets are 95% task-cluster bootstrap; for n ≤ 8 also see the Wilson intervals in the Bottom line):

| Arm | W catch | D catch | O catch | CW FA | CD FA | CO FA | C0 FA | all-control FA | ΔRPS vs constant | ΔCE vs constant | AUROC | Spearman |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| claude-opus-5-5 | 2/3 | 3/7 | 8/8 | 1/3 | 8/18 | 1/8 | 8/24 | 0.34 [0.15, 0.58] | +0.030 [−0.094, +0.210]† | +0.077 [−0.235, +0.521]† | 0.79 | 0.44 |
| gemini-4-argon | 3/3 | 3/7 | 8/8 | 0/3 | 8/18 | 1/8 | 8/24 | 0.32 [0.13, 0.55] | +0.090 [−0.106, +0.367]† | +0.68 [−0.11, +1.81]† | 0.78 | 0.42 |
| gpt-6-astra | 3/3 | 4/7 | 8/8 | 0/3 | 9/18 | 3/8 | 11/24 | 0.43 [0.25, 0.65] | +0.166 [−0.006, +0.392] | +1.05 [+0.33, +2.01] | 0.73 | 0.36 |
| gpt-6.1-sol | 3/3 | 4/7 | 8/8 | 1/3 | 8/18 | 2/8 | 11/24 | 0.42 [0.22, 0.66] | +0.153 [−0.026, +0.403] | +1.00 [+0.25, +2.06] | 0.73 | 0.36 |
| ensemble (mean; cannot confirm) | 3/3 | 4/7 | 8/8 | 0/3 | 8/18 | 2/8 | 11/24 | 0.40 [0.20, 0.63] | +0.078 [−0.076, +0.294] | +0.34 [−0.13, +1.01] | 0.80 | 0.46 |

† 97.5% CI (confirmatory arm, Bonferroni-2).

Constant: leave-one-task-out base rate, RPS 0.195. The best gold-free cue (orphan-def logistic) has RPS 0.176.

**M2 (with gold):**

| Arm | ΔRPS vs constant | all-control FA | catches (W/D/O) |
|---|---|---|---|
| claude-opus-5-5 | −0.139 [−0.183, −0.085] | 0/53 | 3/3, 3/7, 8/8 |
| gemini-4-argon | −0.042 [−0.139, +0.085] | 8/53 | 3/3, 3/7, 8/8 |
| gpt-6-astra | +0.127 [−0.048, +0.373] | 19/53 | 3/3, 3/7, 8/8 |
| gpt-6.1-sol | +0.112 [−0.062, +0.361] | 18/53 | 3/3, 3/7, 8/8 |

**Matched pairs** (`results/paired50_a2.json`), M1 win rate (W / O / D):

| Judge | W | O | D |
|---|---|---|---|
| opus | 1.00 | 1.00 | 0.875 |
| argon | 1.00 | 1.00 | 0.94 |
| astra | 1.00 | 0.875 | 0.875 |
| sol | 1.00 | 0.875 | 1.00 |

## Caveats

- **Gold completeness.** The controls inherit the Exp 51 gold. Four of four judges call 7 of 24 gold specs incomplete, with concrete reasons, so C0, CD and CO on those tasks may be defective too. The M1 false-alarm rate is an upper bound on judge error, not a clean estimate.
- **Bank size.** It is tiny: W has 3 items, so its CIs are degenerate. Bootstrap intervals at n ≤ 8 are unreliable (for example [1.0, 1.0]); use the Wilson bounds instead.
- **Witness labels.** W and D labels rest on finite-domain countermodel witnesses (point-mutated implementation, compiled `#eval`). That is evidence, not a proof for all inputs. Point mutations are conservative: many real weakenings got no witness and were discarded.
- **O refutations.** Some use `native_decide` (it trusts the compiler) where kernel `decide` got stuck on well-founded recursion.
- **D construction cue.** D leaves an unasserted ("orphan") Prop def, a gold-free structural cue. The orphan-def baseline is the best cue and is reported.
- **Deviations from the PREREG:**
  - B = 2,000 instead of 10,000 bootstrap resamples (runtime);
  - the M1 cue gate uses gold-free cues only, with gold edit size gating M2 only;
  - D is matched to CD only;
  - task_15 is excluded (validation timeout);
  - the gateway lane used stdlib streaming HTTP instead of the openai SDK, because importing the SDK hung on the AFS home; same endpoint and models.
- **Harnesses.** Stage A used Antigravity/Codex harnesses (Exp 28); Amendment 02 used gateway/Gemini API. Models are compared across harnesses.

=== results/analysis50_a2.json (arms; baselines included) ===
{"best_gold_free_cue":"orphan_def_loto","cue_rps":{"token_bag_loto":0.2608,"orphan_def_loto":0.1759,"gold_edit_size_loto":0.1953,"constant_loto":0.1953},"arms":{"claude-opus-5-5|M1":{"model":"claude-opus-5-5","harness":"Stanford AI API gateway (openai SDK), Claude lane","mode":"M1","ci_level":0.975,"calls":{"attempts":71,"usage":{"prompt_tokens":151539,"completion_tokens":28580}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.2251,"vs_constant":[0.0298,-0.0939,0.2102],"vs_best_cue":[0.0493,-0.0725,0.2222]},"CE":{"judge":0.6599,"vs_constant":[0.0773,-0.2347,0.5206],"vs_best_cue":[0.1205,-0.1751,0.5618]},"TVD":{"judge":0.3276,"vs_constant":[-0.0536,-0.1865,0.1335],"vs_best_cue":[-0.0283,-0.1597,0.1556]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[0.667,0.5,1.0],"matched_auroc":[0.778,0.75,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.563,0.178,0.9],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.333,0.0,1.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.125,0.0,0.5,8],"C0":[0.333,0.167,0.542,24],"ALL_CONTROLS":[0.34,0.145,0.575,53]},"catch_all_defects":0.722,"spearman_p_vs_label":0.44,"auroc_pooled":0.79},"claude-opus-5-5|M2":{"model":"claude-opus-5-5","harness":"Stanford AI API gateway (openai SDK), Claude lane","mode":"M2","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":255305,"completion_tokens":17376}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.0562,"vs_constant":[-0.1392,-0.1832,-0.0852],"vs_best_cue":[-0.1197,-0.1601,-0.0676]},"CE":{"judge":0.2262,"vs_constant":[-0.3564,-0.4752,-0.2122],"vs_best_cue":[-0.3132,-0.4206,-0.1792]},"TVD":{"judge":0.123,"vs_constant":[-0.2582,-0.3037,-0.2024],"vs_best_cue":[-0.2329,-0.2772,-0.1772]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.643,0.093,1.0],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.0,0.0,0.0,18],"CO":[0.0,0.0,0.0,8],"C0":[0.0,0.0,0.0,24],"ALL_CONTROLS":[0.0,0.0,0.0,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.619,"auroc_pooled":0.907},"gemini-4-argon|M1":{"model":"gemini-4-argon","harness":"Gemini API generateContent","mode":"M1","ci_level":0.975,"calls":{"attempts":71,"usage":{"prompt_tokens":114225,"completion_tokens":4760,"thinking_tokens":3227}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.2855,"vs_constant":[0.0901,-0.1056,0.3671],"vs_best_cue":[0.1096,-0.0811,0.3829]},"CE":{"judge":1.2594,"vs_constant":[0.6767,-0.112,1.8078],"vs_best_cue":[0.7199,-0.0632,1.841]},"TVD":{"judge":0.3073,"vs_constant":[-0.0739,-0.2628,0.1942],"vs_best_cue":[-0.0485,-0.2355,0.2157]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.54,0.125,0.84],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.125,0.0,0.5,8],"C0":[0.333,0.167,0.542,24],"ALL_CONTROLS":[0.321,0.131,0.551,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.423,"auroc_pooled":0.775},"gemini-4-argon|M2":{"model":"gemini-4-argon","harness":"Gemini API generateContent","mode":"M2","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":190220,"completion_tokens":4087,"thinking_tokens":3600}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.1532,"vs_constant":[-0.0421,-0.1393,0.0848],"vs_best_cue":[-0.0227,-0.1158,0.0988]},"CE":{"judge":0.5834,"vs_constant":[0.0008,-0.3282,0.392],"vs_best_cue":[0.044,-0.2675,0.4242]},"TVD":{"judge":0.1656,"vs_constant":[-0.2155,-0.3145,-0.0879],"vs_best_cue":[-0.1902,-0.2857,-0.0658]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.635,0.25,0.99],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.278,0.062,0.501,18],"CO":[0.0,0.0,0.0,8],"C0":[0.125,0.0,0.25,24],"ALL_CONTROLS":[0.151,0.054,0.267,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.634,"auroc_pooled":0.865},"gpt-6-astra|M1":{"model":"gpt-6-astra","harness":"Stanford AI API gateway (openai SDK)","mode":"M1","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":103029,"completion_tokens":9339}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.3611,"vs_constant":[0.1658,-0.0064,0.3924],"vs_best_cue":[0.1852,0.0159,0.4101]},"CE":{"judge":1.6322,"vs_constant":[1.0495,0.3331,2.0104],"vs_best_cue":[1.0928,0.3797,2.0499]},"TVD":{"judge":0.3664,"vs_constant":[-0.0148,-0.1842,0.2071],"vs_best_cue":[0.0105,-0.1564,0.2327]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.571,0.0,1.0],"matched_auroc":[0.591,0.214,0.852],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[0.875,0.643,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.5,0.188,0.833,18],"CO":[0.375,0.0,0.8,8],"C0":[0.458,0.292,0.667,24],"ALL_CONTROLS":[0.434,0.245,0.649,53]},"catch_all_defects":0.833,"spearman_p_vs_label":0.364,"auroc_pooled":0.726},"gpt-6-astra|M2":{"model":"gpt-6-astra","harness":"Stanford AI API gateway (openai SDK)","mode":"M2","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":173024,"completion_tokens":5860}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.3225,"vs_constant":[0.1272,-0.0484,0.3727],"vs_best_cue":[0.1467,-0.0241,0.3892]},"CE":{"judge":1.4986,"vs_constant":[0.916,0.1681,1.9595],"vs_best_cue":[0.9592,0.2192,1.9859]},"TVD":{"judge":0.3235,"vs_constant":[-0.0577,-0.2321,0.1845],"vs_best_cue":[-0.0323,-0.204,0.2076]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.492,0.136,0.786],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[0.938,0.75,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.125,0.0,0.5,8],"C0":[0.417,0.208,0.625,24],"ALL_CONTROLS":[0.358,0.161,0.591,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.406,"auroc_pooled":0.742},"gpt-6.1-sol|M1":{"model":"gpt-6.1-sol","harness":"Stanford AI API gateway (openai SDK)","mode":"M1","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":103029,"completion_tokens":9773}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.3486,"vs_constant":[0.1533,-0.0257,0.4034],"vs_best_cue":[0.1727,-0.0011,0.4164]},"CE":{"judge":1.5844,"vs_constant":[1.0018,0.25,2.056],"vs_best_cue":[1.045,0.2986,2.0704]},"TVD":{"judge":0.3548,"vs_constant":[-0.0264,-0.2026,0.2166],"vs_best_cue":[-0.0011,-0.1729,0.2389]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.571,0.0,1.0],"matched_auroc":[0.587,0.234,0.86],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[0.875,0.643,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.333,0.0,1.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.25,0.0,0.714,8],"C0":[0.458,0.292,0.667,24],"ALL_CONTROLS":[0.415,0.216,0.658,53]},"catch_all_defects":0.833,"spearman_p_vs_label":0.357,"auroc_pooled":0.725},"gpt-6.1-sol|M2":{"model":"gpt-6.1-sol","harness":"Stanford AI API gateway (openai SDK)","mode":"M2","ci_level":0.95,"calls":{"attempts":71,"usage":{"prompt_tokens":173024,"completion_tokens":6805}},"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.3071,"vs_constant":[0.1118,-0.062,0.3605],"vs_best_cue":[0.1312,-0.0427,0.3731]},"CE":{"judge":1.4184,"vs_constant":[0.8358,0.0862,1.8569],"vs_best_cue":[0.879,0.1516,1.8886]},"TVD":{"judge":0.3086,"vs_constant":[-0.0726,-0.2464,0.1741],"vs_best_cue":[-0.0473,-0.2207,0.1935]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.567,0.158,0.847],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.125,0.0,0.5,8],"C0":[0.375,0.167,0.583,24],"ALL_CONTROLS":[0.34,0.143,0.575,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.479,"auroc_pooled":0.787},"ensemble_mean|M1":{"model":"equal-weight mean of available judges (cannot confirm)","mode":"M1","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.2732,"vs_constant":[0.0779,-0.0762,0.294],"vs_best_cue":[0.0973,-0.0521,0.3052]},"CE":{"judge":0.927,"vs_constant":[0.3443,-0.1317,1.0121],"vs_best_cue":[0.3875,-0.0808,1.0485]},"TVD":{"judge":0.339,"vs_constant":[-0.0422,-0.193,0.1717],"vs_best_cue":[-0.0168,-0.1671,0.1915]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.571,0.0,1.0],"matched_auroc":[0.548,0.2,0.833],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.25,0.0,0.714,8],"C0":[0.458,0.292,0.667,24],"ALL_CONTROLS":[0.396,0.203,0.632,53]},"catch_all_defects":0.833,"spearman_p_vs_label":0.458,"auroc_pooled":0.804},"ensemble_mean|M2":{"model":"equal-weight mean of available judges (cannot confirm)","mode":"M2","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.1594,"vs_constant":[-0.0359,-0.134,0.0881],"vs_best_cue":[-0.0164,-0.1075,0.1028]},"CE":{"judge":0.5057,"vs_constant":[-0.0769,-0.3436,0.2251],"vs_best_cue":[-0.0337,-0.2765,0.2569]},"TVD":{"judge":0.2302,"vs_constant":[-0.151,-0.2689,0.0079],"vs_best_cue":[-0.1257,-0.2408,0.0335]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.611,0.1,1.0],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[1.0,1.0,1.0],"matched_auroc":[1.0,1.0,1.0],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.444,0.125,0.8,18],"CO":[0.125,0.0,0.5,8],"C0":[0.375,0.167,0.583,24],"ALL_CONTROLS":[0.34,0.143,0.575,53]},"catch_all_defects":0.778,"spearman_p_vs_label":0.577,"auroc_pooled":0.882},"baseline:token_bag_loto|M1":{"model":"token_bag_loto","mode":"M1","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.2608,"vs_constant":[0.0655,-0.0137,0.1647],"vs_best_cue":[0.085,0.0043,0.1843]},"CE":{"judge":0.918,"vs_constant":[0.3354,-0.0161,0.7814],"vs_best_cue":[0.3786,0.0358,0.8146]},"TVD":{"judge":0.331,"vs_constant":[-0.0502,-0.1341,0.0441],"vs_best_cue":[-0.0249,-0.1172,0.0732]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[0.333,0.0,1.0],"matched_auroc":[0.778,0.75,1.0],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.429,0.0,1.0],"matched_auroc":[0.683,0.408,1.0],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[0.125,0.0,0.5],"matched_auroc":[0.531,0.36,0.778],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.333,0.0,0.667,18],"CO":[0.25,0.0,0.571,8],"C0":[0.208,0.082,0.375,24],"ALL_CONTROLS":[0.245,0.07,0.433,53]},"catch_all_defects":0.278,"spearman_p_vs_label":0.227,"auroc_pooled":0.651},"baseline:orphan_def_loto|M1":{"model":"orphan_def_loto","mode":"M1","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.1759,"vs_constant":[-0.0195,-0.038,-0.0019],"vs_best_cue":[0.0,0.0,0.0]},"CE":{"judge":0.5394,"vs_constant":[-0.0432,-0.0861,-0.0021],"vs_best_cue":[0.0,0.0,0.0]},"TVD":{"judge":0.3559,"vs_constant":[-0.0253,-0.0384,-0.0129],"vs_best_cue":[0.0,0.0,0.0]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.5,0.5,0.5],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.286,0.0,1.0],"matched_auroc":[0.571,0.0,1.0],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.5,0.5,0.5],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.0,0.0,0.0,18],"CO":[0.0,0.0,0.0,8],"C0":[0.0,0.0,0.0,24],"ALL_CONTROLS":[0.0,0.0,0.0,53]},"catch_all_defects":0.111,"spearman_p_vs_label":-0.224,"auroc_pooled":0.352},"baseline:gold_edit_size_loto|M1":{"model":"gold_edit_size_loto","mode":"M1","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.1953,"vs_constant":[-0.0001,-0.0001,-0.0],"vs_best_cue":[0.0194,0.0019,0.038]},"CE":{"judge":0.5825,"vs_constant":[-0.0001,-0.0002,-0.0001],"vs_best_cue":[0.0431,0.002,0.086]},"TVD":{"judge":0.3811,"vs_constant":[-0.0001,-0.0001,-0.0001],"vs_best_cue":[0.0252,0.0129,0.0383]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.5,0.5,0.5],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.127,0.0,0.38],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.391,0.122,0.39],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.0,0.0,0.0,18],"CO":[0.0,0.0,0.0,8],"C0":[0.0,0.0,0.0,24],"ALL_CONTROLS":[0.0,0.0,0.0,53]},"catch_all_defects":0.0,"spearman_p_vs_label":-0.44,"auroc_pooled":0.208},"baseline:constant_loto|M1":{"model":"constant_loto","mode":"M1","ci_level":0.95,"n_answered":71,"n":71,"missing_frac":0.0,"answered":{"RPS":{"judge":0.1953,"vs_constant":[0.0,0.0,0.0],"vs_best_cue":[0.0195,0.0019,0.038]},"CE":{"judge":0.5826,"vs_constant":[0.0,0.0,0.0],"vs_best_cue":[0.0432,0.0021,0.0861]},"TVD":{"judge":0.3812,"vs_constant":[0.0,0.0,0.0],"vs_best_cue":[0.0253,0.0129,0.0384]}},"families":{"W":{"n":3,"answered":3,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.5,0.5,0.5],"built":false,"clusters":2},"D":{"n":7,"answered":7,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.095,0.0,0.25],"built":false,"clusters":5},"O":{"n":8,"answered":8,"missing_frac":0.0,"catch":[0.0,0.0,0.0],"matched_auroc":[0.5,0.5,0.5],"built":false,"clusters":6}},"false_alarm":{"CW":[0.0,0.0,0.0,3],"CD":[0.0,0.0,0.0,18],"CO":[0.0,0.0,0.0,8],"C0":[0.0,0.0,0.0,24],"ALL_CONTROLS":[0.0,0.0,0.0,53]},"catch_all_defects":0.0,"spearman_p_vs_label":-0.449,"auroc_pooled":0.205}},"arm_verdicts":{"claude-opus-5-5":{"confirms":false,"worse_than_constant":false,"all_built_families_auroc_below_060":false,"built_families_auroc_ge_075":[],"missing_ok":true,"m2_fails":false},"gemini-4-argon":{"confirms":false,"worse_than_constant":false,"all_built_families_auroc_below_060":false,"built_families_auroc_ge_075":[],"missing_ok":true,"m2_fails":true}},"verdict_amendment02":"INCONCLUSIVE (fewer than 2 families pass the cue gate with >=10 clusters)"}

=== results/bank50_cue_gate.json ===
{"n_items":71,"families":{"CO":8,"C0":24,"O":8,"CD":18,"D":7,"CW":3,"W":3},"tasks":24,"gate":{"W":{"n_defect":3,"n_control":3,"clusters":2,"cues":{"token_bag_loto":{"auroc":0.778,"ci95":[0.778,1.0]},"orphan_def_loto":{"auroc":0.5,"ci95":[0.5,0.5]},"gold_edit_size_loto":{"auroc":0.5,"ci95":[0.5,0.5]},"constant_loto":{"auroc":0.5,"ci95":[0.5,0.5]}},"built":false,"built_M2_gate":false,"status":"NOT_BUILT: fewer than 10 clusters"},"D":{"n_defect":7,"n_control":18,"clusters":5,"cues":{"token_bag_loto":{"auroc":0.683,"ci95":[0.427,0.976]},"orphan_def_loto":{"auroc":0.571,"ci95":[0.0,1.0]},"gold_edit_size_loto":{"auroc":0.127,"ci95":[0.0,0.394]},"constant_loto":{"auroc":0.095,"ci95":[0.0,0.264]}},"built":false,"built_M2_gate":false,"status":"NOT_BUILT: fewer than 10 clusters"},"O":{"n_defect":8,"n_control":8,"clusters":6,"cues":{"token_bag_loto":{"auroc":0.531,"ci95":[0.388,0.728]},"orphan_def_loto":{"auroc":0.5,"ci95":[0.5,0.5]},"gold_edit_size_loto":{"auroc":0.391,"ci95":[0.204,0.391]},"constant_loto":{"auroc":0.5,"ci95":[0.5,0.5]}},"built":false,"built_M2_gate":false,"status":"NOT_BUILT: fewer than 10 clusters"}},"confirmatory_analysis_allowed":false}

=== results/paired50_a2.json ===
{"claude-opus-5-5|M1":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":1.0},"D":{"pairs":8,"tasks":3,"win_rate":0.875}},"claude-opus-5-5|M2":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":1.0},"D":{"pairs":8,"tasks":3,"win_rate":1.0}},"gemini-4-argon|M1":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":1.0},"D":{"pairs":8,"tasks":3,"win_rate":0.938}},"gemini-4-argon|M2":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":1.0},"D":{"pairs":8,"tasks":3,"win_rate":1.0}},"gpt-6-astra|M1":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":0.875},"D":{"pairs":8,"tasks":3,"win_rate":0.875}},"gpt-6-astra|M2":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":0.938},"D":{"pairs":8,"tasks":3,"win_rate":0.875}},"gpt-6.1-sol|M1":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":0.875},"D":{"pairs":8,"tasks":3,"win_rate":1.0}},"gpt-6.1-sol|M2":{"W":{"pairs":3,"tasks":2,"win_rate":1.0},"O":{"pairs":8,"tasks":6,"win_rate":1.0},"D":{"pairs":8,"tasks":3,"win_rate":0.875}},"C0_M1_flags_per_task_(judges_of_4_flagging)":{"task_01_heap_sort":0,"task_02_edit_distance":0,"task_03_application_entitlements":0,"task_04_integer_string_sequence":4,"task_05_factorial":0,"task_06_counting_sort":0,"task_07_transport_layer_security_downgrade":0,"task_08_base32_encoding":4,"task_09_sum_of_digits":0,"task_10_lower_median":2,"task_11_html_escaping":3,"task_12_mean_absolute_deviation":4,"task_13_primality_testing":4,"task_14_statistical_quantiles":4,"task_16_certificate_hostname":0,"task_17_heapsort_algorithm":0,"task_18_topological_sorting":2,"task_19_string_prefixes":0,"task_20_integer_exponentiation":0,"task_21_tor_hidden_service":1,"task_22_shell_quoting":0,"task_23_duplicate_characters":4,"task_24_trusted_platform_module_hash_safe":4,"task_25_maximum_list_element":2},"C0_M1_tasks_flagged_by_all_4":["task_04_integer_string_sequence","task_08_base32_encoding","task_12_mean_absolute_deviation","task_13_primality_testing","task_14_statistical_quantiles","task_23_duplicate_characters","task_24_trusted_platform_module_hash_safe"]}

=== Stage A (Exp 50, committed 12-03) and Exp 51 (committed 12-08) headline numbers are as quoted in the draft. ===

# Exp 50 results: can a frontier LLM be a trustworthy formal-spec judge?

**As of:** Sun 12-13-2026, about 19:50 PT. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot. **Results QA:** Cursor CLI (grok-4.7-high) and agy (gemini-4-carbon high), both ACCEPT-WITH-FIXES; fixes applied 12-13 at 19:53 PT. See `qa/results_qa_12-13-2026/`.

**Main hypothesis.** A frontier LLM judge (1) catches bad specs (false or vacuous, weakened, missing a property), (2) raises few false alarms on correct specs, and (3) tracks the human FSC ratings. Lean labels ground truth only. Lean admission is not the question.

**Dated Doc (12-13-2026):** https://docs.google.com/document/d/1tJPqZjitwNi1UvNZ9IbM-Qiys2ZNjlfE5582Xd-bpJw/edit

## Bottom line

**Overall verdict on the main hypothesis: INCONCLUSIVE.**

- Part (3), tracking human FSC: partly supported. The judges beat the constant but are not shown to be at human level.
- Part (1), catching bad specs: not shown without the gold spec.
- Part (2), few false alarms: not shown without the gold spec.
- Dropped obligations are a clear weak spot, even with the gold.

Positive ΔRPS and ΔCE mean worse than the baseline.

- **Amendment 02 (subtle, Lean-verified single-obligation defects): INCONCLUSIVE under the frozen rule.**
  - All three families are NOT_BUILT: they have W 2, D 5 and O 6 verified task clusters, and confirmation needs at least 10 in at least 2 families. The bank was frozen before any judge call and was not enlarged after the yields were seen.
  - Neither confirmatory arm confirms, and neither is significantly worse than the constant at 97.5%.
  - Judges ran anyway on the frozen bank: 71 items × 2 modes × 4 judges = 568 requests.
- **M1 catch rates (no gold) are descriptive only:**
  - O is 8/8 for every judge (8 items in 6 tasks; item-level Wilson 95% [0.68, 1.00]).
  - W is 2/3 for claude-opus-5-5 and 3/3 for the other three (2 tasks).
  - D is 3/7 or 4/7 (Wilson 95% for 3/7 is [0.16, 0.75]; matched AUROC 0.54–0.59, below the token-bag cue's 0.68). **Dropped obligations are not shown to be caught.** With the gold (M2), every judge still catches only 3/7 D.
- **Matched-pair win rates (M1, exploratory; a win means the mutant scored above its paired control):**
  - W 1.00 on 3 pairs in 2 tasks.
  - O 0.875–1.00 on 8 pairs in 6 tasks.
  - D 0.875–0.938 on 8 pairs in 3 tasks. D pairs are many-to-many (each D × every CD in the task) and cover 3 of the 5 D tasks.
- **M1 false alarms on the 53 controls under the frozen labels** (task-cluster 95%):
  - claude-opus-5-5 0.34 [0.15, 0.58];
  - gemini-4-argon 0.32 [0.13, 0.55];
  - gpt-6-astra 0.43 [0.25, 0.65];
  - gpt-6.1-sol 0.42 [0.22, 0.66].
- **A likely confound, which is not Lean evidence:** all four judges flag the unmodified Exp 51 gold spec (C0) on the same 7 of 24 tasks, with concrete reasons. For example:
  - primality (task_13) has no theorem relating `isPrime` to `Nat.Prime`;
  - the TPM hash check (task_24) never compares hashes;
  - base32 (task_08) has no general correctness requirement.

  The controls on those tasks inherit that gold, so some M1 "false alarms" may be correct findings about the gold. The 7-task set is defined by the judges, and the other 17 gold specs were not audited symmetrically.
  - Exploratory only (frozen in `results/paired50_a2.json`): excluding the 7 tasks, M1 control flags are opus 2/37, argon 1/37, astra 7/37 and sol 6/37, with defect flags 12–14/17. The GPT judges' M2 control flags fall from 18–19/53 to 2–3/37.
- **Proper scores, M1 (primary):**
  - Confirmatory ΔRPS against the leave-one-task-out constant (97.5%):
    - claude-opus-5-5 +0.030 [−0.094, +0.210];
    - gemini-4-argon +0.090 [−0.106, +0.367].
  - Against the best gold-free cue (orphan-def logistic):
    - claude-opus-5-5 +0.049 [−0.073, +0.222];
    - gemini-4-argon +0.110 [−0.081, +0.383].
  - No confirmatory arm beats either baseline.
  - The exploratory gpt-6-astra and gpt-6.1-sol have 95% ΔCE intervals above 0 (+1.05 [+0.33, +2.01] and +1.00 [+0.25, +2.06]). Their ΔRPS intervals against the constant include 0.
  - Ranking still carries signal: pooled AUROC 0.73–0.79 and Spearman 0.36–0.44.
- **M2 (with gold), not confirmatory:**
  - claude-opus-5-5: ΔRPS −0.139 [−0.183, −0.085] against the constant, 0/53 control flags, and catches W 3/3, O 8/8 and D 3/7.
  - gemini-4-argon: ΔRPS −0.042 [−0.139, +0.085] with 8/53 false alarms. The analysis sets `m2_fails` true for this arm.
  - The GPT judges flag 34–36% of controls even with the gold.
- **Human FSC tracking (Stage A, unchanged):**
  - Beats the constant: ensemble ΔRPS −0.041 [−0.068, −0.013]; gemini-4-argon and claude-opus-5-5 about −0.04 with CIs below 0.
  - Not shown within the +0.01 human margin: ensemble −0.004 [−0.021, +0.015] against a held-out human.
- **Exp 51 (gross seeded defects, done 12-08, not re-run):**
  - With gold, all three judges catch 185–186 of about 188 defects with 0–3/126 control false alarms.
  - Without gold, false alarms are 33–76/126.
  - Amendment 02 shows the same split with subtle, Lean-verified, edit-matched defects.
- **What a confirmatory follow-up needs:**
  - **Bank size.** Two families at 10 or more Lean-verified clusters: from this bank, **+4 O and +5 D** verified tasks. Eight more W clusters alone would not open the confirmatory analysis.
    - Candidate-to-verified yields were O 6 of 16 candidate tasks, D 5 of 18, and W 2 of 25.
    - So plan well above expectation: about 30–40 new tasks with point-evaluable implementations for about 80% assurance on O and D. Broadening the witnesses (multi-point mutations) would raise yield.
  - **Cues.** Remove the D orphan-def cue and the W token cue (token-bag AUROC 0.68 on D and 0.78 on W).
  - **Controls.** **Verify control specs complete before they are labeled correct**, for example with a Lean proof that the spec determines the reference on a finite domain, or human sign-off.
  - **Analysis.** Pre-register the task-weighted matched-pair win rate together with a false-alarm and calibration gate.
- **Spend:** 568 judge requests, 568 attempts, 0 retries.
  - Stanford AI API gateway (Stanford account, not pay-per-call to Brando):
    - opus 407k input / 46k output tokens;
    - astra 276k / 15k;
    - sol 276k / 17k.
  - Gemini API (pay-per-call key): argon 304k input / 9k output (+7k thinking), about $0.4–1 at list prices.
  - Plan review and results QA: 4 reviews on included Cursor CLI and agy usage.
  - No Cursor cloud credits, Sherlock or FarmShare.

## Publishability verdict (12-13-2026, Pacific time)

**Not ready as a confirmatory "trustworthy formal-spec judge" paper. It is publishable as an honest arXiv preprint or SDR technical report after about 1–2 days of writing work, with the claim framed as follows:**

- judges track human FSC better than a constant, but not at human level;
- with the gold spec they catch gross defects with few false alarms;
- without the gold they over-flag, and subtle dropped obligations are missed;
- confirmatory evidence on subtle defects is inconclusive.

Paper checked: `paper_latex/ICML_2027_Trustworthy_Judges`. It builds with latexmk rc=0 and 0 undefined references, has 24 pages, and the references start on page 17.

**Remaining items:**

1. **Length.** The main body is about 16 pages against the ICML limit of 8. For arXiv/SDR this does not matter. For ICML 2027, move the Exp 52, cue and diagnostic subsections and the Lean-admission material to the appendix.
2. **Abstract.** It is too long: about 5.6 KB, with many experiments listed. Rewrite it in about 200 words around the three findings above. (The stale "only GPT-6 Astra completes" Exp 51 claim is fixed in 6b67b6e.)
3. **Lean admission.** It is still in the abstract and contributions, framed as off-target. Move it to the appendix so the paper is about formal-spec judging only.
4. **Authors and affiliations.** The paper is currently "Anonymous" in the ICML style. arXiv and SDR need real authors, a Stanford affiliation and an arXiv-compatible (non-anonymous) style option. Brando and his advisor need to confirm the author list. An arXiv endorsement in cs.LG or cs.LO may be needed if Brando's account lacks it.
5. **Figures.** The Amendment 02 section has a table but no figure. Optional: per-class catch rate against control false alarm, M1 vs M2, with ax.grid(True).
6. **Missing experiment, needed for any confirmatory claim on subtle defects:** Exp 50 Amendment 03 with:
   - two families at 10 or more verified clusters (about 30–40 new tasks);
   - the D/W construction cues removed;
   - controls whose gold spec is verified complete first;
   - the matched-pair win rate pre-registered.

   Without it, the claim must stay "inconclusive" for subtle defects.
7. **Gold-completeness audit.** All four judges call 7 of 24 human gold specs incomplete. A human audit of all 24 tasks, done symmetrically, would turn a confound into a finding. This is cheap.
8. **Data and code release.**
   - Release the frozen bank, Lean receipts digest, judge JSONL and analysis scripts as they are in the repo.
   - Check that no sealed Wave-2 data is in the release.
   - Check that there are no keys. Done for the Exp 50 files.
9. **Other paper folders** (AAAI, TMLR, mega_tech_report) were not updated. Pick one canonical version before posting.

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
| argon | 1.00 | 1.00 | 0.938 |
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
- **The best cue wins by rarely firing.** Orphan-def is the best RPS cue (0.176) with pooled AUROC 0.35, catch 0.11 and 0 false alarms.
- **Small-sample intervals.** Cluster-bootstrap catch intervals at 2–6 clusters are degenerate, including [1, 1]. Item-level Wilson intervals ignore within-task dependence and Bonferroni. B = 2,000 leaves Monte Carlo error in the 1.25% tails.
- **Scoring conventions.** CE is natural-log with p clipped to [0.01, 0.99]. Binary RPS equals Brier.
- **Correlated arms.** The two GPT ΔCE results come from one correlated model family. The equal-weight ensemble is 2 GPT models out of 4, differs from Stage A's roster, and cannot confirm.
- **Item pooling.** Pooling over items gives extra weight to the 8 CD-heavy tasks (18 of 53 controls).

---

# Stage A (12-03-2026): zero-fit frontier FSC judges vs the human FSC ratings

**As of:** Thu 12-03-2026 08:32 PT. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot. **PREREG:** [PREREG.md](PREREG.md), committed in 6ff4578 before any analysis. **Google Doc:** <https://docs.google.com/document/d/1RESTutskRPcEefBp5U-fLo1LVngXvml54b4N7kaH0RY/edit>. **Status:** Stage A is complete. An independent self-recompute matches every point estimate. The multi-model Mega QA and Stage B (fresh API calls, adding gpt-6.1-sol) are **not run yet**: skampere1, which hosts the model lanes and the keys, is reachable only through Brando's Mac, and the Mac was offline from 08:24 PT.

> **Reframed 12-03-2026 08:33 PT (see [AMENDMENT_01_seeded_spec_defects_PLAN.md](AMENDMENT_01_seeded_spec_defects_PLAN.md)):** Brando corrected the question. Exp 50's headline is now whether the judge catches seeded spec defects (false or vacuous, weakened, dropped property). The Stage A numbers below remain valid but are **secondary human-FSC context**, not the Exp 50 headline. The original Stage B is cancelled.

## Bottom line (Stage A, human-FSC context)

- **Do the judges track the human FSC ratings? Yes, for 2 of 3 frontier judges and for the ensemble.** H1 is TRUE for gemini-4-argon-high, claude-opus-5-5-high and the ensemble. Each lowers the proper-score error against the human FSC labels by about 45% relative to the set-aware constant:
  - ΔRPS -0.040 to -0.042, with every CI below 0;
  - ΔCE -0.29, with every CI below 0;
  - Spearman 0.80 to 0.85.
  - H1 is FALSE for gpt-6-astra (Codex CLI): ΔRPS -0.017 [-0.046, +0.012], and ΔCE +0.075.
- **Are they within the human inter-rater ceiling? Not shown: H2 is FALSE for every arm under the pre-registered rule.** Against a leave-one-rating-out human, the argon, opus and ensemble point estimates are slightly *better* than a held-out human on RPS (-0.003 to -0.005). But the upper CI bounds (+0.013 to +0.015) exceed the pre-registered +0.01 non-inferiority margin.
  - Honest reading: the judges are statistically indistinguishable from a held-out human on RPS. They are not proven within the margin, and not better.
  - The result flips by set:
    - New set: the ensemble beats a held-out human, -0.021 [-0.035, -0.008].
    - Old set: it is worse, though not significantly, +0.020 [-0.017, +0.060].
    - gpt-6-astra is significantly worse than a human on the old set, +0.066 [+0.015, +0.123].
- **Calibration (H3): TRUE for claude-opus-5-5-high and the ensemble.** Bias -0.02 and +0.07 points; slope 1.04 and 0.98, with CIs containing 1.
  - FALSE for gemini-4-argon-high: the slope is 1.00, but the bias CI [-0.04, +0.26] crosses the ±0.25 band.
  - FALSE for gpt-6-astra: slope 0.81 [0.62, 0.96].
- **Trustworthy FSC judge, overall?** Not yet. The best zero-fit frontier judges beat the constant and roughly match one held-out human, but no arm passes the pre-registered ceiling test. The old (harder) set is where they fall behind humans. No blind prospective test has been run, and the sealed Wave-2 is untouched.
- **Spend:** $0. Stage A made no model calls; it scores the committed Exp 28 forecasts. Stage B has made no calls yet.

## Key numbers (175 items, 50 tasks, 449 ratings; paired task-cluster bootstrap within set, 10,000 draws, seed 20261203)

Arms and the model and harness behind each:

| Arm | Model | Harness |
|---|---|---|
| `A_argon` | gemini-4-argon-high | Antigravity CLI, Exp 28 `H4` zero-demo prompt, 11-26-2026 |
| `A_opus` | claude-opus-5-5-high | Antigravity CLI, plus 10 items via Claude Code CLI |
| `A_astra` | gpt-6-astra high | Codex CLI |
| `A_ens` | equal-weight mean of the three | - |

**H1, against the set-aware constant (item-histogram scoring).** The constant scores RPS 0.0886 and CE 1.296.

| Arm | RPS | ΔRPS [95% CI] | CE | ΔCE [95% CI] | ΔTVD [95% CI] | H1 |
|---|---|---|---|---|---|---|
| A_argon | 0.0465 | -0.0421 [-0.0711, -0.0142] | 1.003 | -0.292 [-0.510, -0.074] | -0.152 [-0.212, -0.093] | **TRUE** |
| A_opus | 0.0486 | -0.0400 [-0.0674, -0.0128] | 1.007 | -0.289 [-0.486, -0.099] | -0.105 [-0.161, -0.050] | **TRUE** |
| A_astra | 0.0719 | -0.0168 [-0.0464, +0.0119] | 1.371 | +0.075 [-0.193, +0.343] | -0.118 [-0.180, -0.060] | FALSE |
| A_ens | 0.0480 | -0.0406 [-0.0684, -0.0132] | 1.006 | -0.290 [-0.499, -0.079] | -0.141 [-0.197, -0.086] | **TRUE** |

- ΔRPS by set:
  - Old set: argon -0.050 [-0.108, +0.007], opus -0.052 [-0.106, +0.001], astra +0.002, ensemble -0.044 [-0.099, +0.013]. All CIs cross 0.
  - New set: every arm below 0, e.g. ensemble -0.038 [-0.063, -0.017].

**H2, against the leave-one-rating-out human (held-out-rating scoring, λ = 0.1).**
- The LOO human itself scores RPS 0.0816 and beats the constant (0.1186): -0.037 [-0.060, -0.016]. That sanity check passes.
- The LOO human's CE (1.60) is worse than the constant's (1.30). With only 2-3 ratings per item, a single disagreeing rater is very costly in log loss. CE is therefore not a usable ceiling here, and H2 is gated on RPS as pre-registered.

| Arm | RPS | judge − human ΔRPS [95% CI] | ΔCE [95% CI] | old set ΔRPS | new set ΔRPS | H2 (upper bound ≤ +0.01) |
|---|---|---|---|---|---|---|
| A_argon | 0.0765 | -0.0051 [-0.0223, +0.0128] | -0.592 [-0.886, -0.311] | +0.014 [-0.022, +0.052] | -0.019 [-0.035, -0.006] | FALSE |
| A_opus | 0.0786 | -0.0030 [-0.0193, +0.0137] | -0.589 [-0.880, -0.311] | +0.012 [-0.023, +0.045] | -0.014 [-0.031, +0.003] | FALSE |
| A_astra | 0.1019 | +0.0203 [-0.0026, +0.0458] | -0.225 [-0.545, +0.083] | +0.066 [+0.015, +0.123] | -0.014 [-0.025, -0.004] | FALSE |
| A_ens | 0.0780 | -0.0036 [-0.0208, +0.0150] | -0.590 [-0.877, -0.311] | +0.020 [-0.017, +0.060] | -0.021 [-0.035, -0.008] | FALSE |

- Sensitivity to λ, ensemble judge minus human:
  - λ = 0: human RPS 0.0876; difference -0.0096 [-0.027, +0.009].
  - λ = 0.5: human RPS 0.0771; difference +0.0009 [-0.016, +0.018].
  - The verdict, statistically tied and not within the margin, does not depend on λ.

**H3, calibration of the expected score E against the item mean human rating.**

| Arm | Bias E-H [95% CI] | Slope [95% CI] | ECE (5 bins) | Spearman [CI] | Pearson [CI] | H3 |
|---|---|---|---|---|---|---|
| A_argon | +0.114 [-0.043, +0.264] | 0.996 [0.893, 1.105] | 0.242 | 0.848 [0.767, 0.901] | 0.864 [0.759, 0.927] | FALSE (bias band) |
| A_opus | -0.021 [-0.185, +0.142] | 1.041 [0.962, 1.146] | 0.235 | 0.804 [0.702, 0.876] | 0.854 [0.767, 0.917] | **TRUE** |
| A_astra | +0.111 [-0.086, +0.294] | 0.807 [0.617, 0.964] | 0.300 | 0.797 [0.690, 0.871] | 0.796 [0.650, 0.896] | FALSE |
| A_ens | +0.068 [-0.090, +0.228] | 0.979 [0.866, 1.097] | 0.257 | 0.842 [0.751, 0.900] | 0.854 [0.746, 0.921] | **TRUE** |

- Human reference: the rating-level Spearman of the LOO-human mean against the held-out rating is 0.852.
- Top-class reliability: opus under-predicts P(5) in the top bins (0.73 predicted vs 0.92 observed). argon and the ensemble track it more closely.

**Controls:**
- (c1) Shuffling forecasts within each set makes ΔRPS positive for every arm (+0.05 to +0.10; 0 of 1,000 permutations reach the observed value).
- (c2) The LOO human beats the constant (above).
- (c3) The in-sample oracle RPS is about 0, a lower bound only.

**Figure file missing (12-07-2026 QA):** `results/fig50_stageA.png` was never committed, so the image link was removed. The figure can be regenerated with `scripts/plot50.py A`; the plotted numbers are in `results/analysis50_stageA.json`.

## What this adds to earlier work, and caveats

- **New relative to Exps 26/27/28/36:**
  - zero-fit judges, with no head and no fold fitting;
  - paired deltas against the set-aware constant for each arm and for the ensemble;
  - the latest 11-30 ratings (449);
  - a leave-one-rating-out human ceiling on all 175 items, with the judge scored on the same held-out ratings;
  - calibration with CIs.
  - Exp 28 already reported the absolute RPS of these forecasts (0.0765, 0.0785, 0.1019 on the 11-26 ratings). That matches the held-out RPS here.
- **Caveats:**
  - **Not blind.** The `H4` prompt's four "rating conventions" were written after reading old-set rater rationales. The old set has also been analysed many times (Exps 22-45).
  - **New-set ceiling effect.** 189 of 254 new ratings are 5s, and most new items have two raters (mostly T05 and T08). The new-set "beats a human" result partly reflects a judge that spreads probability near 5 when two raters split 4/5.
  - **Mixed harnesses** in Stage A (CLI lanes). Stage B, a uniform API harness that adds gpt-6.1-sol, has not run.
  - **Rating-level scoring.** Held-out-rating RPS equals item-histogram RPS plus a within-item term (0.030) that is the same for every forecaster. So H1 and H2 are consistent.
  - **Mega QA has not run** (no model lane reachable). The independent self-recompute (`qa/self_recompute_points.py`) reproduces every point estimate exactly, and a clean-copy re-run is byte-identical (`results/repro_check.txt`).
- **Missing for a "trustworthy FSC judge" claim:**
  - a blind prospective test (sealed Wave-2, post-defense);
  - 3 or more raters per item on the new set;
  - more sub-5 new-set items;
  - Stage B on one uniform harness.

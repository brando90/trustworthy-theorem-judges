# Exp 53 results: the confirmatory spec-defect test was stopped before any judge call (cue gate built 1 of 3 families); Stage B is unresolved at 24 tasks (12-14-2026, PT)

**Bottom line (revised 12-14-2026 00:50 PT after results QA; both reviewers ACCEPT-WITH-FIXES, fixes applied).**
- **Verdict: INCONCLUSIVE (not run).** The pre-registered cue gate built only 1 of 3 families (O), below the 2 required, so the confirmatory test never ran. No judge scored any Exp 53 task (114 extracted; plan QA found 14 of them overlap the 25 cs_set tasks, 5 byte-identical, so about 100 are genuinely new).
- **Verified clusters (Lean-validated frozen bank, all / primary):** W 16 / 15, D 29 / 26, O 35 / 31 (O = token-matched O2 rebuild). The ≥ 10-per-family target is met numerically, but the bank failed the cue gate.
- **Frozen pre-registered gate (primary set, best listed cue matched win; bar ≤ 0.65):** W token bag 0.867 → NOT BUILT; D token bag 1.000 and char length 1.000 → NOT BUILT; O best cue 0.500 (token bag 0.435) → BUILT.
- **Post-review pattern parsers (added after plan QA, not pre-registered; read only the candidate Lean file, no Python, no gold), within-task matched win:**
  - Exp 53 frozen bank: W guard gap **1.000 [1.000, 1.000]** (16 tasks), O offset strength **1.000 [1.000, 1.000]** (35), D declaration count **0.983 [0.944, 1.000]** (29). Bootstrap B = 2,000 for these parser rows (deviation from 10,000; logged).
  - Exp 50 Amendment 02 bank: W 1.000 (2 tasks), O 0.958 [0.875, 1.000] (6), but **D only 0.700 [0.500, 1.000] (5 tasks, 11 pairs): Amendment 02 D is not locally checkable by these parsers.**
  - Scope: this holds for within-task pairs of these edit templates. Cross-task AUROC of the same parsers is only 0.65 (O strength 0.648, D declarations 0.653).
- So on the Exp 53 bank, matched-pair "detection" in W, O and D cannot show that a judge checks a spec against its program: a program-free parser already reaches 0.98–1.00.
- **Stage B** (exploratory, pre-registered in `PREREG_STAGE_B.md`; 213 calls, Stanford AI API gateway, included usage) re-scored the 71 Amendment 02 items with executable bodies stubbed and no Python ("code-body-blind" M0s), against the existing M1 scores (Python + full Lean).
  - **Pre-specified reading: "unresolved at 24 tasks" for all three models, on matched win and on RPS.**
    - claude-opus-5-5: M0s win 0.907 [0.781, 1.000] meets ≥ 0.85, but paired M1 − M0s win −0.009 [−0.158, +0.118] has upper bound > 0.10. Paired ΔRPS −0.052 [−0.128, +0.024] includes 0.
    - gpt-6-astra: M0s win 0.755 < 0.85; paired win −0.005 [−0.179, +0.162]; paired ΔRPS −0.128 [−0.267, +0.019].
    - gpt-6.1-sol: M0s win 0.764 < 0.85; paired win +0.069 [−0.1125, +0.2375]; paired ΔRPS −0.151 [−0.312, +0.019].
  - Directional, not significant (post-hoc, requested by QA): stubbing the program raises false alarms on the 53 controls. Paired M1 − M0s false-alarm rate: Opus −0.13 [−0.32, +0.02], Astra −0.21 [−0.42, 0.00], Sol −0.25 [−0.49, 0.00] (`results/stageB_fa_paired.json`, B = 10,000). No mechanism claim is made.
  - Astra and Sol lose to the leave-one-task-out constant on cross-entropy in both modes (all ΔCE intervals lie above 0), and Astra M1 also on RPS: ΔRPS +0.166 [+0.00034, +0.389].

Links: PREREG `PREREG.md` (Amendment 01 at the end); `PREREG_STAGE_B.md`; plan QA `PLAN_QA_12-13-2026.md`; v2 design `DESIGN_V2.md`; gold audit `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 1. Pre-registered metrics (Stage B, M1 vs M0s; RPS/CE first, then win, AUROC and Spearman)

Shared settings:
- **Items:** 71 Exp 50 Amendment 02 items on 24 cs_set tasks, already judged in M1 on 12-13, so no new task was used.
- **Bootstrap:** task-cluster, B = 10,000, seed 20261213, 95% intervals. Δ is the judge minus the leave-one-task-out constant; negative is better.
- **Models and harness:** claude-opus-5-5, gpt-6-astra and gpt-6.1-sol via the Stanford AI API gateway (stdlib streaming HTTP) on skampere1. One call per item per mode, 0 retries needed, 0 missing.

| judge | mode | ΔRPS vs constant | ΔCE vs constant | matched win (W/D/O pooled) | win W / D / O | catch W / D / O | false alarm (53 controls) | AUROC | pair tie rate |
|---|---|---|---|---|---|---|---|---|---|
| claude-opus-5-5 | M1 (Python + full Lean) | +0.030 [−0.079, +0.171] | +0.077 [−0.197, +0.426] | 0.898 [0.775, 1.000] | 1.00 / 0.65 / 1.00 | 2/3, 3/7, 8/8 | 0.34 [0.13, 0.57] | 0.790 | 0.18 |
| claude-opus-5-5 | M0s (stubs, no Python) | +0.082 [−0.040, +0.224] | +0.195 [−0.112, +0.550] | 0.907 [0.781, 1.000] | 1.00 / 0.73 / 1.00 | 3/3, 4/7, 8/8 | 0.47 [0.25, 0.68] | 0.851 | 0.09 |
| gpt-6-astra | M1 | +0.166 [+0.00034, +0.389] | +1.050 [+0.330, +1.991] | 0.750 [0.583, 0.909] | 1.00 / 0.60 / 0.83 | 3/3, 4/7, 8/8 | 0.43 [0.24, 0.64] | 0.726 | 0.27 |
| gpt-6-astra | M0s | +0.294 [+0.126, +0.485] | +1.684 [+0.947, +2.472] | 0.755 [0.588, 0.917] | 0.63 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.64 [0.42, 0.83] | 0.714 | 0.41 |
| gpt-6.1-sol | M1 | +0.153 [−0.030, +0.395] | +1.002 [+0.219, +2.013] | 0.833 [0.688, 0.964] | 1.00 / 0.80 / 0.83 | 3/3, 4/7, 8/8 | 0.42 [0.20, 0.65] | 0.725 | 0.23 |
| gpt-6.1-sol | M0s | +0.305 [+0.136, +0.499] | +1.713 [+0.975, +2.506] | 0.764 [0.611, 0.917] | 0.75 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.66 [0.44, 0.85] | 0.723 | 0.41 |

Paired M1 − M0s, same items:

| judge | Δ win | Δ RPS | Spearman(M1, M0s) |
|---|---|---|---|
| claude-opus-5-5 | −0.009 [−0.158, +0.118] | −0.052 [−0.128, +0.024] | 0.81 |
| gpt-6-astra | −0.005 [−0.179, +0.162] | −0.128 [−0.267, +0.019] | 0.78 |
| gpt-6.1-sol | +0.069 [−0.1125, +0.2375] | −0.151 [−0.312, +0.019] | 0.61 |

The gold-free parsers on the same M0s strings score W 1.000, O 0.958 and D 0.70. TVD does not apply to binary labels.

Units: catch counts are items with p ≥ 0.5 among defect items (W 3, D 7, O 8 items); matched win is task-weighted over within-task pairs (W 3, D 11, O 8 pairs; D pairs with CD, else with the unmodified gold C0, as in Amendment 02). Half-values print rounded half-up (Astra M0s win W 0.625 → 0.63, Opus M0s win D 0.725 → 0.73).

Post-hoc paired false-alarm difference (M1 − M0s, 53 controls, p ≥ 0.5, B = 10,000; `scripts/stageB_fa_paired53.py`): Opus −0.132 [−0.322, +0.020], Astra −0.208 [−0.417, 0.000], Sol −0.245 [−0.491, 0.000].

## 2. Bank, clusters and the pre-registered cue gate (no model)

- **Source tasks and validation:** 114 VeriBench tasks extracted from the easy, HumanEval and realcode splits. Plan QA (agy) found 14/114 overlap the 25 cs_set tasks (5 byte-identical normalized Lean files), violating the PREREG cs_set-disjoint rule; by task name, up to 9 frozen-bank tasks are topic-level near-duplicates of cs_set tasks (e.g. MyFactorial, MySumDigits, is_prime, string_sequence, shlex_quote). Not re-checked byte-wise here. Lean 4.22.0 on skampere1 CPU; per-task logs and receipts are in `results/lean_receipts53/` and `results/validated_parts/`.
- **Frozen bank** (`results/bank53_frozen.json`): 203 items on 46 tasks (easy 45, HumanEval 27, realcode 8 defect items). The other 68 tasks yielded no Lean-verified defect.
- **Verified task clusters, all / primary:** W 16 / 15, D 29 / 26, O 35 / 31. O uses the O2 token-matched rebuild. This meets the brief's target of ≥ 10 in each family numerically.
- **Pre-registered gate (primary set):**
  - W NOT BUILT: token bag matched win 0.867.
  - D NOT BUILT: token bag 1.000, char length 1.000, Prop-def count 0.904.
  - O BUILT: every listed cue ≤ 0.65; token bag 0.435 on the 31 primary tasks and 0.500 on all 35 validated tasks (liblinear LOTO). (Earlier drafts and the paper said 0.54; that was a pre-freeze number and is corrected.)
- **Gate outcome:** confirmatory analysis is not allowed (fewer than 2 BUILT families). Separately, the post-review pattern parsers (`results/pattern_baselines53.json`) reach 0.98–1.00 on all three Exp 53 families. On the frozen gate alone an oracle could still have cleared W (1 − 0.867) and O (1 − 0.500); only D's listed cues sat at 1.000.

## 3. Gold-completeness audit (Lean point mutants; no human audit has happened)

| set | COMPLETE_ON_POINT_MUTANTS | UNDETERMINED | INCOMPLETE_WITNESS |
|---|---|---|---|
| Exp 53 new tasks (114) | 74 | 36 | 4 |
| Amendment 02 tasks (24) | 17 | 7 | 0 |

- **The audit recovers 0 of the 7 golds the Amendment 02 judges flagged.** Tasks 13, 23 and 24 come out COMPLETE; tasks 04, 08, 12 and 14 come out UNDETERMINED.
- Cursor's validation bar was ≥ 5/7, so this point-mutant audit is too weak to define "correct gold". Mutants like `output + 1` or `0` cannot reveal a missing relation, such as `isPrime` never being tied to `Nat.Prime`.
- **For a human to confirm:** the 4 INCOMPLETE_WITNESS new tasks (easy__10_MyEvenSumParity, easy__31_count_even_digits, humaneval_15_string_sequence, humaneval_44_change_base) and the 7 Amendment 02 judge-flagged tasks. The list with witnesses is in `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 4. QA consensus

**Plan QA round 1 (Exp 53 bank): NO-GO from both reviewers.** Both found:
- W perfectly separated by the guard gap;
- O separated by edit tokens or the `+ 1` shape;
- D separated by declaration counts.

Cursor also asked for:
- kernel proofs for the CW/CD controls;
- primary set = COMPLETE only;
- validating the audit on the 7 known bad golds;
- `decide`-only O labels;
- a single Opus arm.

agy also found:
- witnesses at inputs where `Pre` is false;
- `*_func`/`*_imp` twins;
- ignored `def Post` bundles;
- 14/114 tasks overlapping cs_set.

The agy review was partial because of a print timeout.

**Plan QA round 2:**
- **v2 crossed 2×2: REDESIGN (both).** The program–spec token-agreement interaction is a two-text cue at ceiling. Completeness cannot be crossed.
- **Option B / Stage B: RUN (both)**, with fixes, all applied.

**Disagreement:** scope only. Cursor said stop and pre-register later; agy said fixable tonight. We made no judge calls on Exp 53 items and ran only the CPU work plus Stage B.

**Results QA (12-14-2026 00:01–00:10 PT; prompt and both reviews in `qa/results_qa_12-14-2026/`):** Cursor CLI `grok-4.7-high` ACCEPT-WITH-FIXES; agy `gemini-4-carbon` high effort ACCEPT-WITH-FIXES. Consensus:
- the "INCONCLUSIVE (not run)" verdict is right;
- the first draft's Stage B wording ("ranks just as well without the program", "the program mainly lowers false alarms") overrode the pre-specified "unresolved at 24 tasks" reading → replaced;
- add Amendment 02 D = 0.70 (not locally checkable); separate the frozen gate from the post-review parsers; drop the "even an oracle cannot pass" line;
- print Astra M1 ΔRPS and Sol paired win at full precision; define the catch units.

agy-only fixes applied: 114 → about 100 genuinely new tasks; O token bag 0.54 → 0.435 / 0.500; paper abstract ">99% of D pairs" (unvalidated proposals) → 98.3% on 29 Lean-validated tasks; paired false-alarm CIs computed.

**Deviations logged (agy):**
- (a) 14/114 tasks are not cs_set-disjoint;
- (b) `validate_bank53.py` skipped `def Post` bundle theorems, and `bank53_cue_gate.json` kept 36 UNDETERMINED tasks in the primary set instead of the QA-consensus COMPLETE-only set;
- (c) `stageB_strip53.py` left executable `instance` bodies (Rat helpers / Decidable in task_14_statistical_quantiles), and M0s keeps task-identifying names;
- (d) the pattern-parser bootstrap uses B = 2,000, not 10,000.

None of these changes the verdict. Fix (b) and (c) before any reuse in v2.

**Disagreement:** none on the verdict. agy additionally asked to scope "locally checkable" to within-task template pairs (done).

## 5. Spend (exact)

- **Gemini API (pay-per-call):** $0.00 for Exp 53. No Gemini call was made.
- **Correction for Exp 50 Amendment 02:** gemini-4-argon used 142 calls, 304,445 input, 8,847 output and 6,827 thinking tokens. That is **$1.53** at the $4 / $20 per 1M list price, not the $0.4–1 reported earlier.
- **Stanford AI API gateway** (included usage): 213 calls, 213 attempts:
  - Opus: 100,534 input / 27,008 output tokens;
  - Astra: 65,997 / 6,717;
  - Sol: 65,997 / 7,757.
- **Smoke test:** 3 Opus calls, included in the 213 above (resumed).
- **QA:** Cursor CLI and agy on Brando's Mac, included usage. 6 reviews (4 plan, one partial; 2 results).
- **Compute:** skampere1 CPU for the Lean labels. No Cursor cloud, Sherlock, FarmShare or Llama 4.

## 6. What this means for the project hypothesis

- Part 3 (human ratings, Exp 50 Stage A) is unchanged: judges beat the constant but are not shown to be within the human margin.
- Parts 1–2 (spec-defect detection with few false alarms) remain **INCONCLUSIVE**. On the Exp 53 bank, all three single-site families are solved by a program-free parser (0.98–1.00), so they cannot test it. On Amendment 02, W and O are parser-solvable, and D (0.70) is not, but D has only 5 clusters and judges catch 3–4 of 7.
- A valid test needs the defect and the control to share both the edit and the surface. The crossed design is the candidate, but QA says it still needs a new S′ generator and an aligner baseline (`DESIGN_V2.md`).

## 7. Paper status (12-14-2026 00:45 PT)

- **Canonical folder:** `paper_latex/ICML_2027_Trustworthy_Judges/`. It is the only draft that carries every experiment section (Exp 50 Stage A, Amendment 02, Exp 51, 52, 53) and builds cleanly. The AAAI, TMLR and tech-report folders are older snapshots.
- **Done:** honest abstract; Lean-admission material in the appendix; bad-spec figure (`fig:badspec`); Sec. `sec:e53` updated with the frozen-bank parser row, the gate, the Amendment 02 D caveat and Stage B "unresolved at 24 tasks". Build: latexmk rc = 0, 25 pages, 0 undefined references or citations. Authors stay "Anonymous".
- **Left before arXiv or Stanford SDR:**
  - real author list and affiliation (Brando plus advisor), and a possible arXiv endorsement;
  - a human audit of the gold specs (`GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`; no human audit has happened);
  - a release check for sealed or held-out data;
  - one final read-through QA of the PDF.
- **Framing for submission:** a negative or methods paper. Judges beat a constant on human FSC ratings; with the gold spec they catch gross defects with few false alarms; synthetic single-site defect benchmarks are parser-solvable, so they cannot certify a spec judge. Not a confirmatory "trustworthy judge" claim.

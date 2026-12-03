# Exp 50 PREREG: do zero-fit frontier judges of formal spec coverage (FSC) track the human FSC ratings, and are they within the human inter-rater ceiling?

**Dated:** Thu 12-03-2026, written 08:27-08:40 PT and committed to `main` before any analysis of the Exp 50 metrics and before any new model call. **Owner:** Trustworthy AI Judges For VB (AGI) Grok Bot. **Approved by:** Brando, 12-03-2026 08:22 PT (run Exp 50 now). **Claim:** agent-sync `assistants/experiment-claims.md` row "Exp 50".

**TLDR:** Exps 46/47 scored judges on Lean admission, which is not the goal. Exp 50 asks the real question: does a judge's forecast of the 0-5 FSC score match the human raters' FSC ratings already in this repo, and is its error no worse than a held-out human's? Proper scores (RPS, CE, TVD) come first, with 95% paired task-cluster bootstrap CIs against the set-aware constant; Spearman/Pearson are secondary.

## 1. What exists (inventory, step 1 of the brief)

- **Rubric:** `experiments/09_*/rating_task_packet/human_judgements_prompt.md`. FSC = statement coverage of the gold theorems, ordinal 0-5 (5 all gold guarantees covered; 4 mostly, 1-2 minor gaps; 3 partial, at least one important gap; 2 weak, under half; 1 no gold theorem but a relevant non-vacuous one; 0 vacuous or broken), spam deductions of up to 1 or 2 points, ties go to the lower score, checklist A-D.
- **Human ratings (latest committed snapshot, identity removed):** `experiments/27_*/data_11-30-2026/human_ratings_{old,new}_11-24-2026.csv` (the 11-30-2026 Exp 27 re-score).
  - Old set: 75 artifacts, 25 tasks, 195 ratings (exp 100/21/27 expert ratings), 2-3 per item.
  - New set: 100 artifacts (25 tasks x 4 agents, Exp 09 `native-heavy-11-11-2026`), 254 ratings, 2-3 per item, mostly raters T05 and T08. 189/254 ratings are 5s (ceiling effect).
  - Every one of the 175 items has at least 2 ratings, so a leave-one-rating-out human reference exists on all items.
  - Per-rater files: `experiments/09_*/ratings/*__native_main_*.csv` (rater ids present). Not needed here: the ceiling below is identity-free.
- **Artifacts:** new set in `experiments/09_*/rating_task_packet/main_rating_task/task_*/` (python, gold Lean, agent Lean). Old set from `vb100/.../inputs/items.jsonl` on skampere1 (Exp 28 `build_h4_bundle.py`, hash audit `experiments/28_*/results/input_hash_audit_11-26-2026.json`).
- **Prior judge-vs-human FSC work this builds on (not duplicated):**
  - Exp 22/25: distribution losses vs correlations on the 75 old outputs.
  - Exp 26: pairwise human agreement and a leave-one-rater-out (LORO) reference; T08 vs T05 one-hot RPS 0.0760, Kendall tau-b 0.5995 [0.3958, 0.7342].
  - Exp 27: calibrated F8 head, test RPS 0.075 vs constant 0.110, paired -0.035 [-0.076, +0.002] ("promising, not works").
  - Exp 28: zero-demo distributional `H4` prompt on all 175 items through three CLI lanes (gemini-4-argon-high via Antigravity, claude-opus-5-5-high via Antigravity + 10 items via Claude Code, gpt-6-astra high via Codex CLI). It reported absolute uncalibrated RPS (0.0765, 0.0785, 0.1019) against the 11-26 ratings, without a paired delta to the set-aware constant per arm, without an ensemble, and without a human ceiling.
  - Exp 36: fitted `candidate-fsc-v1` vs the one-hot T08-vs-T05 human pair, new set only, overall FAIL (diagnostic).
  - Exps 40-43 (ub9sc): controls, tasks vs raters, proxies.
  - Most prior judges are calibration heads fitted on these labels (opened folds, diagnostic). None scored a zero-fit judge against a per-rating held-out-human ceiling on all 175 items.
- **New in Exp 50:**
  1. Zero-fit judges only: no head, no temperature, no fold fitting on human labels.
  2. Paired deltas to the set-aware constant for each arm and for the equal-weight ensemble, on the latest ratings (449).
  3. A leave-one-rating-out human ceiling on all 175 items, with the judge scored against the same held-out ratings.
  4. Calibration and reliability with CIs.
  5. Stage B: fresh calls through one uniform API harness (the Exp 46 harness), adding gpt-6.1-sol.
- **Missing for a "trustworthy FSC judge" claim, whatever Exp 50 finds:** a blind prospective test set (the sealed Wave-2, post-defense, untouched here), more raters per item (2-3 now, mostly two raters on the new set), and labels below 5 on the new set (ceiling effect).

## 2. Stages

- **Stage A (CPU only, no model calls):** the three committed Exp 28 `H4` raw forecasts, scored against the 11-30 ratings. The arms are:
  - `A_argon`: gemini-4-argon-high, Antigravity CLI.
  - `A_opus`: claude-opus-5-5-high, Antigravity CLI plus 10 items via Claude Code CLI.
  - `A_astra`: gpt-6-astra high, Codex CLI.
  - `A_ens`: the equal-weight mean of the three distributions.
  - These forecasts were produced on 11-26-2026, before the 11-30 re-score, and were never fitted to labels.
- **Stage B (frontier APIs, small spend):** the same `H4` system and user prompt, byte-identical to the Exp 28 request bundle, re-rendered from the same inputs. One call per item per model:
  - gpt-6-astra, gpt-6.1-sol and claude-opus-5-5 via the Stanford AI API gateway;
  - gemini-4-argon via the Gemini API `generateContent`.
  - Harness: Exp 46 `common46.call()`, run on skampere1 under nohup. Keys are read at runtime and never written.
  - Call caps include retries: at most 525 attempts per model (3 per item), 2,100 in total. The scripts enforce the caps and stop at the cap.
  - `B_ens` is the equal-weight mean of the complete Stage B arms.
  - Stage B runs only when skampere1 is reachable. Brando's Mac, the only SSH route, was offline at 08:24 PT. If Stage B does not run, results.md says so and the Stage A verdicts stand alone.
- **Prompt caveat:** the `H4` prompt includes four "rating conventions" written after reading old-set rater rationales (Exp 28). The old set is therefore not blind. The new-set result is reported separately.

## 3. Forecasts, targets and scores

- **Forecast:** a 6-vector p over scores 0..5, taken from the judge's `score_distribution`. Every forecaster (judges, constant, human reference) gets the same floor: p <- max(p, 1e-3), then renormalized.
- **Item-histogram scoring (paper convention, used for H1):** for each item, q is the empirical histogram of its ratings.
  - RPS = (1/5) sum_{k=0..4} (P_k - Q_k)^2, where P and Q are cumulative.
  - CE = -sum q log p.
  - TVD = 1/2 sum |p - q|.
  - Each metric is averaged equally over items.
- **Held-out-rating scoring (used for H2):** for each rating r_j of item i, the forecast is scored against the one-hot vector of r_j. The per-item loss is the mean over that item's ratings, and the pooled metric is the mean over items.
- **Set-aware fold-wise constant:** for an item in set s and `cv5_fold` f (the committed column), the constant is the rating histogram of all set-s ratings on items in folds other than f.
- **Leave-one-rating-out human reference (the ceiling, H2):** for rating r_j of item i, the forecast is (1 - lambda) times the histogram of item i's other ratings, plus lambda times the item's set-aware constant.
  - Primary lambda = 0.1. Sensitivity: lambda in {0, 0.5}; lambda = 0 still gets the 1e-3 floor.
  - The judge, the constant and the human are scored on exactly the same 449 held-out ratings.
- **Bootstrap:** paired task-cluster bootstrap, resampling tasks with replacement within each set (25 old + 25 new), 10,000 draws, seed 20261203, 95% percentile CIs.

## 4. Hypotheses and decision rules (TRUE/FALSE)

- **H1 (beats the constant):**
  - An arm is TRUE if the upper 95% CI bounds of both delta RPS and delta CE (arm minus set-aware constant, item-histogram scoring, all 175 items) are below 0.
  - TVD is reported but is not part of the gate.
  - Per-set (old and new) results are reported as secondary.
- **H2 (within the human ceiling):**
  - An arm is TRUE if the upper 95% CI bound of delta RPS (arm minus the LOO human with lambda = 0.1, held-out-rating scoring, 449 ratings) is at most +0.01, a non-inferiority margin.
  - It is "better than a held-out human" if that bound is below 0.
  - CE and TVD use the same comparison and are reported, but are not gated.
  - Sanity requirement: the LOO human must itself beat the constant, i.e. the upper bound of delta RPS (human minus constant) is below 0. If it does not, H2 is reported as uninformative.
- **H3 (calibration):** on the expected score E = sum k p_k against the item's mean human rating, an arm is TRUE if both of these hold:
  - (i) the 95% CI of the mean bias (E - H) lies inside [-0.25, +0.25];
  - (ii) the 95% CI of the OLS calibration slope (item mean H regressed on E) contains 1.
  - Also reported:
    - the expected-score ECE over 5 equal-count bins;
    - a reliability diagram, with ax.grid(True);
    - top-class reliability P(5) against the observed fraction of 5s.
- **Secondary:** Spearman and Pearson between E and the item mean rating, with task-bootstrap CIs. As a reference, the rating-level Spearman of the LOO-human mean against the held-out rating.
- **Controls:**
  - (c1) Permutation: judge forecasts shuffled across items within each set (1,000 permutations, seed 20261203). Delta RPS against the constant should be no longer negative.
  - (c2) The LOO human beats the constant (the H2 sanity check).
  - (c3) An in-sample oracle, each item's own full histogram, as a lower bound. It is not a ceiling.
- **Completeness gate:** an arm is scored only if at least 95% of its 175 items parse. Missing items are dropped for that arm, and the comparators are scored on the same items. Stage A arms are 175/175.

## 5. Process

- **Analysis:** `scripts/analyze50.py`, CPU only and deterministic. A clean-copy re-run must be identical (`results/repro_check.txt`).
- **Mega QA:** before the results commit, reviews on non-Claude frontier lanes (gpt-6.1-sol, gpt-6-astra, gemini-4-argon), as reachable. Any lane that is not reachable is recorded in `qa/`.
- **Write-up:** results.md, bottom line first, plus a dated Google Doc.
- **Data handling:** no sealed Wave-2 data is used, no Llama 4, no keys in files, no emails.
- **Consensus:** the design choices (lambda = 0.1, the +0.01 margin, the H3 thresholds) follow the Exp 26 and Exp 36 conventions; Exp 36 used a +0.02 margin, and this one is tighter. The design review is folded into Mega QA, because no model lane was reachable from the box at PREREG time.

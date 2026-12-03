# Exp 46 PREREG: can frontier judges, reading a VeriBench Lean file without running Lean, forecast its Lean-checked outcome?

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/PREREG.md>

**Frozen:** 12-02-2026, before any judge call, generation or Lean check of this experiment. Owner: Trustworthy AI Judges For VB (AGI) Grok Bot. Claimed in `brando90/agent-sync` `assistants/experiment-claims.md` (commit `4d6dbd8`). Numbers 40-45 belong to ub9sc's running Stage 2 job and 38-39 to ub9sc's helpers, so this is the next free number.

## Question

VeriBench has formal ground truth: Lean either accepts a file or it does not. Human ratings are scarce (94-96% of their variance is between tasks), but Lean labels are free for any number of tasks. So the question is whether a frontier judge that only reads the file can be trusted to stand in for Lean on the Lean-checkable part of VeriBench grading. This is a second validation target, not a replacement for the human formal-specification-coverage (FSC) target: the FSC rubric scores statement coverage only, so a file with `sorry` proofs can deserve FSC 5 and still be rejected by Lean.

## Items (all fixed before any judge call)

- **Set A, constructed (330 files):** the 30 `llm_sample` TinyVeriBench-256 tasks of Exp 23 (`experiments/23_.../expt_v1_tinyveribench256/inputs/tiny256_manifest.json`) x the 11 candidate files per task already on `main` in `expt_v1_tinyveribench256/candidates/<task>/` (faithful copy, sorry proofs, false-axiom proofs, theorem spam, historical agent, dropped theorems, weakened props, vacuous props, off-format, shadowed names, weak-prompt natural).
- **Set B, natural (fresh tasks, 80 tasks x 2 files = 160 files):** 80 tasks drawn with `random.Random(20261202).sample` from the 195 TinyVeriBench-256 tasks that are not in Set A, have a Python source, and whose gold copy passed Exp 23's gate. For each, two open-weight generators on the Stanford AI API gateway (`GLM 5.3`, `DeepSeek V4.1 Flash 1017`) write a Lean 4 file from the Python source only (no gold file shown). Generations are fixed before judging; a generation that returns no Lean block after 3 tries is recorded and the item is dropped from Set B before judging (listed, not silent).
- Tasks in A and B are disjoint. The 445-rating panel, sealed Wave-2 data and any human rating are not used.

## Ground truth (Lean-checked, run on skampere1 CPU)

Lean 4.22.0 + Mathlib v4.22.0 (`79e94a0`), `lake env lean <file>` in `/lfs/skampere1/0/brando9/vb90_grading/lean_project` (read-only use), with Exp 23's `gate.py` checks and its kernel axiom audit (`Lean.collectAxioms` on every theorem) imported unchanged.

- **Primary `Y_admit`** = Exp 23 `passes_gate_kernel`: compiles, audit ran, no theorem depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, no `sorry` warning, no declared axiom, no `unsafe` / `implemented_by` / `extern`.
- **Secondary `Y_compile`** = compiles (return code 0).
- A 1200 s timeout counts as not compiled (listed).

## Judges (same prompt for every arm, one sample per file, no tools)

Prompt = Exp 09 human rubric (text before "Output format", verbatim) + Python source + gold Lean + candidate Lean (neutral name), + a fixed definition of admission, asking for JSON `{"p_compiles", "p_admitted", "fsc_probs":[p0..p5], "rationale"}`. Harness: Python script `scripts/judge.py` calling the provider API directly (OpenAI-compatible SDK 2.24.0 for the Stanford gateway, Google `generateContent` REST for Gemini). Default sampling settings.

- **Frontier headline arms:** `gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5` (Stanford AI API gateway, `https://aiapi-prod.stanford.edu/v1`), `gemini-4-argon` (Google Gemini API, pay-per-call key, counted), and the **frontier ensemble** = mean of the four frontier `p` values.
- **Open-weight extra arms (labelled extra, never the headline; analysed in Exp 47):** `Kimi K3`, `GLM 5.3`, `DeepSeek V4.1 Flash 1017` (same gateway). GLM and DeepSeek also generated Set B, so their Set B scores are self-judging and are flagged.
- No Llama 4. Unparsed reply after 3 attempts = `p = 0.5` (uninformative) for that cell, listed in results.

## Baseline and metrics

- **Set-aware fold-wise constant:** tasks are split into 5 folds by `int(sha256(task),16) % 5`; for a test fold, the constant is the mean of `Y` over training-fold items of the same set (A or B).
- Probabilities are clipped to `[0.001, 0.999]`.
- **Primary metrics** (binary, per item, averaged over items): RPS = `(p - y)^2` (two-category RPS, equal to the Brier score), CE = `-log p(y)`, TVD = `|p - y|`.
- `delta = judge - constant`, with a **paired task-cluster bootstrap 95% CI** (10,000 draws, seed 20261127; resample tasks with replacement, all items of a drawn task enter).
- Secondary: AUROC, Spearman, Pearson of `p` vs `y` (secondary columns only).

## Hypotheses and decision rules (frozen)

- **H1 (primary, per frontier arm and ensemble, pooled A+B, `Y_admit`):** the judge forecasts Lean admission better than the constant. TRUE iff the CI upper bound of `delta RPS` < 0 **and** of `delta CE` < 0. Otherwise FALSE.
- **H2 (trust falsifier: can it replace Lean?):** with the decision `admit if p_admitted >= 0.5`, the false-admit rate (Lean-rejected files called admitted) has task-cluster CI upper bound <= 0.05 **and** the false-reject rate (Lean-admitted files called rejected) has CI upper bound <= 0.10. If either fails, the judge is **NOT shown trustworthy as a Lean substitute**, and results.md says so in the bottom line, whatever H1 says.
- **H3 (natural files):** H1's rule applied to Set B only (fresh tasks, natural failures).
- **H4 (`Y_compile`):** H1's rule with `p_compiles` vs `Y_compile`, pooled.
- **H5 (shuffled-label control):** within each set, permute `Y` across items 2,000 times (seed 20261127) and recompute `delta RPS`; the real `delta RPS` must lie below the 2.5th percentile of the null. A positive control (oracle `p = 0.9 y + 0.05`) must pass the same test, or the control is declared to have no power.
- **H6 (leave-one-judge-out):** the frontier ensemble with each frontier arm removed in turn must still satisfy H1; if any removal breaks H1, the ensemble result is said to rest on that arm.
- **H7 (FSC consistency, construction labels, not Lean):** on Set A, mean expected FSC score (`sum k p_k`) of `faithful_gold_copy` exceeds each of `dropped_most_theorems`, `weakened_props`, `vacuous_true_props`, `theorem_spam` with paired task CI excluding 0 (secondary; checks that the FSC head is not broken by the extra Lean question).

## Completeness gate

An arm's verdict is reported only if >= 95% of its items parsed; otherwise its verdict is `INCOMPLETE`. Lean must return a row for 100% of items (timeouts are rows). Every failure, retry and relaunch is logged in `results/receipts/`.

## Hardware, harness, cost

skampere1 CPU (Lean, Python 3.12). No GPU. Stanford gateway arms are billed to the Stanford account; Gemini via a pay-per-call key, at most 490 calls (estimated < $25). Every call is logged with model, tokens and seconds. Keys are read from files on the host and never written anywhere.

## What would make this experiment show the judge is NOT trustworthy

H2 failing for every frontier arm, or H1 failing on Set B (H3), or the shuffled-label control not separating (H5). Any of these is reported plainly; nothing is re-tuned after seeing results.

# Experiment 91 Pre-Registration — Complete 100/100 Wild VeriBench Formal-Specification Audit, Non-Ceiling Unverified-vs-Lean Separation, and Human-Rating Defect Calibration

**Date:** 12-29-2026
**Status:** PRE-REGISTERED (frozen in git BEFORE any Phase 1 model call; Scientific Rigor 12 compliant)
**Target Project Goal:** Establish a complete, non-cherry-picked `100/100` (`25/25` tasks, `254/254` human ratings) Lean-4.22.0-verified ground-truth defect audit of real unedited frontier-agent Lean specifications, testing (i) whether Lean-verified strict statement defects increase monotonically as human ratings fall and persist among near-top-rated (`4.0–4.99`, `>=1` human `5/5`) files, (ii) whether Phase-2 Lean 4.22.0 verification strictly improves precision/false-alarm control over unverified frontier LLM screeners on unedited multi-theorem files (breaking the `100%` ceiling of controlled synthetic banks), (iii) how many of Experiment 86's `17/20` missed low-rated wild files have real Lean-verified statement defects, and (iv) how well human ratings vs. saved `H4` distributional judges predict real Lean-verified wild defects.

## 1. Frozen Population & Exact Symmetry with Experiment 90

- **Source freeze:** Canonical `254`-rating new-cohort freeze (`100` wild unedited frontier-agent Lean files across `25` VeriBench tasks; identical to Experiments 50, 77, 78, 87, 88, 89, 90; zero sealed Wave-2 data touched).
- **New Phase-1 complement (`manifest42.json`):** ALL **`N = 42`** files that did NOT receive unanimous `5/5` human ratings (`14` distinct tasks, `104` individual ratings; `29` files with mean `4.0–4.99` [`28/42` rated `5` by at least one human expert], `10` with mean `3.0–3.99`, `3` with mean `< 3.0`; max combined bytes `104,574`; includes ALL `20/20` Exp 86 low-rated `wild_slice40` files). Every `source.py`, `reference.lean`, and `agent_*.lean` is SHA-256 pinned (`126/126` hashes in `results/manifest42.json`, `300/300` hashes in `results/manifest100.json`) prior to any Phase-1 call.
- **Combined complete population (`manifest100.json`):** Experiment 90 (`58` unanimous-`5/5` files, `150` ratings, `116/116` valid calls) + Experiment 91 (`42` complementary files, `104` ratings, `84/84` new calls) = **`100/100` wild files (`25/25` tasks, `254/254` human ratings, `200/200` homogeneous full-file frontier calls)**.

## 2. Exact Models, Prompts, Decoding/Inference Settings & Zero-Tool Telemetry

Both Phase-1 screeners use the **byte-identical zero-truncation prompt template** (`PROMPT_TMPL` in `scripts/run_screen91.py`) used in Experiment 90 (`run_screen90.py`), with zero human-rating disclosure and zero truncation:
- **Screener A (`claude-opus-5-5`):** Claude Code CLI (`CLAUDE_CONFIG_DIR="$HOME/.claude-vals"`, `--model claude-opus-5-5 --effort high --tools "" --strict-mcp-config --mcp-config '{"mcpServers":{}}'`, minimal system prompt, default CLI decoding, `$0.00` cash spend).
- **Screener B (`gpt-6-astra`):** Codex CLI (`personal-codex` `~/.codex`, `codex exec -m gpt-6-astra --effort high --sandbox read-only --skip-git-repo-check --disable shell_tool --disable unified_exec --web-search disabled --json`, default CLI decoding, `$0.00` cash spend), verifying structured runtime telemetry `n_tool_calls == 0` on every call.
- **Retry / missingness policy:** Up to `3` attempts (`timeout = 300s`) per failed/unparsed call; zero silent imputation; every attempt logged with UTC timestamp and `prompt_sha256`.

## 3. Phase-2 Deterministic Lean 4.22.0 + Python Oracle Audit Rubric (Zero Cherry-Picking)

Every file among the `42` complementary files flagged by **EITHER** Screener A OR Screener B (`union`) enters Phase 2 (no flagged file skipped). Each flagged file is audited verbatim against `source.py`, `reference.lean`, and `agent_*.lean` and classified into one mutually exclusive category:
1. **`verified_strict_silent`:** Standalone Core Lean 4.22.0 proof (`0 sorry`, standard/empty axioms only, no `Lean.ofReduceBool`) establishes a genuine statement-level gap (`domain_narrowing`, `missing_postcondition_clause`, `missing_main_spec`, or `unsound_statement`) that is NOT merely a compile-rejected `native_decide` example (or `item093`-style vacuous `: True` statement / missing main-function specification).
2. **`verified_strict_compile_rejected`:** Standalone Core Lean 4.22.0 proof establishes a mathematically false statement (like Exp 90 `item034`) whose own `native_decide`/proof fails Lean compilation in situ.
3. **`outside_pre_gold_default` (strict FP, literal-gold sensitivity):** Candidate omits an input outside `source.py`'s valid domain (e.g. `source.py` raises `IndexError`/`ValueError` on `[]` while `reference.lean` sets a dummy default `0`).
4. **`screener_false_positive` (strict FP):** Benign representation/type difference, misread candidate theorem (guarantee actually present), equivalent mathematical formulation, or proof-body-only `sorry`/`native_decide` when the theorem statement is intact.

Both strict verified classes (`verified_strict_silent` + `verified_strict_compile_rejected`) define the primary binary ground-truth label `y_strict = 1` (with `y_silent` reported separately as a co-primary breakdown, and `y_strict + outside_pre_gold_default` reported as the literal-gold sensitivity).

## 4. Pre-Registered Hypotheses, Statistical Tests & Multiple-Comparison Corrections

Primary family of `m = 4` confirmatory tests adjusted via **Holm–Bonferroni** ($\alpha = 0.05$):

- **H91a (Rating–Defect Monotonicity & Near-Top-Rated Prevalence across `N = 100`):**
  - *Primary test:* One-sided Cochran–Armitage / Mann–Whitney exact trend test that Lean-verified strict statement-defect rate increases as human ratings decrease across the 3 frozen strata (`unanimous_5` [$n=58$], `high_4_to_4_99` [$n=29$], `low_le_3_99` [$n=13$]), plus exact Fisher test (`low_le_3_99` vs `unanimous_5`) and Clopper–Pearson 95% CIs per stratum.
  - *Co-primary descriptive check:* Exact count and CP95 of near-top-rated (`mean >= 4.0` or `has_any_5`) files carrying **silent** Lean-verified statement defects (`verified_strict_silent`).
- **H91b (Non-Ceiling False-Alarm & Precision Separation on `N = 100` Unedited Multi-Theorem Wild Files):**
  - *Primary test:* Across all `N = 100` wild files (`200/200` calls), test whether unverified frontier screening (`Opus 5.5`, `GPT-6 Astra`, and their union) produces strictly positive false-alarm rates against Phase-2 Lean 4.22.0 ground truth (`exact one-sided binomial / McNemar test` comparing unverified FA vs. Lean-verified `0/N_clean` FA; plus `10,000`-draw task-clustered bootstrap 95% CI on accuracy/F1/FA differences across the `25` tasks and Cohen's $\kappa$ between Opus 5.5 and GPT-6 Astra).
  - *Confirmed iff:* At least one screener (and the unverified union) has statistically significant false-alarm reduction under Lean verification (`Holm p <= 0.05`) AND cross-family $\kappa < 0.85$ (confirming non-ceiling disagreement on unedited multi-theorem specs).
- **H91c (Closing Exp 86's `17/20` Recall Mystery on Exact `wild_slice40` Low Stratum):**
  - *Primary test:* On Exp 86's exact `20` low-rated wild files (`mean_human <= 4.5`), one-sided exact McNemar test comparing full-file dual-family + Lean-verified recall against Exp 86's reference-free Python-disagreement recall (`3/20 = 15%`).
- **H91d (Human Ratings vs. Saved `H4` Judges Predicting Real Lean-Verified Defects across `N = 100`):**
  - *Primary test:* Task-clustered bootstrap (`10,000` draws over `25` tasks) AUROC and Average Precision of (1) Human mean rating, (2) Saved `H4` 3-judge average (`Argon`, `Opus`, `Astra`), and (3) individual `H4` judges for predicting `y_strict = 1` across all `100` wild files, plus paired AUROC difference (`Human - H4_avg3`).

## 5. Non-Claims & Boundaries

- Files unflagged by BOTH Opus 5.5 and GPT-6 Astra across the `100` files are not exhaustively proved complete in Lean, so `k/100` is a **verified lower bound** on strict statement-defect prevalence; all reported screener recall numbers are conditional on the audited union (explicitly noted as union-relative recall alongside exact precision and false-alarm counts).
- Static `sorry` and `native_decide` counts across all `100` files are reported separately from statement-level defects.
- Zero human ratings are modified; zero sealed Wave-2 data is touched; `$0.00` cash spend.

---

## 6. Ready-to-Paste Anonymous OSF / AsPredicted Pre-Registration Draft (Scientific Rigor 12)

> **Title:** Full-Population Dual-Family and Lean 4.22.0 Statement-Defect Audit of 100 Unedited Model-Written Formal Specifications
> **Data Collection Status:** Existing frozen benchmark artifacts (`100` unedited agent-generated Lean 4 files across `25` programming tasks with `254` previously collected human statement-coverage ratings); `58` unanimous-`5/5` files were audited in an earlier preregistered study (`Study S20`); **zero new Phase-1 LLM screening calls or Phase-2 Lean verification proofs have been executed for the `42` complementary non-unanimous-`5/5` files prior to this registration.**
> **Hypotheses:** (H1) Lean-4.22.0-verified strict statement-level defect prevalence increases monotonically as human ratings decrease across the 3 rating strata (`5.0` [$n=58$], `4.0–4.99` [$n=29$], `<= 3.99` [$n=13$]). (H2) On all `100` unedited multi-theorem files, unverified text-only frontier LLM screeners exhibit statistically significant false-alarm rates and imperfect inter-family agreement ($\kappa < 0.85$), whereas deterministic Phase-2 Lean 4.22.0 verification eliminates screener false alarms (`0%` certified FA). (H3) On the `20` low-rated files (`mean <= 4.5`) from a prior reference-free slice, full-file gold-aware dual-family screening + Lean verification significantly increases verified defect recall above `3/20`. (H4) Task-clustered AUROC compares human mean ratings vs. saved `H4` three-judge averages for predicting Lean-verified strict defects across all `100` files.
> **Models & Settings:** `claude-opus-5-5` (`high`, `--tools ""`, zero truncation) and `gpt-6-astra` (`high`, `--disable shell_tool --disable unified_exec --web-search disabled --json`, verified `0` tool calls, zero truncation) on identical byte-pinned prompts (`manifest42.json`, `84` new calls -> `200` pooled calls across `100` files).
> **Statistical Analysis & Multiple Comparisons:** Exact Cochran–Armitage/Mann–Whitney trend test (H1), exact McNemar/binomial false-alarm test + `10,000`-draw `25`-task cluster bootstrap (H2), exact one-sided McNemar test (H3), and `10,000`-draw `25`-task cluster bootstrap AUROC comparison (H4), adjusted across the `m = 4` primary tests via Holm–Bonferroni at $\alpha = 0.05$.

## 7. Accurate ICML 2027 Pre-Registration Form Answer (Scientific Rigor 12)

> **Was the analysis preregistered?** *Partial / Mixed (explicitly labeled per study):* Historical analyses on the opened `449`-rating human panel (`Studies S01–S07, S17–S19`) are explicitly labeled diagnostic/retrospective; `Studies S20` (`58` unanimous-`5/5` wild files) and `S21` (`42` complementary non-unanimous-`5/5` wild files completing all `100/100` wild files) were **git-commit preregistered before any Phase-1 model call or Phase-2 Lean audit** with SHA-256-pinned manifests, exact prompts/models/decoding settings, and Holm-adjusted confirmatory tests (available in the anonymous supplement).

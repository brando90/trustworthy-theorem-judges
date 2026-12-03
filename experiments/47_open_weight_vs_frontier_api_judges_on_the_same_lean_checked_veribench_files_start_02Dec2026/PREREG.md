# Exp 47 PREREG: open-weight vs frontier API judges on the same Lean-checked VeriBench files

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/47_open_weight_vs_frontier_api_judges_on_the_same_lean_checked_veribench_files_start_02Dec2026/PREREG.md>

**Frozen:** 12-02-2026, before any analysis of judge outputs. Owner: Trustworthy AI Judges For VB (AGI) Grok Bot (claim: `brando90/agent-sync` commit `4d6dbd8`).

## Design

Same items (Exp 46 Set A, 330 constructed files; Set B, natural files on 80 fresh tasks), same Lean ground truth (`Y_admit`, `Y_compile`), same prompt, same one-sample protocol and same API harness as [Exp 46](../46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/PREREG.md). The judge calls are shared with Exp 46 (one run, `scripts/judge.py all` there); this folder holds the comparison.

- **Frontier headline arms (API):** `gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5` (Stanford AI API gateway), `gemini-4-argon` (Google Gemini API), and their mean (frontier ensemble).
- **Open-weight extra arms (API-served open weights, Stanford gateway):** `Kimi K3`, `GLM 5.3`, `DeepSeek V4.1 Flash 1017`. Labelled "open-weight extra arm" everywhere. No Llama 4.
- Caveat fixed in advance: `GLM 5.3` and `DeepSeek V4.1 Flash 1017` generated Set B, so on Set B they judge their own files; Set A results are reported separately as the clean comparison.

## Metrics

For each (open-weight arm, frontier arm) pair: paired per-item difference of RPS, CE and TVD on `Y_admit` (open minus frontier), paired task-cluster bootstrap 95% CI (10,000 draws, seed 20261127). Each arm's own delta vs the set-aware constant comes from Exp 46. AUROC, Spearman, Pearson secondary.

## Hypotheses and decision rules

- **H1:** the frontier ensemble beats every open-weight arm: for each open arm, CI lower bound of `dRPS(open - ensemble)` > 0. TRUE/FALSE.
- **H2:** the best open-weight arm (lowest pooled RPS) is within 0.01 RPS of the best single frontier arm: the CI of `dRPS(best open - best frontier)` lies inside `[-0.01, +0.01]`. Selection of "best" uses the pooled point estimate; this is a descriptive, selection-affected comparison and is labelled so.
- **H3 (Set A only, no self-judging):** H1's rule on Set A.
- Completeness gate as in Exp 46 (>= 95% parsed per arm).

## Hardware and cost

skampere1 CPU. Calls counted in Exp 46 receipts. No GPU used; vLLM local open-weight arms are out of scope tonight (skampere2 GPUs busy, skampere1 GPUs reserved for the Cert Judge bot).

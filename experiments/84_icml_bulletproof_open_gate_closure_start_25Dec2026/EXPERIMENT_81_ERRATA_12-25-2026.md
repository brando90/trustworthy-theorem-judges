# Experiment 81 coordination errata — 12-25-2026

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/84_icml_bulletproof_open_gate_closure_start_25Dec2026/EXPERIMENT_81_ERRATA_12-25-2026.md>

**Status:** Coordinator verification complete; source-owner documentation patch pending.
**Scope:** Documentation and claim integrity only. Do not rerun the 720 model calls or alter the frozen bank, prompts, labels, predictions, or receipts.

## Verified reproduction

From `experiments/81_ref_free_executable_oracle_and_dual_witness_40_multidomain_vb256_start_25Dec2026/` in the isolated coordinator worktree:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/analyze81.py
```

The command returned `EXP81_ANALYZE_OK`. The regenerated `results.md` and `results/summary81.json` were byte-identical to `HEAD` (SHA-256 `73f09ed40dee0b6f30f45372478e8cf91530295a454d594831130f2f0a5d2e33` and `ea98b98952c7bb1e85138429ad1e0051dde666a4a70ff4805bcc6b85f8bce0e1`, respectively). No new model calls were made. A metadata-only PDF figure difference was discarded; the numerical text outputs did not drift.

The landed Antigravity receipt `qa/results_qa_agy.txt` is one model, one stage, `ACCEPT-WITH-FIXES`. Its four reporting findings are visible in the current `results.md` and `AMENDMENT_01.md`: raw `p_sound` RPS, scientific-notation formatting, frozen cue-gate AUROC `0.6289`/`0.5548`, and the `agy --print` telemetry limitation.

## Source-owner corrections still required

1. **Remove the unsupported dual-company QA claim.** `paper_latex/mega_tech_report/results/81_ref_free_executable_oracle_dual_witness_40_multidomain.tex:24` says Results QA was dual-company (`agy` plus a Codex route), but `experiments/81_ref_free_executable_oracle_and_dual_witness_40_multidomain_vb256_start_25Dec2026/qa/results_qa_codex.txt` is zero bytes. Replace the claim with the actual record: one Antigravity Plan QA pass and one Antigravity Results QA pass (`ACCEPT-WITH-FIXES`, fixes applied); Codex Results QA was not completed and no dual-company acceptance is claimed. Do not fabricate or backfill a review receipt. The published commit subject also says `dual-company QA verified`; preserve history and add this erratum rather than force-rewriting it.
2. **Record the amended Arm 1 input explicitly.** The original `PREREG.md` Arm 1 description omits `Pre`, while `scripts/run_exp81.py` and `AMENDMENT_01.md` record that the identical `Precondition:` block was added to both arms before any LLM calls. Preserve the original preregistration text and add a dated erratum or prospective amendment stating the actual amended prompt and that no hypothesis or gate changed. Do not silently rewrite the frozen protocol.
3. **Correct stale cue comments.** `scripts/build_bank81.py:10` and `:38` claim zero `const = var` cues, but `results/cue_gate81.json` records `max_abs_op_deltas.const_eq_var = 1` and `var_eq_const = 2`. Change the comments to say these residual cues are measured and disclosed; do not change the frozen bank or its hashes.
4. **Neutralize the headline.** The `results.md` title and mega-report/figure language say `Breaking the Reference-Free Barrier` or `breakthrough`, although `H81a` is `NOT_CONFIRMED` and the aligned text-only baseline also achieves `80/80` recall and `0/40` rewrite false alarms on all three models. Use a neutral audit title and state that witness certification matches an already-perfect aligned baseline on this bank; zero certified false alarms is partly by construction and is not independent evidence of superiority.
5. **Qualify the H81c sentence.** The current transparency note can read as a universal reduction. State explicitly that Opus and Gemini have lower certified RPS, while Astra ties at `0.0000` with Holm `p = 1.0000`; the overall `H81c` result is `2/3`, and the tiny Gemini difference reflects `{0,1}` certificate snapping over probability hedging, not correction of binary errors.

## Claim boundary

The verified empirical record remains `40` tasks across `14` domains, `720/720` saved predictions, `360` witness receipts, `240/240` certified defect receipts, `0/120` certified false alarms, and `80/80` certified recall per model. `H81a = NOT_CONFIRMED`, `H81b = CONFIRMED`, and `H81c = CONFIRMED` under the recorded amended analysis. These values do not establish a stand-alone trustworthy judge or a sealed human-validity result.

**TLDR-end:** [trustworthy-theorem-judges: Experiment 81 errata] Deterministic reproduction passed; the remaining fixes are documentation and claim corrections for the source owner, not a new experiment or a QA pass.

# Experiment 83 Independent `agy` Results QA — ACCEPT (12-25-2026)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/qa/AGY_RESULTS_12-25-2026.md>

**Date:** 12-25-2026 17:09 CST
**Status:** COMPLETE — **ACCEPT**, exactly **1 model, 1 stage**
**Reviewed state:** main `21d526fac47cbf43d79f5b2ac000b97e3827887d`

## Reviewer and decision

- **Harness:** existing Antigravity `agy` 1.6.4, `gemini-4-carbon-high`, requested effort `high`.
- **Native metadata:** init reported model `gemini-4-carbon-high` and `permission_mode: always-proceed`; the native log resolved the label `Gemini Carbon (High)`. Init exposed no separate effort field, so effort is verified from the native resolved model label and process flag rather than claimed as a separate telemetry field.
- **Decision:** **ACCEPT** with **0 critical**, **0 major**, and **2 non-blocking minor documentation notes**.
- **Scope:** read-only review; no repository edits, new model batch, sealed Wave-2 access, push, or outward contact. The reviewer reported clean status and unchanged Experiment 83 hashes before/after. The coordinator independently confirmed clean post-review status at the reviewed HEAD.
- **Tier boundary:** this is the single requested Antigravity light-QA stage, distinct from the prior Mistral Vibe correction review. No second model review was launched after the documentation fix.

## Findings and dispositions

1. **Minor 1 — section cross-reference:** Amendment 03 section 9 cited section 4 for the shifted-ceiling instruction, but that instruction appears in section 3 item 1; section 4 specifies the required tests. The sentence is corrected and [Amendment 03 section 10](../AMENDMENT_03_HB_CEILING_CORRECTION_12-25-2026.md#10-post-agy-documentation-erratum-12-25-2026) records this post-review documentation erratum. No code or numerical artifact changed.
2. **Minor 2 — historical `Doc link`:** the warned Amendment 02 report retains its original header link below the invalidity banner. This is intentional: removing the two added warning lines recovers the original report SHA-256 `42ebec8a08f6e3d1ef2abb1cec5c23460bb9d8047e284023ae86ff543ab17cb1`. The historical numerical body was not edited.

## Verification evidence

The independent reviewer reported `14/14` tests, `450/450` binary and `7,920/7,920` fractional enumerations, `36/36` cells and `36,000` split-method evaluations, four-file byte-identical reproduction, and `5/5` deterministic Lean 4.22.0 declarations.

After the documentation-only fix, the coordinator separately reran the runner, tests, independent audit, reproduction driver, direct Lean compilation, all four Lean receipt hashes, and the safe coordinator validator. Every command exited `0`; **no file changed during the chain**. The validator passed **84/84 checks**, parsed 15 JSON files, checked 18 relative Markdown links, and scanned 36 public files. Private chain receipt SHA-256 is `16d5481385162dc0d9e5c77599be0d49070cf478f4f16ebdc3a3eee4fa3c0fc0`; private validator receipt SHA-256 is `0bc8f60b1e65950344a965e4c03bcec97ce07012d4b861c7ecb44f84a0e684ee`. After adding this receipt and the campaign links, a final candidate-wide validator pass also passed **84/84 checks**, checked 25 relative Markdown links, and scanned 37 public files; its private receipt is recorded with the landing evidence.

Numerical artifacts remain:

| Artifact | SHA-256 |
|---|---|
| `results/summary83.json` | `bb54966293e730b3ef023dd21f396a851d260156f5ab710e83a274458c0440a6` |
| `results/splits83.json` | `dd37f0b857699b104a544dff9cbd5d0989ba5ca27b0d1d8c71b05f8aad4f0501` |
| `results/generated_results83.md` | `46f5daa1f806c7b8af4091c2931c7c08a419200422a02d2f0234fac643b06815` |
| `results/run83_receipt.json` | `a55764fb8be0011ba1849479666686b44605f817cdd4a5ae5bfb69c4400a2738` |

## Claim boundary

Original-literal H83a/H83b remain `NOT_EVALUABLE_AS_WRITTEN`. Post-run H83a is only an unconditional PASS `12/12`: `10/12` pairs have zero clustered selections, and Exp50 at alpha `0.15` has conditional `11/120 = 0.091667 > 0.07`. Post-run H83b remains FAIL `1/4` panels. No original-protocol, practical selected-split, independence, population-risk, or probability-proof closure follows from this ACCEPT. The Exp70 missing cell and the unexplained Exp81 transient remain open.

## Reproduction

From the Experiment 83 root:

```bash
EXP83_RUN_TIMESTAMP='12-25-2026 16:42 CST' python3 scripts/run_exp83.py
python3 scripts/test_run_exp83.py
python3 scripts/audit_exp83.py
python3 scripts/reproduce_exp83.py
elan run leanprover/lean4:v4.22.0 lean lean/ClusteredRiskControl.lean
```

From the repository root:

```bash
sha256sum -c experiments/83_finite_sample_task_clustered_selective_risk_control_lean_and_empirical_start_25Dec2026/results/lean_receipt_sha256.txt
```

**TLDR-end:** [Exp83: independent Antigravity light QA] ACCEPT at reviewed main `21d526f`, exactly `1 model, 1 stage`, with zero critical/major findings and two documentation notes. The cross-reference is fixed, the historical report is preserved, and post-fix deterministic verification passed with zero numerical drift; all original scientific limitations remain open.

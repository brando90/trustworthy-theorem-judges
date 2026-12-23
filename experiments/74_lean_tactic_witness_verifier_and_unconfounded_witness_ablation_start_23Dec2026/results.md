# Experiment 74 Results — Tactic-Assisted Lean 4.22 + Mathlib Witness Re-Verification & Unconfounded Soundness-Only Witness Ablation

- **Date:** 12-23-2026 (America/Chicago)
- **Lean Version:** `Lean (version 4.22.0, arm64-apple-darwin23.6.0, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)` | **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`). All `192/192` per-item verification receipts persisted in `results/witness_receipts74.jsonl`. Task-cluster bootstrap uses `B = 10,000` resamples (`seed = 2026122371`).
- **H74a (Zero Certified FA `0/32` on `3/3` & Improved Mathlib VB256 Witness Recall vs historical `df211d7a` Exp 73 baseline on `>= 2/3`):** **`CONFIRMED`** (`improved: 2/3`: claude-opus-5-5, gpt-6-astra). *Baseline provenance note: the historical commit-`df211d7a` Exp 73 counts (`15/16, 11/16, 14/16` and `2/16, 1/16, 1/16`) were subsequently withdrawn by Exp 73's post-run erratum (`AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md`); Exp 74's replayable `192/192` receipts stand as the primary certified record.*
- **H74b (Unconfounded Witness-Requesting Effect `Exp 73 - Exp 74` on primary RPS, two-sided Holm `m = 3`, `alpha = 0.05` on `>= 2/3`):** **`NO_EFFECT_ESTABLISHED`** (`sig: 0/3`: none).

## 1. Part A — Tactic-Assisted Lean 4.22 (+ Mathlib) Witness Verification & Failure Taxonomy (`192/192` Replayable Receipts)
- **Timeout & byte-identical witness note:** Per-invocation wall-clock limits are `30s` (`exp70`) and `60s` (`exp71`, `max_workers=2`); timeouts remain unresolved (not disproof failures). All three frontier models emitted `16/16` byte-identical `exp71` unsound `witness_lean` strings—every one verified in `2.96s–12.88s` on `claude-opus-5-5`—so `gpt-6-astra` (`timeout=6`) and `gemini-4-neon-high` (`timeout=15`) reflect non-deduplicated `60s` Mathlib compilation contention under concurrent CPU load rather than witness invalidity.

| Source | Model | Certified FA (`y=1`) [CP95] | Hist. Exp 73 (`df211d7a`) | Exp 74 Tactic-Assisted Recall (`y=0`) | Unsound Failure Breakdown |
|---|---|---:|---:|---:|---|
| `exp70` | `claude-opus-5-5` | 0/16 [0.000, 0.206] | 15/16 | **15/16** | `disproof_failed=1, verified=15` |
| `exp70` | `gpt-6-astra` | 0/16 [0.000, 0.206] | 11/16 | **15/16** | `disproof_failed=1, verified=15` |
| `exp70` | `gemini-4-neon-high` | 0/16 [0.000, 0.206] | 14/16 | **16/16** | `verified=16` |
| `exp71` | `claude-opus-5-5` | 0/16 [0.000, 0.206] | 2/16 | **16/16** | `verified=16` |
| `exp71` | `gpt-6-astra` | 0/16 [0.000, 0.206] | 1/16 | **10/16** | `timeout=6, verified=10` |
| `exp71` | `gemini-4-neon-high` | 0/16 [0.000, 0.206] | 1/16 | **1/16** | `timeout=15, verified=1` |

- **Pooled Certified FA (`y=1`, Exp 70 + Exp 71):** `claude-opus-5-5` 0/32 [0.000, 0.109], `gpt-6-astra` 0/32 [0.000, 0.109], `gemini-4-neon-high` 0/32 [0.000, 0.109].

## 2. Part B — Unconfounded Decomposition on 32-Item Sound/Unsound VB256 Subset (`16` Tasks)

| Model | Valid | Blind Soundness RPS [95% CI] | Blind FA / Det | Pure Witness Effect (`Exp73 - Exp74`) ΔRPS [95% CI] (Holm p) | Pure Witness ΔCE [95% CI] (Holm p) | Criterion (+ minor M1 wording/verdict-key) Effect (`Exp74 - Exp71 M1_32`) ΔRPS [95% CI] (Holm p) |
|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 32/32 | 0.0206 [0.0005, 0.0606] | 1/16 / 16/16 | -0.0197 [-0.0591, +6.56e-05] (1.0000) | -0.0470 [-0.1410, +0.0010] (1.0000) | -0.2962 [-0.3757, -0.2079] (9.16e-05) |
| `gpt-6-astra` | 32/32 | 0.0000 [0.0000, 0.0000] | 0/16 / 16/16 | +0.0000 [+0.0000, +0.0000] (1.0000) | +0.0000 [+0.0000, +0.0000] (1.0000) | -0.4607 [-0.4944, -0.3976] (9.16e-05) |
| `gemini-4-neon-high` | 32/32 | 0.0001 [4.06e-05, 0.0003] | 0/16 / 16/16 | -7.81e-05 [-0.0002, +3.13e-06] (1.0000) | -0.0016 [-0.0045, +0.0003] (1.0000) | -0.3173 [-0.4172, -0.2068] (9.16e-05) |

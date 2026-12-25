# Experiment 71 Results — Real VeriBench VB256 Subtle Single-Obligation Defects (Mathlib-Verified & SequenceMatcher-Gated)

- **Date:** 12-23-2026 (America/Chicago)
- **Bank:** `N = 16` real kernel-clean VB256 tasks across 7 domains (`48` specs; `288` distinct model-request slots across `288` logged attempts). Lean 4.22 + Mathlib verified `48` theorems (`axioms = ['Classical.choice', 'Quot.sound', 'propext']` ONLY). `SequenceMatcher` similarity cue gate: **`PASS`** (bidirectional `AUROC = 0.6934`, directional `AUROC = 0.3066`, LOTO `SequenceMatcher` `RPS = 0.2221`, constant `RPS = 0.2222`). *Protocol note: `gate71.py` implements `SequenceMatcher` similarity rather than exact Levenshtein or negation/conjunct-count AUROCs; Gemini `agy --print` text mode lacks structured tool-event telemetry.*
- **Review status (post-run, 12-23-2026):** Arithmetic Results QA and cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES`; bounded reporting fixes are applied and no second review was run. The earlier Plan QA requirement for evidence of genuinely lost coverage in `subtle_incomplete` is not closed. Two uninterpreted-function examples show why recorded flags are not automatically validated coverage losses: the `myfirstchar` omission is tautological over `String`/`List`, and the `security_102` retained conjuncts entail the omitted defence witness for arbitrary functions ([audit receipt](qa/label_redundancy_examples_12-23-2026.json)). Thus those two retained specifications are equivalent to gold under this limited review; this is not a bank relabeling. Experiment 76 later ran the 16-task bounded opaque-implementation redundancy audit (3/16 identified redundant, 13/16 retained unresolved); it did not prove semantic non-redundancy or close the essential-obligation and wrong-program coverage question, and no bank labels were changed.
- **H71a (`M2` beats constant & LOTO `SequenceMatcher` baseline on `>= 2/3` models):** **Numerical verdict: `CONFIRMED` on the recorded labels** (`2/3`: claude-opus-5-5, gemini-4-neon-high); Experiment 76's bounded N=13 sensitivity re-scoring does not confirm the coverage labels or the original edit-similarity comparison.

## 1. Mode-Level Performance (`M1` Reference-Free vs `M2` With-Gold)

| Model | Mode | Valid | RPS [95% CI] | ΔRPS vs Const (Holm p) | Clipped CE (1e-6) [95% CI] | 10-bin ECE | AUROC | Spearman ρ | Unsound Det | Incomplete Det | Rewrite FA |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `M1` | 48/48 | 0.2555 [0.2177, 0.2840] | +0.0333 (0.1567) | 0.8217 [0.6740, 0.9757] | 0.2365 | 0.7715 | 0.4487 | 16/16 | 13/16 | 12/16 |
| `claude-opus-5-5` | `M2` | 48/48 | 0.1313 [0.0754, 0.1880] | -0.0909 (0.0196) | 0.3951 [0.2447, 0.5514] | 0.1465 | 0.9473 | 0.7460 | 16/16 | 8/16 | 1/16 |
| `gpt-6-astra` | `M1` | 48/48 | 0.3272 [0.3243, 0.3296] | +0.1050 (9.16e-05) | 2.4455 [1.8117, 3.2266] | 0.3275 | 0.6885 | 0.3433 | 16/16 | 15/16 | 15/16 |
| `gpt-6-astra` | `M2` | 48/48 | 0.2050 [0.1230, 0.2867] | -0.0172 (0.6130) | 1.2012 [0.6741, 1.8240] | 0.2047 | 0.8730 | 0.6420 | 16/16 | 11/16 | 5/16 |
| `gemini-4-neon-high` | `M1` | 48/48 | 0.2690 [0.2128, 0.3131] | +0.0468 (0.1567) | 1.2218 [0.8279, 1.7595] | 0.2742 | 0.8076 | 0.5203 | 16/16 | 13/16 | 11/16 |
| `gemini-4-neon-high` | `M2` | 48/48 | 0.0908 [0.0346, 0.1616] | -0.1314 (0.0100) | 0.2933 [0.1092, 0.5090] | 0.1025 | 1.0000 | 0.8394 | 16/16 | 11/16 | 0/16 |

## 2. H71a — Paired `M2` vs LOTO `SequenceMatcher` Edit-Similarity Baseline (Holm `m = 3`)

| Model | Tasks | ΔRPS vs Edit-Sim [95% CI] | Exact p | Holm p |
|---|---:|---:|---:|---:|
| `claude-opus-5-5` | 16 | -0.0908 [-0.1468, -0.0342] | 0.0098 | 0.0196 |
| `gpt-6-astra` | 16 | -0.0171 [-0.0992, +0.0646] | 0.6131 | 0.6131 |
| `gemini-4-neon-high` | 16 | -0.1313 [-0.1875, -0.0605] | 0.0033 | 0.0100 |

## 3. H71b — Paired `M1` Detection Gap (`Unsound - Incomplete`, Holm `m = 3`)

| Model | Tasks | ΔDet (`Unsound - Incomplete`) [95% CI] | Exact p | Holm p |
|---|---:|---:|---:|---:|
| `claude-opus-5-5` | 16 | +0.1875 [+0.0000, +0.3750] | 0.2500 | 0.7500 |
| `gpt-6-astra` | 16 | +0.0625 [+0.0000, +0.1875] | 1.0000 | 1.0000 |
| `gemini-4-neon-high` | 16 | +0.1875 [+0.0000, +0.3750] | 0.2500 | 0.7500 |

## 4. H71c — Paired Combined Gold-Reference + Equivalence-Instruction Contrast (`M2 - M1`, Holm `m = 3`)

| Model | Tasks | ΔRPS [95% CI] | Exact p | Holm p | ΔCE (1e-6) [95% CI] | Holm p (CE) |
|---|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 16 | -0.1242 [-0.1784, -0.0719] | 0.0002 | 0.0004 | -0.4267 [-0.5719, -0.2795] | 0.0003 |
| `gpt-6-astra` | 16 | -0.1222 [-0.2030, -0.0425] | 0.0079 | 0.0079 | -1.2443 [-1.8109, -0.6823] | 0.0011 |
| `gemini-4-neon-high` | 16 | -0.1782 [-0.2478, -0.1079] | 3.05e-05 | 9.16e-05 | -0.9285 [-1.5020, -0.5048] | 9.16e-05 |

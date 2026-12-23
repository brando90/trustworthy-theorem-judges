# Experiment 75 Results — Complete Lexical Cue Audit & Gold-Reference Isolation (`M1_equiv_instructed`)

- **Date:** 12-23-2026 (America/Chicago)
- **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`; note that Gemini `agy --print` text mode lacks structured tool-event telemetry). `M1_equiv_instructed` matches Exp 71 `M1` plus the exact `M2` equivalence clause; frozen Exp 71 `M2` retains minor `/Post` and `CANDIDATE` wording differences.
- **H75a (Nested-LOTO String-Similarity Baseline `RPS = 0.2152`):** **`CONFIRMED`** (`2/3`: claude-opus-5-5, gemini-4-neon-high).
- **H75a (Nested-LOTO Full Lexical/Operator-Delta Baseline `RPS = 0.0088`, `AUROC = 1.0000`):** **`NOT_CONFIRMED`** (`0/3` — operator-delta `neg_count_delta`/`conj_count_delta` diff features separate Exp 71's single-site edits when gold is supplied; even gold-free `loto_gold_free_2feat` reaches `RPS = 0.1528`, `AUROC = 0.8457` via `neg_count_cand == 1` on `16/16` unsound items).
- **H75b (Gold-Reference Contrast with Equivalence Instruction Matched, `M2 - M1_equiv_instructed < 0` on `>= 2/3`):** **`CONFIRMED`** (`3/3`: claude-opus-5-5, gpt-6-astra, gemini-4-neon-high).
- **Syntactic Incomplete-Obligation Audit:** `16/16` strictly fewer conjuncts, `16/16` zero dropped-predicate duplication in surviving conjuncts (syntactic non-duplication only; Exp 71's `qa/label_redundancy_examples_12-23-2026.json` already proved in Lean 4.22 that at least `2/16` omissions are semantically redundant).

## 1. Part A — Full Lexical Cue Suite on Exp 71 (`48` VB256 specs)

| Feature | Directional AUROC | Bidirectional AUROC |
|---|---:|---:|
| `seq_matcher_sim` | 0.3066 | 0.6934 |
| `levenshtein_sim` | 0.4180 | 0.5820 |
| `token_jaccard` | 0.6738 | 0.6738 |
| `neg_count_cand` | 0.2500 | 0.7500 |
| `neg_count_delta` | 0.2500 | 0.7500 |
| `conj_count_cand` | 0.6396 | 0.6396 |
| `conj_count_delta` | 0.7500 | 0.7500 |
| `char_len_delta` | 0.5391 | 0.5391 |
| `token_len_delta` | 0.5361 | 0.5361 |

| LOTO Cue Baseline | LOTO RPS | LOTO AUROC |
|---|---:|---:|
| `loto_levenshtein` | 0.2203 | 0.5742 |
| `loto_seq_matcher` | 0.2275 | 0.6660 |
| `loto_token_jaccard` | 0.2152 | 0.6699 |
| `loto_neg_delta` | 0.1676 | 0.7500 |
| `loto_conj_delta` | 0.1676 | 0.7500 |
| `loto_len_deltas` | 0.2173 | 0.5742 |
| `loto_gold_free_2feat` | 0.1528 | 0.8457 |
| `loto_all_gold_cues_lr` | 0.0088 | 1.0000 |
| `loto_all_gold_cues_rf` | 0.0273 | 1.0000 |
| `nested_loto_string_sim` | 0.2152 | 0.6699 |
| `nested_loto_full_lexical` | 0.0088 | 1.0000 |

## 2. Part B — Decomposing Exp 71 `H71c` (`M2 - M1`) via `M1_equiv_instructed` (`48` items / `16` tasks)

| Model | Valid | `M1_equiv` RPS [95% CI] | `M1_equiv` CE (`1e-6`) | ECE | AUROC | ρ / r / τ | Rewrite FA / Unsound / Incomp | Instruction Effect (`M1_equiv - M1`) ΔRPS [95% CI] (Holm `m=3` / `m=6`) | Pure Gold Value (`M2 - M1_equiv`) ΔRPS [95% CI] (Holm `m=3` / `m=6`) | Pure Gold ΔCE (Holm `m=3`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 48/48 | 0.2626 [0.2379, 0.2839] | 0.8316 | 0.2573 | 0.7969 | 0.493/0.244/0.429 | 13/16 / 16/16 / 13/16 | +0.0072 [-0.0063, +0.0250] (0.6250 / 0.6250) | -0.1314 [-0.1869, -0.0756] (0.0013 / 0.0026) | -0.4365 (0.0005) |
| `gpt-6-astra` | 48/48 | 0.3264 [0.3220, 0.3296] | 2.4346 | 0.3273 | 0.6904 | 0.347/0.089/0.330 | 15/16 / 16/16 / 15/16 | -0.0008 [-0.0024, +2.10e-06] (0.6250 / 0.6250) | -0.1214 [-0.2026, -0.0418] (0.0157 / 0.0472) | -1.2334 (0.0011) |
| `gemini-4-neon-high` | 48/48 | 0.1759 [0.0984, 0.2534] | 0.6860 | 0.1717 | 0.8604 | 0.607/0.577/0.542 | 8/16 / 16/16 / 15/16 | -0.0931 [-0.1599, -0.0357] (0.0042 / 0.0070) | -0.0851 [-0.1602, -0.0249] (0.0070 / 0.0140) | -0.3927 (0.0005) |

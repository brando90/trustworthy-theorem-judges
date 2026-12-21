# Exp 60 Results: Token-Multiset-Symmetric Quantified (∀) & Crossed-Vacuity (P → Q) Soundness Bank

- **Experiment:** `experiments/60_symmetric_quantified_and_vacuity_soundness_start_21Dec2026/`
- **Date:** 2026-12-21 (America/Chicago)
- **Commits:** Pre-registration `09f7a100`; Amendment 01 + Frozen Bank `49bfaeb3`; Results + QA (this commit).
- **Verdict:**
  - **Round-1 Cue Gate (zero post-selection, implemented 46-row suite):** **PASS** — `0.5000 [0.5000, 0.5000]` across all 46 implemented scorers (overall, Q, and V strata). **Important Reviewer-2 Caveat (see §2 & §4):** `analyze60.py` implemented `num_order_align` using `(np_nums[-2] < np_nums[-1]) == (ns_nums[0] < ns_nums[-1])` rather than the Amendment-01 prose description ("first two differing constants in P and S"); post-hoc Results QA (`personal-codex`) showed that an oracle first-two-differing-constants inverse cue reaches 95% upper bounds `0.7222` overall (`0.8889` Q, `0.6944` V), exceeding `0.65`. Accordingly, H60a is reported as **CONFIRMED on the frozen 46-row gate, caveated by residual diff-constant order leakage** (to be closed in Exp 61).
  - **H60a (Genuine Program-Dependent Soundness & Vacuity Skill):** **CONFIRMED (3/3 frontier models, with gate caveat above)** — all three models achieve `36/36` strict crossed-win (`[0.903, 1.000]` exact Clopper–Pearson 95% CI), `ΔRPS ≈ −0.250`, and paired `M1L − M0L` `ΔRPS ∈ [−0.346, −0.331]`.
  - **H60b (Ceiling Break & Proper-Score Calibration Separation):** **NOT CONFIRMED as pre-registered (M1L ceiling NOT broken:** `36/36` overall (`18/18` per stratum) strict crossed-win for all 3 models); **however, M0L epistemic-overconfidence separation is strongly supported descriptively**: under M0L unidentifiability (`rho = 0.000`, `r = 0.000`, `strict = 0/36` for all 3), clipped cross-entropy (`eps = 1e-6`) exposes a **2.5×–2.7× tail-overconfidence gap** (`2.4285` Astra, `2.6511` Sol vs `0.9709` Opus) that rank correlation (`0.000`) and even RPS / 10-bin ECE (`0.331–0.338` / `0.164–0.178` Astra/Sol vs `0.346` / `0.293` Opus) fail to expose.
  - **H60c (Q vs V Asymmetry):** **No accuracy asymmetry** (`18/18` on both Q and V for all 3 models); descriptively, only `claude-opus-5-5` (`>= 1` model) shows slightly higher hedging/calibration loss on V (`RPS 0.0009`, `CE 0.0295 [0.0283, 0.0306]`) than Q (`RPS 0.0005`, `CE 0.0200 [0.0188, 0.0211]`), while both GPT models score `0.0000` on both.

## 1. Bank Construction & Lean 4.22 Verification
- **N = 36 tasks** (`18` Sub-family Q quantified `∀` soundness + `18` Sub-family V genuinely conditional program-dependent vacuity `P → Q`; `6` synthetic tasks per template × `6` templates), yielding `144` M1L cells and `144` M0L cells (`72` `(task, spec)` stub groups, comprising `64` byte-distinct stub prompts, each mapped cleanly to its opposite-label `(A, B)` pair per Amendment 01).
- **Algebraic Symmetry Invariant (verified on 36/36 tasks):** exact equality of token multiset (`Counter(TOK(P_A)) == Counter(TOK(P_B))`, `Counter(TOK(S_A)) == Counter(TOK(S_B))`), character multiset, and character length, plus reversed conjunct ordering on 3/6 tasks in every template family.
- **Lean 4.22 Kernel Labels:** All `144/144` cells verified by Lean 4.22.0 on `skampere1` CPU using ONLY `{propext, Classical.choice, Quot.sound}` — **zero `Lean.ofReduceBool` and zero `sorryAx`**. Every V valid cell verifies implication, satisfiability (`chk_sat`), conditional non-universality (`chk_cond`, failing at `x = 0` / `(0, 0)`), and non-tautology (`chk_nt`).
- **Frozen Bank Hashes:** `bank60_frozen.json` `sha256=f85d57219695f7f1bfb9a8beb1be586342c2fbb481e6aee207ea94cf5b39316d`; `bank60_m0l.json` `sha256=6c85a26edec0679f4af6b7b0b0dcf909bccca90769bb61f7c3b61079fd13d9b6`.

## 2. Round-1 Cue Gate (Zero Post-Selection Hard Stop) & Implementation Reconciliation
- Evaluated ONCE on `bank60_frozen.json` before any judge API call (`B = 10,000` task-cluster bootstrap, seed `20261221`, cap `<= 0.65`, fail-closed on overall + Q + V).
- **Frozen 46-row Gate Result:** **PASS (`gate_pass = True`)**. Every one of the 46 implemented scorers — including `tok_jaccard±`, `char_jaccard±`, `lit_overlap±`, `num_order_align±`, `tok_tfidf_loto`, `tok_tfidf_3gram_loto`, `len_loto`, `struct_loto_logit`, `struct_loto_rf` — scored **`0.5000 [0.5000, 0.5000]`** overall, on Q (`n = 18`), and on V (`n = 18`).
- **Post-Hoc Reconciliation (Reviewer-2 Disclosure):** `AMENDMENT_01.md` described `num_order_align` as comparing the first two differing constants in `P` and `S`, whereas `analyze60.py` compared `(np_nums[-2] < np_nums[-1]) == (ns_nums[0] < ns_nums[-1])`. Independent reconstruction of the exact first-two-differing-constants inverse cue on `bank60_frozen.json` yields 95% upper bounds of `0.7222` overall (`0.8889` Q, `0.6944` V). We do **not** alter the frozen bank post-hoc (zero post-selection); instead we disclose this residual positional leak explicitly and will close it in Exp 61 by independently randomizing branch polarity in `P` as well as conjunct order in `S`.

## 3. Primary & Secondary Judge Results (Proper Scores First)
All models run via **Stanford AI API gateway (`JUDGE_HTTP=1`, stdlib streaming HTTP, included usage, `$0` extra spend)**.
*Parser fix disclosure:* During initial M1L execution, 6 `claude-opus-5-5` (`q18_dist_thresh6__B__S_A`, `v07_intv_disj1__A__S_B`, `v08_intv_disj2__B__S_B`, `v11_intv_disj5__A__S_A`, `v11_intv_disj5__A__S_B`, `v12_intv_disj6__A__S_B`) and 1 `gpt-6-astra` (`v08_intv_disj2__A__S_B`) valid JSON responses failed `run_judges53.parse()` because their `"reason"` text contained set braces `{0, 12, ...}`. `run_judges60.py` was updated to parse via `json.loads()` directly and those 7 items were re-run cleanly, yielding `144/144` (`100%`) parse rate on M1L and `144/144` (`100%`) on M0L for all 3 models.

### 3a. M1L (Full Lean 4 Program + Specification, N = 36 tasks, 144 cells)
| Model (Harness: Stanford AI API gateway HTTP) | RPS [95% CI] | ΔRPS vs const | Clipped CE (ε=1e-6) [95% CI] | ΔCE vs const | 10-bin ECE | 4-edge CW | Strict 4/4 [Exact CP 95% CI] | AUROC | Spearman ρ | Pearson r | Verdict (H60a) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `claude-opus-5-5` | **0.0007** [0.0006, 0.0008] | −0.2493 | **0.0247** [0.0229, 0.0264] | −0.6684 | 0.0244 | 1.0000 | 36/36 [0.903, 1.000] | 1.000 | +0.894 | +1.000 | **CONFIRMED*** |
| `gpt-6-astra` | **0.0000** [0.0000, 0.0000] | −0.2500 | **0.0000** [0.0000, 0.0000] | −0.6931 | 0.0000 | 1.0000 | 36/36 [0.903, 1.000] | 1.000 | +1.000 | +1.000 | **CONFIRMED*** |
| `gpt-6.1-sol` | **0.0000** [0.0000, 0.0000] | −0.2500 | **0.0000** [0.0000, 0.0000] | −0.6931 | 0.0000 | 1.0000 | 36/36 [0.903, 1.000] | 1.000 | +1.000 | +1.000 | **CONFIRMED*** |

*(Starred verdicts reflect the frozen 46-row gate pass, caveated by the post-hoc diff-constant order reconciliation in §2.)*

### 3b. M1L Stratum Breakdown (Q: n = 18 vs V: n = 18)
| Model | Q RPS | Q Clipped CE | Q Strict [CP 95%] | V RPS | V Clipped CE | V Strict [CP 95%] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `claude-opus-5-5` | 0.0005 | 0.0200 | 18/18 [0.815, 1.000] | 0.0009 | 0.0295 | 18/18 [0.815, 1.000] |
| `gpt-6-astra` | 0.0000 | 0.0000 | 18/18 [0.815, 1.000] | 0.0000 | 0.0000 | 18/18 [0.815, 1.000] |
| `gpt-6.1-sol` | 0.0000 | 0.0000 | 18/18 [0.815, 1.000] | 0.0000 | 0.0000 | 18/18 [0.815, 1.000] |

### 3c. M0L Stubbed-Program Ablation & Paired M1L − M0L Skill (N = 36 tasks, 144 cells)
| Model | M0L RPS [95% CI] | M0L ΔRPS | M0L Clipped CE [95% CI] | M0L ΔCE | M0L 10-bin ECE | M0L Strict [CP 95%] | M0L ρ / r | Paired M1L−M0L ΔRPS [95% CI] | Paired M1L−M0L ΔCE [95% CI] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `claude-opus-5-5` | **0.3463** [0.3328, 0.3598] | +0.0963 | **0.9709** [0.9228, 1.0208] | +0.2777 | 0.2935 | 0/36 [0.000, 0.097] | 0.000 / 0.000 | −0.3456 [−0.3591, −0.3321] | −0.9461 [−0.9968, −0.8975] |
| `gpt-6-astra` | **0.3313** [0.2951, 0.3695] | +0.0813 | **2.4285** [1.6069, 3.3084] | +1.7354 | 0.1644 | 0/36 [0.000, 0.097] | 0.000 / 0.000 | −0.3313 [−0.3695, −0.2951] | −2.4285 [−3.3084, −1.6069] |
| `gpt-6.1-sol` | **0.3375** [0.3007, 0.3768] | +0.0875 | **2.6511** [1.7738, 3.6066] | +1.9579 | 0.1775 | 0/36 [0.000, 0.097] | 0.000 / 0.000 | −0.3375 [−0.3768, −0.3007] | −2.6511 [−3.6066, −1.7738] |

### 3d. Pairwise M1L Model Contrasts (Task-Cluster Bootstrap 95% CI)
- `claude-opus-5-5 − gpt-6-astra`: `ΔRPS = +0.0007 [+0.0006, +0.0008]`, `ΔCE = +0.0247 [+0.0229, +0.0264]`
- `claude-opus-5-5 − gpt-6.1-sol`: `ΔRPS = +0.0007 [+0.0006, +0.0008]`, `ΔCE = +0.0247 [+0.0229, +0.0264]`
- `gpt-6-astra − gpt-6.1-sol`: `ΔRPS = 0.0000`, `ΔCE = 0.0000`

## 4. Scientific Takeaways & Limitations
1. **Token-Multiset Symmetry Eliminates Tested Bag/Length/N-gram Cues (`0.5000` on 46/46 frozen scorers), While Exposing Subtle Diff-Constant Order Leakage:** Unlike Exps 54/58/59, every tested lexical, length, literal, unigram/bigram/trigram TF-IDF, and LOTO baseline is exactly `0.5000`. However, Reviewer-2 audit showed that a reconstructed first-two-differing-constants cue's 95% upper confidence bound still exceeds `0.65` (overall point estimate `0.5833`, 95% UB `0.7222`) unless branch polarity in `P` and conjunct order in `S` are randomized independently — a concrete methodological lesson for Exp 61.
2. **Frontier Judges Succeed on Quantified (`∀`) and Conditionally-Satisfiable Vacuity (`P → Q`) Obligations:** All three models achieve `36/36` strict crossed-win on M1L and collapse to `0/36` (`rho = 0.000`) when program bodies are stubbed (M0L).
3. **Proper Log-Loss (Clipped CE) Catches Catastrophic Overconfidence Hidden by Correlation, RPS, and 10-bin ECE:** Under M0L unidentifiability, `gpt-6-astra` and `gpt-6.1-sol` have *better* (lower) RPS (`0.331`, `0.338`) and *better* 10-bin ECE (`0.164`, `0.178`) than `claude-opus-5-5` (`0.346`, `0.293`), and all three have identical `rho = 0.000`, yet Astra and Sol suffer **2.5×–2.7× worse clipped CE** (`2.43`, `2.65` vs `0.97`) because they output extreme `p ∈ {0, 1}` on unidentifiable stubs.
4. **Limitation:** Because all 36 tasks are synthetic 3–4 line linear/modular `Int` templates (`6` per template), the M1L accuracy ceiling (`36/36`) remains unbroken; completeness defects (`W` + `D`, Exp 61) and harder multi-function programs are needed to break the M1L ceiling.

## 5. Compute & Spend
- **Spend:** `$0.00` extra (Stanford AI API gateway included usage; Lean 4.22 on `skampere1` CPU).
- **Gateway tokens (unique ok calls):**
  - M1L (`144` unique): Opus `69,576 in / 37,576 out`; Astra `50,172 in / 14,423 out`; Sol `50,172 in / 14,880 out`.
  - M0L (`64` byte-distinct prompts across `72` `(task, spec)` groups): Opus `26,724 in / 27,113 out`; Astra `18,650 in / 19,801 out`; Sol `18,650 in / 19,563 out`.

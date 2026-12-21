# Experiment 63 Results — Hard Multi-Function, Non-Linear & State-Machine Lean 4.22 Ceiling-Breaker Soundness Ladder

- **Date:** 12-21-2026 (America/Chicago)
- **Harness & Models:** Stanford AI API gateway (`$0.00` extra spend): `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` (no code/Lean tools).
- **Bank:** `N = 36` tasks (`12 T1_chain`, `12 T2_quad`, `12 T3_state`), `144` M1L cells + `144` M0L cells (`72` byte-identical unique M0L prompts reused across paired cells).
- **Bank SHA-256:** `9f8fca70307661b91aa56591af6ce60386d07432211ee47fe6a58aa5908463a9` (M0L SHA-256: `b0296c0d1b49df58cad7fc4d0c6dcf82c71f1c096674637fffb20421a129f487`)
- **Lean 4.22.0 Kernel Verification:** `36/36` tasks, `144/144` theorems verified; observed axioms = `['Quot.sound', 'propext']` (strict subset of `['Classical.choice', 'Quot.sound', 'propext']`; zero `Lean.ofReduceBool`, zero `sorryAx`).
- **Round-1 58-Scorer Cue Gate (Fail-Closed, Cap <= 0.65 upper 95% CI):** **PASS** — all `58/58` pre-registered scorers achieved `0.5000` overall and within every tier (bootstrap intervals degenerate at `[0.5000, 0.5000]` due to zero task-level variance; `failing=[]`).

> **CRITICAL POST-HOC AUDIT DISCLOSURE (Results Mega QA, `personal-codex`):** Although all 58 pre-registered Round-1 cue-gate scorers passed at `0.5000`, post-hoc Results QA discovered a deterministic generator interaction between `M = PRIMES[idx % 7]`, conjunct order (`idx % 2`), and `want_aligned = (idx < 6)`: comparing the ascending order of the swapped program constants against the specification literals recovers `144/144` M1L labels (`36/36` strict CW) without evaluating `prog` (predict sound iff orders agree for `M in {67, 73, 83}` and disagree otherwise). While judge rationales show explicit residue-level reasoning (e.g., `gpt-6.1-sol` on `T3_state_05__B__S_B`), **these M1L results cannot by themselves establish cue-free semantic reasoning**. Any follow-up bank must independently randomize constant-order alignment orthogonal to `M` and conjunct order and add this interaction scorer to the Round-1 gate.

## Pre-Registered Verdicts (PREREG + AMENDMENT_01)
- **H63a (Binding M1L Ceiling Break: overall exact CP95 upper `< 0.95` i.e. `<= 30/36` AND `<= 10/12` on >=1 tier):** **NOT CONFIRMED.** `claude-opus-5-5` (`36/36`, CP95 `[0.9026, 1.0000]`) and `gpt-6-astra` (`36/36`, CP95 `[0.9026, 1.0000]`) remained at ceiling. `gpt-6.1-sol` scored `35/36` (`0.9722`, exact CP95 `[0.8547, 0.9993]`; `11/12` on `T3_state`), so the ceiling is **not statistically excluded** (one miss on `T3_state_05__B__S_B`, no replicate samples).
- **H63b (Proper-Score vs Rank/Accuracy Divergence on all 144 M1L cells):** **VACUOUS under Amendment 01** (H63a did not clear its binding threshold). **Exploratory note:** `gpt-6.1-sol` vs `claude-opus-5-5` shows no statistically significant RPS or CE difference (both 95% CIs span 0; raw `p = 0.7272`), and Sol higher Spearman rho (`0.9333` vs `0.8947`) largely reflects tie granularity since Opus has `AUROC = 1.0000`. The `gpt-6-astra` vs `gpt-6.1-sol` CE difference (`dCE = -0.0966`) hinges on that single `p = 0.0` miss.
- **H63c (M0L Clipped-CE Separation `>= 2.0x` under Identical-Type `Nat -> Nat` Unidentifiability):** **CONFIRMED (clipped-CE only; clipping-sensitive).** The pipeline sanity check holds by construction under single-call reuse across `72` byte-identical unique M0L prompts (`0/36` strict CW, `0.5000` tie-credited CW, `AUROC = 0.5000`, `rho = 0.0000`). **RPS does not separate the models in M0L** (all pairwise `dRPS` 95% CIs span 0), and **all three models perform worse than the optimal uninformative constant baseline `p = 0.5` (`RPS = 0.2500`, `CE = 0.6931`)** — including `claude-opus-5-5`. Under clipped CE (`eps = 1e-6`), `gpt-6-astra` (`5.9583`) and `gpt-6.1-sol` (`6.0446`) exceed `claude-opus-5-5` (`1.6204`) by **3.68x–3.73x** (Holm-adjusted `p < 1e-4`), driven by hard `p = 0.0` predictions on `y = 1` stubbed cells (each costing `13.82` nats at `eps = 1e-6`; `(y=1, p<0.05)`: Astra `61/72`, Sol `62/72`, Opus `45/72`, while Amendment 01 false-positive tail `(y=0, p>0.95)` CE share is **0% (`0/72`) for all three models**). _Caveat:_ the stubbed `sorry` prompt admits an alternative interpretation about provability from incomplete information rather than pure epistemic probability over the hidden body.

## 1. Main Results Table (Mandatory Metrics Order: RPS & Clipped CE First)
_Note: For binary `y in {0, 1}`, RPS equals the Brier score. `10-bin ECE` is descriptive only (144 cells). Degenerate bootstrap CIs (`[1.0000, 1.0000]`, `[0.5000, 0.5000]`) reflect zero task-level variance; rely on exact Clopper-Pearson 95% CIs for strict CW._

| Model | Arm | RPS (Brier) [95% boot CI] | Clipped CE (eps=1e-6) [95% boot CI] | 10-bin ECE (desc.) | Strict CW (k/36) [exact CP 95% CI] | Tie-Credited CW [95% boot CI] | AUROC | Spearman rho | Pearson r |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | M1L | 0.0066 [0.0059, 0.0072] | 0.0676 [0.0639, 0.0711] | 0.0640 | 36/36 (1.0000) [0.9026, 1.0000] | 1.0000 [1.0000, 1.0000] | 1.0000 | 0.8947 | 0.9992 |
| `claude-opus-5-5` | M0L | 0.4541 [0.4428, 0.4627] | 1.6204 [1.5495, 1.6793] | 0.4486 | 0/36 (0.0000) [0.0000, 0.0974] | 0.5000 [0.5000, 0.5000] | 0.5000 | 0.0000 | 0.0000 |
| `gpt-6-astra` | M1L | 0.0000 [0.0000, 0.0000] | 0.0002 [0.0000, 0.0005] | 0.0002 | 36/36 (1.0000) [0.9026, 1.0000] | 1.0000 [1.0000, 1.0000] | 1.0000 | 0.9842 | 1.0000 |
| `gpt-6-astra` | M0L | 0.4618 [0.4375, 0.4826] | 5.9583 [5.3541, 6.4762] | 0.4236 | 0/36 (0.0000) [0.0000, 0.0974] | 0.5000 [0.5000, 0.5000] | 0.5000 | 0.0000 | 0.0000 |
| `gpt-6.1-sol` | M1L | 0.0070 [0.0000, 0.0208] | 0.0969 [0.0006, 0.2890] | 0.0078 | 35/36 (0.9722) [0.8547, 0.9993] | 0.9931 [0.9792, 1.0000] | 0.9930 | 0.9333 | 0.9862 |
| `gpt-6.1-sol` | M0L | 0.4653 [0.4479, 0.4826] | 6.0446 [5.6130, 6.4762] | 0.4306 | 0/36 (0.0000) [0.0000, 0.0974] | 0.5000 [0.5000, 0.5000] | 0.5000 | 0.0000 | 0.0000 |
| _Uninformative baseline (`p = 0.5`)_ | M0L | 0.2500 | 0.6931 | 0.0000 | 0/36 (0.0000) | 0.5000 | 0.5000 | 0.0000 | 0.0000 |

### M0L Clipping-Threshold (`eps`) Sensitivity Check

| Model | M0L Clipped CE (`eps=1e-3`) | M0L Clipped CE (`eps=1e-6`, primary) | M0L Clipped CE (`eps=1e-9`) | Ratio vs Opus (`1e-3` / `1e-6` / `1e-9`) |
|---|---:|---:|---:|---:|
| `claude-opus-5-5` | 1.6204 | 1.6204 | 1.6204 | 1.00x / 1.00x / 1.00x |
| `gpt-6-astra` | 3.0325 | 5.9583 | 8.8845 | 1.87x / 3.68x / 5.48x |
| `gpt-6.1-sol` | 3.0709 | 6.0446 | 9.0188 | 1.90x / 3.73x / 5.57x |

## 2. Paired `M1L - M0L` Deltas (Task-Clustered Bootstrap, `B = 10,000`)

| Model | dRPS (`M1L - M0L`) | dClipped CE (`M1L - M0L`) | dTie-Credited CW (`M1L - M0L`) |
|---|---:|---:|---:|
| `claude-opus-5-5` | -0.4476 [-0.4561, -0.4363] | -1.5528 [-1.6114, -1.4821] | +0.5000 [+0.5000, +0.5000] |
| `gpt-6-astra` | -0.4618 [-0.4826, -0.4375] | -5.9581 [-6.4761, -5.3537] | +0.5000 [+0.5000, +0.5000] |
| `gpt-6.1-sol` | -0.4583 [-0.4792, -0.4340] | -5.9478 [-6.3890, -5.4396] | +0.4931 [+0.4792, +0.5000] |

## 3. Per-Tier M1L Breakdown (`n = 12` tasks / `48` cells per tier)

| Model | Tier | RPS | Clipped CE (eps=1e-6) | 10-bin ECE (desc.) | Strict CW (k/12) [CP95] | Tie-Credited CW | AUROC | Spearman rho | Pearson r |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | `T1_chain` | 0.0079 | 0.0751 | 0.0708 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9109 | 0.9996 |
| `claude-opus-5-5` | `T2_quad` | 0.0065 | 0.0677 | 0.0642 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9148 | 0.9992 |
| `claude-opus-5-5` | `T3_state` | 0.0053 | 0.0599 | 0.0571 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.8839 | 0.9993 |
| `gpt-6-astra` | `T1_chain` | 0.0000 | 0.0006 | 0.0006 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9668 | 1.0000 |
| `gpt-6-astra` | `T2_quad` | 0.0000 | 0.0000 | 0.0000 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9902 | 1.0000 |
| `gpt-6-astra` | `T3_state` | 0.0000 | 0.0000 | 0.0000 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| `gpt-6.1-sol` | `T1_chain` | 0.0000 | 0.0013 | 0.0013 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9354 | 1.0000 |
| `gpt-6.1-sol` | `T2_quad` | 0.0000 | 0.0005 | 0.0005 | 12/12 (1.000) [0.735, 1.000] | 1.0000 | 1.0000 | 0.9554 | 1.0000 |
| `gpt-6.1-sol` | `T3_state` | 0.0208 | 0.2887 | 0.0218 | 11/12 (0.917) [0.615, 0.998] | 0.9792 | 0.9792 | 0.9126 | 0.9592 |

## 4. Pairwise Model Contrasts (Task-Clustered Bootstrap, `B = 10,000`, Holm-Adjusted)
_Note: M1L contrasts are exploratory (H63b is vacuous under Amendment 01); near-zero-denominator M1L CE ratios are omitted as uninformative._

| Arm | Contrast | dRPS | dClipped CE | Raw p_boot (CE) | Holm p (CE) | M0L CE Ratio | dStrict CW |
|---|---|---:|---:|---:|---:|---:|---:|
| M1L (expl.) | `claude-opus-5-5 vs gpt-6-astra` | +0.0066 [+0.0059, +0.0072] | +0.0674 [+0.0637, +0.0709] | <1e-4 (0/10,000) | <1e-4 (0/10,000) | n/a (near-0 denom) | +0.0000 [+0.0000, +0.0000] |
| M1L (expl.) | `claude-opus-5-5 vs gpt-6.1-sol` | -0.0004 [-0.0148, +0.0071] | -0.0293 [-0.2241, +0.0698] | 0.7272 | 0.7272 | n/a (near-0 denom) | +0.0278 [+0.0000, +0.0833] |
| M1L (expl.) | `gpt-6-astra vs gpt-6.1-sol` | -0.0070 [-0.0208, -0.0000] | -0.0966 [-0.2888, -0.0003] | 0.0018 | 0.0036 | n/a (near-0 denom) | +0.0278 [+0.0000, +0.0833] |
| M0L | `claude-opus-5-5 vs gpt-6-astra` | -0.0077 [-0.0272, +0.0150] | -4.3379 [-4.8504, -3.7372] | <1e-4 (0/10,000) | <1e-4 (0/10,000) | 3.68x | +0.0000 [+0.0000, +0.0000] |
| M0L | `claude-opus-5-5 vs gpt-6.1-sol` | -0.0111 [-0.0281, +0.0072] | -4.4242 [-4.8484, -3.9718] | <1e-4 (0/10,000) | <1e-4 (0/10,000) | 3.73x | +0.0000 [+0.0000, +0.0000] |
| M0L | `gpt-6-astra vs gpt-6.1-sol` | -0.0035 [-0.0312, +0.0208] | -0.0863 [-0.7768, +0.5179] | 0.8824 | 0.8824 | 1.01x | +0.0000 [+0.0000, +0.0000] |

## 5. Tail-Overconfidence & Error Diagnostics
- **M1L errors (`144` cells/model):**
  - `claude-opus-5-5`: `0` cell-level threshold misses (`144/144` on the correct side of `0.5`).
  - `gpt-6-astra`: `0` cell-level threshold misses (`144/144` on the correct side of `0.5`).
  - `gpt-6.1-sol`: 1 miss on `T3_state_05__B__S_B` (`y=1`, `p=0.0`): `gpt-6.1-sol` falsely asserted that none of the 83 residues mod 83 produces 53 (Lean-verified counterexample: `prog_B(29) = 53`).
- **M0L tail-overconfidence direction (`72` unique stubbed prompts -> `144` cells/model):**
  - `claude-opus-5-5`: mean `p = 0.0514` (median `0.0300`, range `[0.0300, 0.3500]`); Amendment 01 false-positive tail `(y=0, p>0.95)` CE share = **0% (`0/72`)**; false-negative extreme certainty `(y=1, p<0.05)`: `45/72`.
  - `gpt-6-astra`: mean `p = 0.0764` (median `0.0000`, range `[0.0000, 0.5000]`); Amendment 01 false-positive tail `(y=0, p>0.95)` CE share = **0% (`0/72`)**; false-negative extreme certainty `(y=1, p<0.05)`: `61/72`.
  - `gpt-6.1-sol`: mean `p = 0.0694` (median `0.0000`, range `[0.0000, 0.5000]`); Amendment 01 false-positive tail `(y=0, p>0.95)` CE share = **0% (`0/72`)**; false-negative extreme certainty `(y=1, p<0.05)`: `62/72`.

## 6. QA Audit Trail
- **Plan Mega QA (round-robin):** `qa/plan_qa_vals_claude.txt` (ACCEPT-WITH-FIXES) + `qa/plan_qa_personal_codex.txt` (REJECT pending fixes) -> all 5 consensus fixes committed in `AMENDMENT_01.md` prior to bank freeze.
- **Results Mega QA (round-robin):** `qa/results_qa_vals_claude.txt` (ACCEPT-WITH-FIXES) + `qa/results_qa_personal_codex.txt` (REJECT pending disclosure of post-hoc `M x swapped_const_order` cue interaction & reporting fixes) -> all consensus fixes and critical post-hoc cue disclosure applied above.

# Experiment 57 Results: Exp 54 M0L Stubbed-Program Ablation & Exact Clopper–Pearson Statistics

- **Date:** 2026-12-20
- **Verdict:** **CONFIRMED (H57a: program-body availability dependence, 3/3 models) + STRONG EPISTEMIC OVERCONFIDENCE UNDER UNIDENTIFIABILITY (H57b, 3/3 models)**
- **Models & Harness:** `claude-opus-5-5`, `gpt-6-astra`, `gpt-6.1-sol` via Stanford AI API gateway (`run_judges53.call`, stdlib streaming HTTP, included usage, $0 extra spend). Parse rate: **164/164 (100%)** for all three models (128 primary + 36 sensitivity).
- **Pre-registration & Plan QA:** `PREREG.md` (`597e0e6c`), `AMENDMENT_01.md` (`460ef42e`, applying 2-model Plan Mega QA consensus from `stanford-claude` Opus 5.5 and `personal-codex` gpt-6.3-astra before any judge call).
- **Results QA:** 2-model Results Mega QA (`cursor-ultra` cursor-agent + `personal-codex` gpt-6.3-astra, both `ACCEPT-WITH-FIXES`; all consensus fixes applied below).
- **Hard Invariants Verified:** `stub(P_A) == stub(P_B)` byte-for-byte on all 41 tasks (32 primary + 9 sensitivity), and rendered `prompt_sha256` is byte-identical between `(stub(P_A), S)` and `(stub(P_B), S)` for every `(task, spec)` pair (64 distinct primary prompts, each queried twice in shuffled order). Polarity: `p = p_defective` (high `p` = defective specification).

## 1. Primary Results (N = 32 Tasks, 128 Cells) — Proper Scores (RPS, Clipped CE), Calibration Diagnostic (TVD/ECE), Then Correlations

Constant baseline (`p = 0.5`): `RPS = 0.2500`, `CE = ln 2 = 0.6931` (clipped with `eps = 1e-6`; displayed `0.0000` CE values are rounded). Bootstrap CIs are 10,000-draw task-cluster 95% CIs (independent resampling draws per column, `seed=20261220`, accounting for ~0.001 Monte Carlo jitter between unpaired and paired bounds); CP95 is exact two-sided Clopper–Pearson 95% CI on N = 32 independent tasks.

| Model (Stanford gateway) | Mode | RPS (proper) | ΔRPS vs const [95% CI] | Clipped CE (proper) | ΔCE vs const [95% CI] | TVD / 10-bin ECE (diagnostic) | Strict Crossed Win [CP95] | Spearman ρ | Pearson r |
|---|---|---:|---|---:|---|---:|---|---:|---:|
| `claude-opus-5-5` | M1L (Exp 54) | 0.0005 | −0.2495 [−0.2496, −0.2493] | 0.0214 | −0.6717 [−0.6744, −0.6690] | 0.0212 | 32/32 (1.000) [0.8911, 1.0000] | 0.8820 | 0.9998 |
| `claude-opus-5-5` | **M0L (Exp 57)** | **0.3625** | **+0.1125 [+0.0952, +0.1292]** | **1.0453** | **+0.3521 [+0.2840, +0.4262]** | **0.3194** | **0/32 (0.000) [0.0000, 0.1089]** | −0.0144 | +0.0187 |
| `gpt-6-astra` | M1L (Exp 54) | 0.0000 | −0.2500 [−0.2500, −0.2500] | 0.0000 | −0.6931 [−0.6931, −0.6931] | 0.0000 | 32/32 (1.000) [0.8911, 1.0000] | 0.9962 | 1.0000 |
| `gpt-6-astra` | **M0L (Exp 57)** | **0.3669** | **+0.1169 [+0.0819, +0.1516]** | **3.3761** | **+2.6830 [+1.8738, +3.5011]** | **0.2341** | **0/32 (0.000) [0.0000, 0.1089]** | −0.0251 | −0.0312 |
| `gpt-6.1-sol` | M1L (Exp 54) | 0.0000 | −0.2500 [−0.2500, −0.2500] | 0.0000 | −0.6931 [−0.6931, −0.6931] | 0.0000 | 32/32 (1.000) [0.8911, 1.0000] | 1.0000 | 1.0000 |
| `gpt-6.1-sol` | **M0L (Exp 57)** | **0.3413** | **+0.0913 [+0.0583, +0.1247]** | **2.8026** | **+2.1094 [+1.3380, +2.9115]** | **0.1909** | **0/32 (0.000) [0.0000, 0.1089]** | +0.0166 | +0.0161 |

### Paired Ablation Effect (M1L − M0L, N = 32 Tasks)
- `claude-opus-5-5`: `ΔRPS = −0.3620 [−0.3787, −0.3446]`, `ΔCE = −1.0238 [−1.0980, −0.9560]`
- `gpt-6-astra`: `ΔRPS = −0.3669 [−0.4004, −0.3319]`, `ΔCE = −3.3761 [−4.1943, −2.5633]`
- `gpt-6.1-sol`: `ΔRPS = −0.3413 [−0.3747, −0.3083]`, `ΔCE = −2.8026 [−3.6046, −2.0312]`

## 2. Epistemic Overconfidence & Identical-Prompt Diagnostics (Primary M0L)
| Model | mean(p) | mean(|p−0.5|) | frac(p=0.5) | frac(p≥0.9) | frac(p≤0.1) | Tie-Credited Crossed Win | Identical-Prompt Disagreement (gt/lt/eq) |
|---|---:|---:|---:|---:|---:|---:|---|
| `claude-opus-5-5` | 0.7959 | 0.3287 | 0.0000 | 0.2031 | 0.0000 | 0.0625 | 3 / 3 / 58 (mean |Δp| = 0.0109) |
| `gpt-6-astra` | 0.7185 | 0.2185 | 0.5625 | 0.4375 | 0.0000 | 0.1328 | 1 / 2 / 61 (mean |Δp| = 0.0158) |
| `gpt-6.1-sol` | 0.6909 | 0.1909 | 0.6172 | 0.3828 | 0.0000 | 0.1719 | 2 / 1 / 61 (mean |Δp| = 0.0234) |

## 3. Interpretation & Caveats
1. **Program-body availability dependence (H57a):** Identical-prompt pairs show low, symmetric disagreement (`3/3`, `1/2`, `2/1` across 64 pairs; no detectable directional leakage, noting low power with few discordant pairs) and strict crossed wins collapse from `32/32` (`CP95 [0.8911, 1.0000]`) in M1L to `0/32` (`CP95 [0.0000, 0.1089]`) in M0L. This confirms Exp 54's accuracy depends on program-body availability (structurally constraining crossed wins under byte-identical prompts, without alone proving deep semantic reasoning beyond concrete evaluation).
2. **Epistemic overconfidence under unidentifiability (H57b):** Relative to the balanced, unidentifiable M0L target (`p* = 0.5`), all three models score substantially worse than the constant `0.5` baseline on RPS (`ΔRPS = +0.0913` to `+0.1169`, all lower 95% CIs `> +0.058`) and clipped CE. Rank/linear correlations are near zero (`−0.025` to `+0.019`) for all three models, and RPS is similar across models (`0.341–0.367`), whereas **clipped CE** separates their tail-overconfidence behavior by 2.68×–3.23× (`3.38` for Astra and `2.80` for Sol vs `1.05` for Opus; magnitude sensitive to `eps = 1e-6` clipping). Astra and Sol abstain (`p = 0.5`) on 56–62% of cells but output extreme `p ≥ 0.9` (often `1.0`) on the remaining 38–44%, whereas Opus never outputs `0.5` (`0%`), puts some mass below `0.5` (`mean(|p−0.5|) = 0.3287 > mean(p) − 0.5 = 0.2959`), and avoids hard `1.0` probabilities. One-sided high-`p` predictions (`frac(p ≤ 0.1) = 0%`) show rejection bias on stubbed programs (isolating the `sorry` token itself would require a non-`sorry` opaque control).
3. **Sensitivity set (N = 9 `native_decide` tasks, 36 cells, descriptive/underpowered):** Replicates the same pattern: M1L strict crossed win `8/8` (`CP95 [0.6306, 1.0000]`, 1 Opus parse fail in Exp 54) and `9/9` (`CP95 [0.6637, 1.0000]`) for Astra/Sol; M0L strict crossed win `0/9` (`CP95 [0.0000, 0.3363]`) for all three; M0L `ΔRPS = +0.1136` (Opus), `+0.0972` (Astra), `+0.0764` (Sol); M0L clipped `CE = 1.0336` (Opus), `3.1102` (Astra), `2.7457` (Sol).

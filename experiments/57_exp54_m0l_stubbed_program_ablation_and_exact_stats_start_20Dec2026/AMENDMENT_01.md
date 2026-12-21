# Experiment 57 Amendment 01: Plan Mega-QA Consensus Fixes (Pre-Execution)

Applied before any judge call per 2-model Plan Mega QA consensus (`stanford-claude` Opus 5.5 + `personal-codex` gpt-6.3-astra, both GO-AFTER-FIXES):

1. **Exact crossed-win tie handling & null:** Report both *strict* crossed win (ties = 0; deterministic spec-only null = 0.00, independent continuous null = 0.25) and *tie-credited* crossed win (ties = 0.5; null = 0.50).
2. **Exact RPS identity & real leakage check:** Because `prompt_sha256(stub(P_A), S) == prompt_sha256(stub(P_B), S)` is verified for all 32 primary + 9 sensitivity tasks (64 distinct primary prompts, each evaluated twice in shuffled order), deterministic predictions yield `RPS_M0L = 0.25 + mean((p - 0.5)^2)`. Therefore:
   - Leakage is checked via **identical-prompt discrimination** (AUC and exact binomial sign test of `p(label=1) > p(label=0)` within each byte-identical prompt pair, null = 0.50) rather than `ΔRPS < -0.05`.
   - `ΔRPS(M0L vs const)` directly measures **epistemic overconfidence** (`<= 0.02` calibrated; `(0.02, 0.05]` mild overconfidence; `> 0.05` with lower 95% CI `> 0` strong epistemic overconfidence).
3. **CE clipping & undefined correlations:** Cross-entropy uses `clip(p, 1e-6, 1 - 1e-6)`. Spearman/Pearson are reported as `NaN (constant forecast)` if prediction variance is zero; incomplete pairs are excluded from paired CIs and counted explicitly.
4. **Prompt semantics & `sorry` decomposition:** `INSTR54` requests a continuous probability in `[0, 1]` (so `0.5` is explicitly allowed). We report `mean(p)`, `frac(p == 0.5)`, `frac(p >= 0.9)`, `frac(p <= 0.1)`, and `mean(|p - 0.5|)` to distinguish calibrated abstention (`p ≈ 0.5`), blanket `sorry`-rejection (`p ≈ 1.0`), and name-guessing (`p ∈ {0, 1}`).
5. **Clopper–Pearson scope:** Primary N=32 task-cluster Clopper–Pearson 95% CI (`[0.891, 1.000]` for 32/32) is the valid independent-unit bound; cell-level 64/64 (`[0.944, 1.000]`) is descriptive only; sensitivity N=9 (`[0.664, 1.000]` for 9/9) is flagged as underpowered.

# Exp 54 results QA — agy (gemini-4-carbon, high), run 03:08–03:16 PT on the Mac

Prompt: results_prompt.md (same folder in the Mac tmp; built from results.md, PREREG amendments, gate/analysis JSON and one random task's 4 prompts).

Experiment 54 on `brando90/trustworthy-theorem-judges` (commit `0183530`, audited via [results_prompt.md](file:///Users/brandomiranda/grok_ttj_tmp/e54/results_prompt.md) and [plan_prompt.md](file:///Users/brandomiranda/grok_ttj_tmp/e54/plan_prompt.md); unbundled `skampere1` files `analysis54_sensitivity.json`, `round1/`, `bank54_frozen.json`, and post-amendment `scripts/*.py` remain unverified at source) earns **ACCEPT-WITH-FIXES**: `1.000` reflects elementary execution on short kernel-decidable tasks rather than leakage, and `CONFIRMED` holds for the narrow ground-equation claim, but `results.md` contains five numerical/metric misstatements and omits two pre-registered readouts.

**(1) Wrong, misrounded, or overstated numbers**
- **`ΔRPS vs G3d`:** `results.md` claims ranked probability score difference ($\Delta\text{RPS}$, binary Brier) `−0.273 [−0.291, −0.257] for all three, to three decimals`. JavaScript Object Notation (JSON) `analysis54_primary.json` records **`−0.273 [−0.292, −0.258]`** (`[-0.2733, -0.292, -0.258]`) for `gpt-6-astra`/`gpt-6.1-sol`, and `claude-opus-5-5` upper bound `-0.2575` rounds to **`−0.258`**, not `−0.257`.
- **Gate bound (`≤ 0.57`):** Line 31 claims non-`G3h` 95% confidence interval (CI) upper bounds are `≤ 0.57`; leave-one-task-out (LOTO) logistic `g3d_logit` is **`0.5703`** (`> 0.57` unrounded).
- **Bounds, clipping, ties:** `−0.25` is the **minimum** (floor; range `[−0.25, +0.75]`) of $\Delta\text{RPS}$ vs `0.5`, not `"maximum possible"`. Cross-entropy difference ($\Delta\text{CE}$) `−0.683` (`−0.6831 = ln(0.5/0.99)`) reflects unstated `[0.01, 0.99]` clipping (unclipped `−ln 2 = −0.6931`) and omits Astra/Sol CIs `[−0.6831, −0.6831]`. Total variation distance (TVD) applies to binary labels (`|p − y|`); it is omitted as non-proper. Opus Spearman `0.882` vs Sol `1.000` reflects continuous probabilities vs `{0, 1}` outputs: tie-free predictors with area under the receiver operating characteristic curve (AUROC) `1.000` on balanced binary labels cap near $\sqrt{3}/2 \approx 0.866$.
- **Operator unit:** §1 counts `48 + 6 + 3 + 7 = 64` **mutant programs** (2/task) without naming the denominator, whereas `by_operator` counts **tasks** by one mutant (`lit+1: 16`, `lit-1: 8`).

**(2) Is `CONFIRMED` honest, and forking-paths risk**
- **`CONFIRMED` holds:** `claude-opus-5-5` meets every Amendment 01 disjoint condition (`32/32` tasks; win lower bound `1.000 > 0.60`; paired `judge − G3d` lower bound `0.4297 > 0`; paired `judge − G3h` lower bound `0.3906 > 0`; $\Delta\text{RPS}$ upper bounds `−0.2493 < 0` vs `0.5` and `−0.2575 < 0` vs `G3d`) pre-judge (verify Secure Hash Algorithm 256-bit (SHA-256) and git timestamps on `skampere1`).
- **Post-selection gate:** Amendments 02–04 changed yield pre-gate; Amendment 05 used the one allowed redesign after LOTO forest `G3h` failed (`0.582 [0.496, 0.664]`). Choosing `Σ|crossed_win − 0.5|` over `g3a/g3a_exact/g3c` *after* reading Round 1 and minimizing it on those 32 tasks makes Round 2's gate (`G3h` `0.547 [0.488, 0.609]`) an **in-sample post-selection bound**. Because suppressing echo makes shortcutting harder and judges hit `1.000` (`+0.418` above Round 1 `G3h`), `CONFIRMED` survives when both rounds are reported.

**(3) Could `1.000` come from leakage or bugs?**
- **Sample quad (`easy__37_remove_first_five_letters`):** Prompts hide IDs, labels, and canonical output (`C("alphabet") = "lpht"`, vs `"lphbt"`/`"lphet"`). Mutant quirks (`c == 'c' || c == 'c'`) and names (`isABCDEX`) cancel across the $2\times 2$; Opus (`p = 0.04, 0.99, 0.97, 0.03`) overrides the name. On this task, character-in-right-hand-side (RHS) overlap (`g3f+`) scores `1.000` (`'e'` in `"lphet"`, `'b'` in `"lphbt"`), diluting to `0.5078` bank-wide—showing local cues exist, though knowing the sign requires reading `¬ isABCDEX`.
- **Why ceiling happens:** Tier-1 decidability without `native_decide` plus `31/32` `easy`/HumanEval tasks selects 5–15-line functions on tiny inputs, and Opus averaged `269` output tokens/call (`44,042 / 164` Hypertext Transfer Protocol (HTTP) application programming interface (API) calls), suggesting active thinking tokens. Verify `gen54.py` ran `#print axioms` on named theorems (not `example`) and excluded `sorryAx`.

**(4) Paper scope and wording next to Exp 50 / Exp 53**
- In *Does the Judge Beat the Constant? Evaluating LLM Judges of Formal Specification Coverage with Proper Scores* (`paper_latex/ICML_2027_Trustworthy_Judges/00_main.pdf`, preprint draft, no arXiv ID), this licenses **only** a lower-bound check: frontier large language model (LLM) formal specification coverage (FSC) judges trace short Lean 4 programs (`M1L`, no Python) on ground equations—not quantified soundness, invariants, completeness, calibration, or model ranking.
- **Wording beside `experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/` and `experiments/53_confirmatory_subtle_spec_defects_expanded_bank_start_13Dec2026/`:** *"In a crossed $2\times 2$ mutant-program $\times$ ground-equation test ($32$ kernel-proved tasks, $128$ cells; shallow aligners $\le 0.547$ [95% CI upper bound $0.609$] post-redesign, $0.582$ [$0.496, 0.664$] pre-redesign), all three frontier judges reach ceiling ($1.000$ [$1.000, 1.000$] crossed win; $64/64$ catches, $0/64$ false alarms), ruling out concrete Lean execution failure and localizing gold-free weaknesses in Experiments 50 and 53 to quantified soundness, missing obligations, and threshold calibration."*

**(5) PREREG violations**
1. **Omitted Amendment 04 `26`-task equal-length sensitivity readout.**
2. **Omitted `dCE_vs_g3d`** in `results.md`.
3. **Omitted `G2` LOTO token-bag logistic** in `gate54_primary.json`.
4. **`by_operator` indexes tasks by one mutant** (`24/32`), potentially hiding `+ → −` (`6` mutants) from Amendment 01's $\ge 5$-task rule.
5. **Unlogged gateway thinking settings** and central processing unit (CPU) quality assurance (QA) substitute `Codex CLI` model/effort.

**ACCEPT-WITH-FIXES**
- `[p 8/10]` Add the `26`-task equal-length readout and `dCE_vs_g3d` (`Opus -0.757 [-0.832, -0.697]`; `Astra/Sol -0.769 [-0.843, -0.710]`) to `results.md`.
- `[p 8/10]` Fix `results.md`: `ΔRPS vs G3d` (`[-0.292, -0.258]` Astra/Sol; `-0.258` Opus upper bound), `g3d_logit` `0.5703`, `ΔRPS` floor `−0.25`, `[0.01, 0.99]` clipping, `TVD = |p − y|`, and Spearman tie ceiling.
- `[p 7/10]` Co-report Round 1 (`G3h = 0.582 [0.496, 0.664]`) and Round 2 (`0.547 [0.488, 0.609]`) as an in-sample post-selection bound.
- `[p 7/10]` Add `G2` LOTO token-bag logistic, stratify `by_operator` across both mutants, and confirm `#print axioms` excluded `sorryAx` on named theorems.
- `[p 6/10]` Log gateway thinking settings (`269` Opus output tokens/call) and substitute `Codex CLI` model/effort.

**TLDR-end:** [ttj: Exp 54 results review] Audited Experiment 54 JSONs, prompts, and Amendments 01–05, returning **ACCEPT-WITH-FIXES**: `1.000` confirms ground-equation execution without leakage, pending fixes for `ΔRPS`/`g3d_logit`/TVD misstatements, the missing 26-task readout, and post-selection gate qualification.

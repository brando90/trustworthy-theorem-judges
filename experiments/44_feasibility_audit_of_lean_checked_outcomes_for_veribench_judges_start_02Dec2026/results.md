# Results: Feasibility audit of Lean-checked outcomes as a second validation target for VeriBench judges (12-02-2026)

**Doc link:** `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results.md`

**Status & scope:** **Diagnostic feasibility audit, not confirmation.** Audits local repository manifests, Lean source files, kernel/static flags, cross-corpus overlaps, and `DEV_HISTORY_445` (`no DT` — no differential testing executed in this audit; static scans explicitly distinguished from Lean-checked proofs).
**Model & harness:** `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`; orchestrated by `Gemini 4 Carbon (High)` in `Antigravity CLI`, `ub9sc`). Direct spend: **`$0.00`** (`0` model calls).

## Bottom line

**Pre-registered verdict: `FEASIBLE WITH TARGETED DATA PULL & LOCAL MATHLIB CACHE — STATIC FLAGS NEAR-SATURATED (diagnostic)`** (**`H1 = TRUE`**, **`H2 = TRUE`**, **`H3 = TRUE`**):
1. **What exists locally today (`H1 = TRUE`):**
   - **Formal gold specifications:** **`25/25` (`100%`)** of Experiment 09's rated tasks (`task_01..task_25` = `N01..N25`) have formal Lean `4.22.0` gold specifications (`reference.lean`) locally verified in `ACCEPTANCE_10-12-2026.md` (`0` `sorry`/`admit`, standard axioms `{propext, Classical.choice, Quot.sound}` across **`1,086` kernel-axiom-checked theorems** in `N01..N25`, or `1,214` including `W01..W02`). On the `25` historical Experiment 01 tasks (`provenance.json`), `25/25` have formal gold specs on disk, but **`5/25` (`15` artifacts)** were single-theorem placeholders at annotation time and **`9/25` (`27` artifacts)** changed theorem statements afterward (`16/25` statement-stable). Across `VB256` and `TinyVeriBench-256`, **`256/256`** gold files exist locally (`159/256` clean kernel audit + `97/256` `native_decide` on `VB256`; `256/256` compiled and `226/256` `native_decide`-clean on `TinyVeriBench-256`).
   - **Lean-checked candidate outcomes:** **`0/100`** rated Experiment 09 candidate Lean files and **`0/75`** Experiment 01 candidate files currently have committed Lean kernel `collectAxioms` CSV rows or VeriBench `Target B` directional entailment certificates (`candidate_spec => gold_obligation`) on `skampere1`: `main_rating_task/.lake/` is unhydrated on `skampere1`, and `/lfs/skampere1/0/brando9/veribench` is at commit `04c9d7143f` (predating `Exp 171` `389c296d57` and `Exp 175` `f2c6e4cecd`). Only `TinyVeriBench-256` (`256/256` compiled `historical_natural_agent` rows in `gate_tiny256.csv`, `251/256` `passes_gate` across all `256` tasks / `223/226` on clean-gold tasks) has committed per-candidate Lean-checked compile flags locally.
2. **Exact overlap with the `100` rated Experiment 09 outputs (`H2 = TRUE`):**
   - **Task-ID overlap:** **`8/25` (`32.0%`, `32/100` rated Experiment 09 outputs)** overlap by exact canonical VeriBench `task_id` with **`VB256`** (`cs_set__heap_sort`, `cs_set__heapsort_algorithm`, `humaneval_set__humaneval_39_prime_fib`, `realcode_set__21_shlex_quote`, `realcode_set__31_statistics_quantiles`, `security_set__security_6858__vulnerabilities__129_unsafetorhiddenservice`, `security_set__security_6858__vulnerabilities__75_unsafecerthostname`, `security_set__security_6858__vulnerabilities__93_unsafeappentitlements`), plus `4/25` (`12/75` items) of `Exp01_Old75` (`12/50` total `DEV_HISTORY_445` tasks in `VB256`). Overlap with `TinyVeriBench-256` is `2/25` unambiguous (`3/25` including ambiguous Python maps), and overlap between `Exp09_New100` and `Exp01_Old75` is **`0/25`** (`50` disjoint tasks).
   - **Byte-exact candidate `SHA-256` overlap:** **`0/100`** rated Experiment 09 candidate `SHA-256`s (and `0/75` Experiment 01 candidate `SHA-256`s) appear in `TinyVeriBench-256`'s `256` `historical_natural_agent.lean` files (`0/25` gold `SHA-256`s match `TinyVeriBench-256` because Experiment 114 repaired the `setN` packet references on `10-12-2026`).
3. **Static `sorry`/`axiom`/gate flags are near-saturated on the `100` rated outputs and fail the constant bar (`H3 = TRUE`):**
   - Across the `100` rated Experiment 09 candidates, **`95/100` are `sorry`/`admit`-free** (`5/100` use `sorry`), **`100/100` are `axiom`-free**, `98/100` have no `native_decide` inside theorem proofs (`94/100` use `native_decide` in `example`/`#eval` unit tests), `99/100` have no heuristic vacuous `Prop`, `100/100` have `0` Mathlib name shadowing, `90/100` follow the `Pre`/`Post`/`correctness` layout (`task_22_shell_quoting` accounts for `4` of the `10` format misses), and **`85/100` pass all `6` static Experiment 23 checks** (versus `2/75` `sorry`-free and `0/75` `static_gate6` passes on May-2026 statement-only `Exp01_Old75`).
   - Fitting a `5`-fold task-CV cumulative-logit head on all `6` static gate indicators (`static_gate6_cohort_ordinal`) scores **`RPS = 0.0805 [0.0513, 0.1122]`** on the `100` rated Experiment 09 outputs—**worse** than `foldwise_set_aware_constant` (`0.0708`, `dRPS = +0.0097 [-0.0008, +0.0300]`, `Spearman = -0.3361`), whereas `FG8_3fam_struct` (`RPS = 0.0329`, `dRPS vs gate6 = -0.0476 [-0.0759, -0.0226]`) and `candidate-fsc-v1` (`RPS = 0.0424`, `dRPS vs gate6 = -0.0381 [-0.0657, -0.0146]`) decisively beat both the constant and static gate flags. **Implication:** Lean admission gates (`sorry`/`axiom` checks) are essential anti-gaming filters (Experiment 23), *not* substitutes for semantic coverage (`Target A`) or directional entailment (`Target B`).

---

## 1. Verified Corpus & Overlap Inventory (`skampere1`, `12-02-2026`)

| Corpus / Source | Tasks | Candidate Artifacts | Gold Specs Local | Gold Lean-Checked (Clean / No Drift) | Cand. Kernel-Checked Local | Cand. `Target B` Entailment Local | Cand. Static `sorry` & `axiom` Free | Cand. Passes `static_gate6` | Task Overlap w/ `Exp09` (`25`t) | `SHA-256` Overlap w/ `Exp09` (`100`i) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`Exp09_New100_Rated` (`ttj` Exp 09)** | `25` | `100` | `25/25` | **`25/25`** (`1,086` thms, Exp 114) | **`0/100`** (`.lake` unbuilt) | **`0/100`** | **`95/100`** (`5` `sorry`, `0` `axiom`) | **`85/100`** | `25/25` (`100%`) | `100/100` |
| **`Exp01_Old75_Rated` (`vb100` Exp 100)** | `25` | `75` | `25/25` | `16/25` (`5` stub, `9` drifted) | `0/75` | `0/75` | `2/75` (`73` `sorry`, `0` `axiom`) | `0/75` | `0/25` (`0%`) | `0/100` |
| **`Exp23_VB256_Local` (`ttj` Exp 23 v2)** | `256` | `0` (`stalled`) | `256/256` | `159/256` (`97` `native_decide`) | `0` | `0` | `NA` (no local cands) | `NA` | **`8/25` (`32%`)** | `0/100` |
| **`VeriBench_Exp175` (`remote f2c6e4cecd`)** | `256` | `1,024` (`4` agents) | `256/256` | `256/256` | **`1,024/1,024`** | **`831/1,024` accepted + `28` countermodels** | `NA` (remote git) | `NA` | **`8/25` (`32%`)** | `0/100` |
| **`Exp23_TinyVB256_Local` (`ttj` Exp 23 v1)** | `256` | `256` (`nat_agent`) | `256/256` | `226/256` (`30` `native_decide`) | **`256/256` compiled** | `0/256` | `256/256` (`0` `sorry`/`axiom`) | **`251/256`** (`223/226`) | `2/25` (`3` any) | **`0/100`** |
| **`Exp31_Slim_EasySet41` (`remote 3f62146e`)** | `41` | `41` | `41/41` | `NA` (remote git) | `11/41` compile+pos | `17/41` symm. `pass@8 > 0` | `NA` (remote git) | `NA` | `NA` (remote) | `0/100` |

---

## 2. Static Admission/Gate Flags vs Human Ratings (`Target A`: `RPS`, `CE`, `TVD` primary; `10,000` task-cluster draws, `seed = 20261127`)

| Forecast / Predictor | Stratum | Tasks | Artifacts | `RPS` [95% CI] | `CE` [95% CI] | `TVD` [95% CI] | `dRPS` vs Set Const [95% CI] | Beats Const? | `dRPS` vs Static Gate-6 [95% CI] | Spearman [95% CI] | Pearson [95% CI] |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| `foldwise_set_aware_constant` | `new` | `25` | `100` | `0.0708 [0.0440, 0.1001]` | `0.8996 [0.6285, 1.1915]` | `0.3588 [0.3031, 0.4201]` | `0.0000` (ref) | — | `-0.0097 [-0.0300, +0.0008]` | `-0.3420 [-0.5990, -0.0134]` | `-0.3385 [-0.5116, -0.1291]` |
| `static_gate6_pooled_ordinal` | `new` | `25` | `100` | `0.0992 [0.0897, 0.1097]` | `1.0447 [0.8899, 1.2043]` | `0.5020 [0.4696, 0.5366]` | `+0.0284 [+0.0083, +0.0472]` | False | `+0.0187 [-0.0065, +0.0414]` | `-0.1723 [-0.4398, +0.1432]` | `-0.0619 [-0.2591, +0.1343]` |
| **`static_gate6_cohort_ordinal`** | **`new`** | **`25`** | **`100`** | **`0.0805 [0.0513, 0.1122]`** | **`1.0236 [0.7067, 1.3705]`** | **`0.3702 [0.3159, 0.4292]`** | **`+0.0097 [-0.0008, +0.0300]`** | **False** | `0.0000` (ref) | `-0.3361 [-0.5673, -0.0266]` | `-0.1035 [-0.5050, -0.0743]` |
| **`candidate-fsc-v1`** | **`new`** | **`25`** | **`100`** | **`0.0424 [0.0279, 0.0581]`** | **`0.6612 [0.4715, 0.8616]`** | **`0.2832 [0.2336, 0.3359]`** | **`-0.0283 [-0.0500, -0.0095]`** | **True** | **`-0.0381 [-0.0657, -0.0146]`** | `0.3830 [+0.0361, +0.6624]` | `0.8273 [+0.5664, +0.9258]` |
| **`FG8_3fam_struct`** | **`new`** | **`25`** | **`100`** | **`0.0329 [0.0229, 0.0430]`** | **`0.5511 [0.4132, 0.6909]`** | **`0.2452 [0.2117, 0.2823]`** | **`-0.0379 [-0.0614, -0.0169]`** | **True** | **`-0.0476 [-0.0759, -0.0226]`** | `0.6550 [+0.3991, +0.8112]` | `0.9297 [+0.8212, +0.9656]` |
| `foldwise_set_aware_constant` | `pooled` | `50` | `175` | `0.1186 [0.0924, 0.1458]` | `1.3080 [1.0885, 1.5272]` | `0.4920 [0.4351, 0.5503]` | `0.0000` (ref) | — | `-0.0065 [-0.0191, +0.0004]` | `0.4302 [+0.2155, +0.6144]` | `0.6246 [+0.4629, +0.7687]` |
| `static_gate6_cohort_ordinal` | `pooled` | `50` | `175` | `0.1251 [0.0989, 0.1525]` | `1.3768 [1.1502, 1.6101]` | `0.5027 [0.4483, 0.5588]` | `+0.0065 [-0.0004, +0.0191]` | False | `0.0000` (ref) | `0.4157 [+0.2076, +0.5910]` | `0.5691 [+0.4036, +0.7289]` |
| `candidate-fsc-v1` | `pooled` | `50` | `175` | `0.0684 [0.0528, 0.0866]` | `1.0034 [0.8037, 1.2321]` | `0.3447 [0.3029, 0.3885]` | `-0.0502 [-0.0726, -0.0290]` | True | `-0.0567 [-0.0801, -0.0348]` | `0.7746 [+0.6115, +0.8809]` | `0.8985 [+0.8026, +0.9573]` |
| `FG8_3fam_struct` | `pooled` | `50` | `175` | `0.0685 [0.0526, 0.0865]` | `0.9142 [0.7530, 1.0805]` | `0.3403 [0.2967, 0.3866]` | `-0.0501 [-0.0747, -0.0263]` | True | `-0.0566 [-0.0822, -0.0323]` | `0.8515 [+0.7584, +0.9050]` | `0.8897 [+0.8065, +0.9433]` |

---

## 3. Exact Data Pull & Local Lean Build Required on `skampere1`

1. **Pull VeriBench `Exp 175` (`1,024` `VB256` Lean-checked runs + `28` countermodels), `Exp 171` (`51` natural truth pairs), and `Slim 41` (`$0`, `0` model calls):**
   `/lfs/skampere1/0/brando9/veribench` is currently at commit `04c9d7143f`. Run in detached read-only worktrees:
   ```bash
   git -C /lfs/skampere1/0/brando9/veribench fetch origin main
   git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_exp175_ro f2c6e4cecd
   git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_exp171_ro 389c296d57
   git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_slim41_ro 3f62146ef7dbbec57afcee8307fe7a51b6ce2e36
   ```
2. **Hydrate `Lean 4.22.0 + Mathlib v4.22.0` cache in a disposable copy to run `Lean.collectAxioms` on all `100` rated Experiment 09 artifacts (`$0`, `0` model calls, never modifying `rating_task_packet/`):**
   `/lfs/skampere1/0/brando9/.elan/bin/{lean,lake}` already exist on `skampere1`. Run:
   ```bash
   cp -a experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task /tmp/lean_packet_work
   cd /tmp/lean_packet_work && ~/.elan/bin/lake exe cache get && ~/.elan/bin/lake build veribench
   ```
   Then run Experiment 23's `AUDIT_SNIPPET` (`Lean.collectAxioms`) across all `100` `agent_1..agent_4.lean` files in `/tmp/lean_packet_work` (`8` workers, `~6–10` minutes CPU).

---

## 4. Ranked Follow-On Study Design (Respecting Experiment 33 `Target A` / `Target B` / `Target C` Separation)

| Rank & Priority | Study Design | Validation Target & Overlap | Exact Falsifier / Pass Gate | Suggested Model + Effort + Harness |
| --- | --- | --- | --- | --- |
| **`1. [p 10/10]`** | **Design A — Zero-prover-call Lean countermodel & acceptance triangulation on `Exp 175` (`1,024` `VB256` runs, `28` Lean countermodels)** | `Target A` judge soundness against `Target B` countermodels & `24` agent-by-split acceptance strata (`8/25` task overlap with `Exp 09`; `$0` prover calls). | **Falsified** if confident full-coverage false-pass rate $\Pr(P_{\text{judge}}(5) \ge 0.80 \lor \mathbb{E}[\text{judge}] \ge 4.5 \mid \text{countermodel}) > 0.10$ on the `28` countermodels (`21` tasks; `n >= 60` independent tasks required for `<= 5%` certification) or if any statistically separated solver pair reverses on `VB256`. | `Codex CLI` (`gpt-6-astra`, `high`), `Claude Code` (`claude-opus-5-5`, `high`), and `Antigravity CLI` (`gemini-4-argon-high`, `high`) — subscription `$0` |
| **`2. [p 9/10]`** | **Design B — `$0` local `Lean 4.22.0` kernel compilation & `collectAxioms` audit on all `100` rated Experiment 09 outputs** | Exact kernel admission (`compiles`, `sorryAx`, `Lean.ofReduceBool`) on **`100/100`** rated Experiment 09 outputs vs `95/100` static `sorry`-free scans. | Quantifies how many of the `95/100` statically `sorry`-free native files fail typechecking or rely on `Lean.ofReduceBool` via helpers, and tests `gated_kernel` (`judge * kernel_pass`) on gaming resistance without conflating compilation with human statement ratings. | CPU-only (`Lean 4.22.0 + Mathlib v4.22.0` via `lake env lean` on `skampere1`, `$0`) |
| **`3. [p 8/10]`** | **Design C — Paired `3`-condition hybrid evidence ablation on the `100` rated Experiment 09 outputs (`H4` alone vs `H4 + audited 3-valued Lean entailment` vs `H4 + UNCHECKED` length-matched control)** | Tests whether audited directional `Target B` (`candidate_spec => gold_obligation`, with candidate-free anti-triviality check and `{Proved, Refuted, Unresolved}` accounting) improves `Target A` `RPS` (`100/100` overlap). | Hybrid judge passes **only if** paired `dRPS` `95%` task-cluster CI `< 0` against **both** unassisted `H4` and the `UNCHECKED` control (`Unresolved` timeouts never treated as negative labels). | Bridge search via VeriBench `BridgeGenLib` (`claude-opus-5-5` / `gpt-6-astra` `high` CLI); `H4` scoring via `3`-family CLI ensemble |
| **`4. [p 6/10]`** | **Design D — `Target C` bounded-search prover acceptance forecaster (`400k` heartbeats / `45s` budget, scored with binary Brier loss)** | Separate `Target C` protocol-outcome forecast $\Pr(\text{accepted} \mid B)$ (`0/100` natural search labels exist today; never conflated with `Target A` human ratings or synthetic `"f = g"` controls). | **Falsified** if held-out task-clustered `95%` CI of paired `dBrier` vs base-rate constant fails to exclude `0` below `0`. | Prover search under frozen VeriBench budget (requires explicit user approval if paid API is used) |

---

## 5. Completeness, Denominators, and Caveats

- **Full denominators:** `100/100` Experiment 09 artifacts (`25/25` tasks), `75/75` Experiment 01 artifacts (`25/25` tasks), `256/256` `VB256` tasks, `256/256` `TinyVeriBench-256` tasks (`12/12` SHA-256 pins verified; **`0` failed or skipped entries**).
- **Privacy & boundaries:** `sealed/` untouched; `rating_task_packet/` unmodified; zero rater names, emails, `(rater_id, item_id)` rows, or solver source code in outputs.
- **Caveats:**
  1. **Diagnostic, not confirmation:** Static-gate vs human `RPS` runs on opened `DEV_HISTORY_445` (`no DT`).
  2. **Static flags vs Lean kernel proofs:** On `Exp09_New100` and `Exp01_Old75`, `sorry`/`axiom`/`native_decide`/vacuity/shadowing counts in this audit are comment-stripped static scans (not Lean kernel `collectAxioms`), whereas `ACCEPTANCE_10-12-2026.md` (`25/25` gold) and `gate_tiny256.csv` (`256/256` `TinyVeriBench-256`) are recorded Lean `4.22.0` compiler outputs.

---

## Appendix: Exact Source File for Every Reported Number

| Reported Quantity / Table Row | Exact Source File | Key / Filter |
| --- | --- | --- |
| Verdict, `H1..H3 = true`, `95/100` `sorry`-free, `85/100` `static_gate6`, `2/75` old `sorry`-free, `8/25` `VB256` task overlap, `0/100` `TinyVB256` SHA overlap, `04c9d7143f` local `veribench` HEAD, `12` SHA-256 pins | `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results/exp44_lean_audit_12-02-2026.json` | `hypotheses`, `inventory_and_overlaps`, `data_pull_and_ranked_design` |
| Section 1 (`6`-corpus inventory table) | `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results/exp44_corpus_inventory_12-02-2026.csv` | All `6` corpus rows |
| Per-task `N01..N25` (`task_01..task_25`) theorem counts (`1,086`), `VB256` / `TinyVB256` membership, and per-task static flags | `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results/exp44_exp09_25tasks_overlap_and_flags_12-02-2026.csv` | `25` task rows |
| Section 2 (`static_gate6` vs constant and frontier judges: `RPS`, `CE`, `TVD`, `dRPS`, `Spearman`, `Pearson` + `95%` CIs) | `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results/exp44_static_gate_vs_human_12-02-2026.csv` | `stratum in {"new", "old", "pooled"}` |
| Visual coverage & `RPS` comparison figure (`ax.grid(True)` on both panels) | `experiments/44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026/results/fig_exp44_lean_audit.png` | Generated by `scripts/run_exp44_lean_audit.py` |

## Light QA note (12-03-2026)

Light QA (12-03-2026, ub9sc, Claude Sonnet 5.5 in a headless Claude Code run, CPU reads only, no model call on the data, analysis code not re-run): re-read this whole results.md (not only the job log) and checked that the bottom line, the hypothesis table and the body tables agree; re-did the arithmetic that can be redone from the printed numbers (differences of rounded RPS values, ratios, percentage shares); confirmed every linked file in this folder exists; scanned the folder for API keys, private keys and e-mail addresses (none found). Not done: re-deriving numbers from the CSV/JSON receipts, re-running scripts or tests, independent re-review by another model (the full mega QA is a separate task).

**This experiment:** Verdict stands (feasibility audit, H1 to H3 TRUE): Lean-checked candidate outcomes do not exist locally for the 100 rated outputs; the static flags are comment-stripped text scans, not Lean kernel checks. Arithmetic checked: static_gate6 0.0805 - 0.0708 = +0.0097; 0.0329 - 0.0805 = -0.0476; 0.0424 - 0.0805 = -0.0381; pooled 0.1251 - 0.1186 = +0.0065; the 8 + 4 = 12 task overlap. The Pearson row for static_gate6_cohort_ordinal on the new cohort prints a very wide interval around -0.1035 (lower -0.5050, upper -0.0743); not re-derived.

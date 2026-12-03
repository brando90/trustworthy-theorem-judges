# QA Review: Stage 1 Experiments 35–39, `plan/`, and `experiments/README.md` (`12-01-2026`)

**Bottom line: `ship with fixes`** (`0` blockers, `4` fixes, `5` nits).

**QA Reviewer & Provenance:** Reviewed by `Gemini 4 Carbon (Medium)` in `Antigravity CLI`, with deterministic `/tmp` reproductions, float-rounding audits, privacy scans, and `/tmp` LaTeX builds executed via **`no model, python on skampere1`** (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`, `pdfTeX 3.141592653`; `$0.00` API spend; `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, and `XAI_API_KEY` unset before every CLI call; `no DT`; not Lean-checked proofs; zero tracked files edited; zero commits or pushes).

The scientific conclusions, pre-registered verdicts, bootstrap reproductions, privacy hygiene, and headline metric ordering across Experiments `35`–`39`, `plan/answer_item2.md`, and `experiments/README.md` are sound:
- Re-running `experiments/35_*/scripts/run_n1_decomposition.py`, `experiments/36_*/scripts/run_n2_rater_disjoint.py`, and `experiments/37_*/scripts/run_n4_hard_stratum.py` (plus all `8` unit tests) inside an isolated `/tmp` copy reproduced all six `.json` and `.csv` receipts **byte-for-byte** (`diff -u` exit `0`, `seed = 20261127`, `10,000` task-cluster bootstrap draws).
- Experiment `36` honestly reports **`FAIL (diagnostic)`** on `candidate-fsc-v1`'s `+0.0014` upper-bound miss on `T08` (`[-0.0407, +0.0014]`) with zero post-hoc retuning or spin.
- `python3 scripts/check_project.py` (`82` tests, `14` provenance hashes), `git apply --check plan/patch_paper_updates.diff`, `git diff --check`, and `cmp -s AGENTS.md CLAUDE.md` all pass; `.gitignore`, `paper_latex/`, and `sealed/` are untouched; zero rater names, emails, credentials, or `(rater_id, item_id)` rows appear anywhere in the new or edited files.

Fix items **1–3** before committing Stage 1 (and **4** before applying `plan/patch_paper_updates.diff`).

---

## Numbered Findings (with Severity and Exact `file:line`)

1. **`[fix]` Unescaped `%` in Experiment 35 `.tex` header crashes `build_mega_report.py` (`pdflatex` fatal error), and `.tex` fragments are not yet placed in `latex/results/` (`AGENTS.md:23`).**
   - **Where:**
     - `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/35_between_vs_within_cohort_correlation_decomposition.tex:5`
     - `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/36_per_rater_and_leave_rater_out_diagnostic.tex:1-34`
     - `experiments/37_evaluate_fsc_judges_on_hard_non_ceiling_stratum_of_175_outputs_start_01Dec2026/37_hard_non_ceiling_stratum_diagnostic.tex:1-34`
     - `plan/helpers/h3.md:22`, `plan/helpers/h5a.md:19`
   - **Details:** Line `5` of `35_between_vs_within_cohort_correlation_decomposition.tex` writes `%% headline: ... 85.9% ... 89.3% ... 50.1% ...` with unescaped `%`. In `~/agents-config/skills/mega-tech-report/build_mega_report.py:67`, `m['headline']` is spliced verbatim into a LaTeX `longtable` row (`{i} & {m['result-date']} & {r['num']} & {m['headline']} \\`), so `85.9%` comments out the rest of the row including `\\` and crashes `pdflatex` at `mega_results.tex:15` (`! Extra alignment tab has been changed to \cr`). Verified in a `/tmp` copy of `latex/`: escaping those three `%` signs to `85.9\%`, `89.3\%`, and `50.1\%` makes `build_mega_report.py --latex-dir /tmp/qa_latex_fix` compile `mega_tech_report.pdf` cleanly. In addition, per `AGENTS.md:23` (Rule 93), result fragments belong in `latex/results/NN_<slug>.tex` with `latex/mega_tech_report.pdf` rebuilt before committing to `main` (and `latex/results/_TEMPLATE.tex:26-29` includes a `\subsection*{Appendix: methods, harness and model}` block with `results.md`/Doc links, which `35_*.tex`, `36_*.tex`, and `37_*.tex` omit—though they do state harness and model in `\subsection*{Bottom line}`). Update `plan/helpers/h3.md:22` and `plan/helpers/h5a.md:19` if you want Stage-2 helpers to write into `latex/results/` (or warn them to escape `%` and `_` in `%% headline:`).

2. **`[fix]` Stale `T05` mean (`4.38` instead of `4.41`) in Experiment 36 `results.md` prose (`4.74 - 4.38 = 0.36 != 0.33`).**
   - **Where:** `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results.md:56`
   - **Details:** Line `56` states: *"knows `T08`'s personal `+0.33`-point higher leniency relative to `T05` (`4.74` vs `4.38`)"*. On the committed `251`-rating CSVs (`results/n2_rater_disjoint_12-01-2026.json`, `track_a_fixed_per_rater_slices.T05.models.slice_constant.mean_human`), `T05`'s mean is **`4.41`** and `T08`'s mean is **`4.74`**, giving `4.74 - 4.41 = +0.33` (matching Track B's `+0.330` / `-0.330` constant bias in `results.md:49,51` and `results/n2_summary_table_12-01-2026.csv:44,47`). The `4.38` figure (`5 * 0.8760`) came from the older `11-24-2026` `247`-rating sync (`experiments/26_.../RESULTS_old_and_new_06_08_08_and_certjudge_11-24-2026.md:72`) prior to `T05`'s `11-26` score edits. Change `4.38` to `4.41`.

3. **`[fix]` Hardcoded stale `Rest` item/task counts (`46/25t` instead of `48/22t`) in Experiment 36 figure axis labels and script docstring.**
   - **Where:**
     - `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/scripts/run_n2_rater_disjoint.py:12,461,483`
     - `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results/fig_n2_rater_disjoint.png`
   - **Details:** In `run_n2_rater_disjoint.py`, line `461` hardcodes `"Rest\n(46/25t)"` for Panel A and line `483` hardcodes `"Train {T05,T08} -> Rest\n(46 items, 25t)"` for Panel B (and docstring line `12` writes `(45 items, 25 tasks)`). In the actual data (`results/n2_summary_table_12-01-2026.csv:30,50` and `results.md:7,39-41,53-54`), `Rest` (`non-{T05, T08}`) spans **`48` items across `22` tasks** (`51` live ratings). (This pre-run estimate in `PREREG.md:16` `>=45 items across 25 tasks` and `run_n2_rater_disjoint.py:12,461,483` also confirms `PREREG.md` and the script were written before observing the `Rest` output.) Format those two labels dynamically from `track_a["Rest_non_T05_T08"]["n_artifacts"]` / `["n_tasks"]` (`48/22t` and `48 items, 22t`) and regenerate `fig_n2_rater_disjoint.png`.

4. **`[fix]` `plan/patch_paper_updates.diff` overflows ICML's 8-page main-body limit onto Page 9 when compiled, and leaves `tab:data`'s caption at `247` ratings.**
   - **Where:**
     - `plan/patch_paper_updates.diff:6,62-76,93-141`
     - Target context: `paper_latex/ICML_2027_Trustworthy_Judges/05_data.tex:17`, `README_11-24-2026.md:6`
   - **Details:** `git apply --check plan/patch_paper_updates.diff` passes (`exit 0`) and every number inserted in the `160`-line diff traces cleanly to its source experiment file (`Exps 26, 27, 28, 29, 30, 32, 34, 35, 36, 37`). However, compiling `00_main.tex` (`pdflatex` + `bibtex` + `pdflatex` × 2) in `/tmp` before versus after applying `plan/patch_paper_updates.diff` shows that before the patch `\section{Limitations}` is on page `7` and `\section{Conclusion}` ends on **page `8`** (`14` total pages), whereas after applying the patch both `\section{Limitations}` and `\section{Conclusion}` spill onto **page `9`** (`15` total pages), exceeding the ICML 8-page main-body limit (and `README_11-24-2026.md:6` in the diff header context still claims `7 main pages + references + appendix A to H`). In addition, `patch_paper_updates.diff:72-73` updates `Table 1` (`tab:data`) rows in `05_data.tex` to `247 / 250 / 254` and `442 / 445 / 449`, but leaves `05_data.tex:17` (`\caption{Data sets. Ratings of the new set are a first wave (247 of 3{,}300 sheet rows returned).}`) unpatched at `247`. Trim ~20–25 lines of main-body prose (or move detailed Stage-1 numbers to the appendix) and update `05_data.tex:17` + `README_11-24-2026.md:6` before applying `plan/patch_paper_updates.diff`.

5. **`[nit]` Double-rounding (`0.13324979 -> 0.133250 -> 0.1333`) on one CI endpoint in Experiment 36 `results.md:34`.**
   - **Where:** `experiments/36_evaluate_fsc_judges_per_rater_and_leave_rater_out_on_100_new_outputs_start_01Dec2026/results.md:34`
   - **Details:** Across all `48` rows of tables in Experiments `35`, `36`, and `37`, every cell matches the raw JSON floats to printed precision except `T12` `slice_constant` `RPS` upper bound on `results.md:34`, which prints `0.1333`. In `results/n2_rater_disjoint_12-01-2026.json` (`track_a_fixed_per_rater_slices.T12.models.slice_constant.RPS_ci95[1]`), the exact float is `0.13324978808131235` (`0.1332` at 4 decimals; it rounded to `0.133250` in the 6-decimal CSV `n2_summary_table_12-01-2026.csv:16` and was rounded a second time to `0.1333`, `diff = 5.02e-5`, just above `5e-5`).

6. **`[nit]` Cold-runnable SHA-256 reproduction in `plan/helpers/h3.md:11` and `experiments/38_*/PREREG.md:18` depends on `ensure_ascii=False` and `scripts/prompts.py` working directory; `plan/plan.md:12` misnames `build_requests.py`.**
   - **Where:**
     - `plan/helpers/h3.md:11`
     - `experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/PREREG.md:18`
     - `plan/plan.md:12`
   - **Details:** Verified directly on `skampere1`: `/lfs/skampere1/0/brando9/at3449/pkg/requests.jsonl` (`300` lines) has SHA-256 `6f599983...`, `/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test/inputs/items.jsonl` (`75` lines) has SHA-256 `ad9ed552...`, and the rendered `225`-line old-set H2 JSONL matches SHA-256 **`d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483`** **if and only if** the script adds `vb100/.../scripts` to `sys.path`, `chdir`s into `vb100/...`, passes `it["candidate_file"]` (or its basename) to `prompts.render("H2_human_mirror_conventions_demos", it, cand, cname)`, uses dict key order `id, item, task, split, repeat, system, user`, and serializes with **`json.dumps(row, ensure_ascii=False)`** (Python's default `ensure_ascii=True` yields `16fdb8d7d0c19ce6...`). Mentioning `ensure_ascii=False` and `scripts/prompts.py` in `h3.md:11` / `PREREG.md:18` prevents a cold agent from hitting a hash mismatch. Also, `plan/plan.md:12` refers to `(build_pkg.py)`, whereas the actual builder in `/lfs/skampere1/0/brando9/at3449/pkg/` is `build_requests.py`.

7. **`[nit]` `plan/helpers/h5a.md` omits the explicit subscription-lane priority (`Vals` and `Stanford` first) for the outer helper agent.**
   - **Where:** `plan/helpers/h5a.md:6,9,16` (compare `plan/helpers/h3.md:10` and `plan/plan.md:28`)
   - **Details:** Because Experiment `39` (`N5 Part A`) makes `0` model calls inside its Python script, `h5a.md` enforces `CPU only, $0, 0 model calls` (`:6`), `new frontier run IDs only` (`:9`), `unset OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY` (`:16`), and naming both the outer agent `model + harness` and `"no model, python on <hostname>"` in `results.md` (`:18`). However, unlike `h3.md:10` and `plan/plan.md:28`, `h5a.md` itself does not state that the outer coding agent executing `h5a.md` must be a frontier model launched on the **Vals or Stanford subscription lanes first** (`claude-vals`, `claude-stanford`, `vals-codex`, `codex-su`), with no paid API / no extra charges. Adding one clause in `h5a.md:16` makes the file self-contained if read standalone.

8. **`[nit]` Experiment 36 slice label in `experiments/README.md:29` and legend placement in `fig_n1_between_vs_within.png`.**
   - **Where:**
     - `experiments/README.md:29`
     - `experiments/35_decompose_pooled_judge_correlations_between_and_within_50_tasks_start_01Dec2026/scripts/run_n1_decomposition.py:499,506,538` (`results/fig_n1_between_vs_within.png`)
     - `plan/answer_item2.md:2`
   - **Details:**
     - `experiments/README.md:29` summarizes Experiment `36` as `per-rater (T05, T08, Rest_5raters)`, omitting standalone `T12` and `T06` and inventing the token `Rest_5raters` (`results.md` calls it `Rest` and the CSV/JSON call it `Rest_non_T05_T08` per the one-term-per-concept rule).
     - In `fig_n1_between_vs_within.png`, `loc="lower right"` legends overlap the `Set Const (50t)` bar in Panel A (where negative `r_win = -0.0286` also plots leftward on top of `r_bet = +0.6531`) and the `20t F8 (test)` green bar in Panel B.
     - In `plan/answer_item2.md:2`, `docs/EXAMINER_NOTE_11-25-2026.md:7,11-13` spans blank line `12` between lines `11` and `13` (`:7,11,13` is exact).

9. **`[nit]` Terminology (`cells`), restrictive local `0600`/`0700` file modes, and top-level `experiments/` folder policy.**
   - **Where:**
     - `plan/helpers/h3.md:15,21`, `plan/helpers/h5a.md:18`, `experiments/35_*/results.md:56`, `experiments/37_*/results.md:45`
     - `experiments/35_*` .. `experiments/39_*`, `plan/`
   - **Details:**
     - Under `scientific-terminology/SKILL.md:38`, prefer `table entries` / `items` over `cells` in `h3.md:15,21` and `h5a.md:18` (`35` and `37` wrote `items/entries (cells)`).
     - New directories/files under `experiments/35..39` and `plan/` were created with mode `0700`/`0600` (`umask 0077`). Git normalizes regular files to `100644` upon commit, so this does not affect Git history, though `chmod -R go+rX` helps multi-user local reads on `skampere1`.
     - `AGENTS.md:113` says to keep only `02`, `09`, and `15` at the top level of `experiments/` and archive completed analyses, though `main` already keeps `20`–`34` at top level, so `35`–`39` match current `main` layout.

---

## Audit Summary Against All 8 Requested Checks

1. **Receipt & source-line number reconciliation + `/tmp` reproduction (`seed = 20261127`, `10,000` draws):**
   - **Reproducibility:** `cp -r` of Experiments `35`, `36`, `37` into `/tmp/qa_ttj_repro_da383ddd` (with `results/` deleted beforehand and `OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY` unset) passed all `8` unit tests and regenerated `n1_decomposition_12-01-2026.json`, `n1_summary_table_12-01-2026.csv`, `n2_rater_disjoint_12-01-2026.json`, `n2_summary_table_12-01-2026.csv`, `n4_hard_stratum_12-01-2026.json`, and `n4_summary_table_12-01-2026.csv` **bit-for-bit identically** (`0` byte diffs).
   - **Numbers in `results.md`, `.tex`, `experiments/README.md`, and `plan/answer_item2.md`:** Checked `1,235` decimal tokens and every table row/column across Experiments `35`–`37`, plus all `21` `file:line` citations in `plan/answer_item2.md` against Experiments `25`, `26`, `27` (`11-24` and `11-30`), `29`, `30`, `34`, and `docs/EXAMINER_NOTE_11-25-2026.md`. Only two discrepancies were found: Finding **#2** (`4.38` vs `4.41` in `experiments/36_*/results.md:56`), Finding **#3** (`46/25t` vs `48/22t` in `fig_n2_rater_disjoint.png`), and Nit **#5** (`0.13324979 -> 0.1333` double-rounding in `experiments/36_*/results.md:34`).
2. **Pre-registration integrity (`PREREG.md` before results; zero post-hoc tuning; Exp 36 `FAIL`):**
   - Verified by both filesystem `mtime` chronology (`35`: `PREREG.md` `12:08:36` < script `12:16:39` < JSON `12:49:29` < `results.md` `12:54:09`; `36`: `PREREG.md` `12:15:44` < test `12:28:34` < JSON `12:50:50`; `37`: `PREREG.md` `12:15:45` < test `12:26:34` < script `12:28:41` < JSON `12:52:37`) and content (`36/PREREG.md:16` estimated `Rest` as `>=45 items across 25 tasks` before observing `48` items across `22` tasks; `35/PREREG.md:15` used the `0.85` threshold from `plan/input_state.md:101`; `36/PREREG.md:18` used the `+0.02` margin from `plan/input_state.md:109`).
   - **Experiment 36 `FAIL (diagnostic)`:** Applied strictly as written in `PREREG.md:16,44-45`. `candidate-fsc-v1`'s paired `dRPS` CI against `T08`'s LOTO constant (`[-0.0407, +0.0014]`, `results.md:5,8,17,20,31`) missed `< 0` by `+0.0014`, triggering overall `FAIL (diagnostic)` without retuning thresholds, switching primary judge to `FG8_3fam_struct`, or softening the headline verdict (`README.md:5`, `results.md:5,20`, `36_*.tex:5,9`, `experiments/README.md:29`, `plan/plan.md:26,35`).
3. **Metric ordering & plot grids:**
   - Every results table in `35/results.md:23,39`, `35/*.tex:18`, `36/results.md:24,47`, `36/*.tex:18`, `37/results.md:23`, `37/*.tex:18`, and all three `.csv` summaries puts `RPS`, `CE`, and `TVD` first, with `Spearman` and `Pearson` strictly secondary at the end.
   - All six matplotlib axes across the three figures call `ax.grid(True, ...)` (`35/scripts/run_n1_decomposition.py:505,537`, `36/scripts/run_n2_rater_disjoint.py:475,495`, `37/scripts/run_n4_hard_stratum.py:384,407`), visually confirmed on all three rendered `.png` files.
4. **No overclaiming:**
   - Nothing claims `"works"`, `"trustworthy"`, or `"certified"` from beating a constant forecast. `plan/answer_item2.md:8` and `35/results.md:5` keep Experiment `27` at `promising, not works`. Every `DEV_HISTORY_445` file (`35`, `36`, `37`, `38`, `39`, `plan/plan.md`, `experiments/README.md:28-30`) explicitly states `diagnostic, not confirmation`, `no DT`, and `not Lean-checked proofs`. Experiment `35` frames `PASS (diagnostic)` strictly as a descriptive covariance/rank decomposition on an opened panel (`35/results.md:5,64`).
5. **Privacy, credentials, and protected paths:**
   - Automated scan against all `33` Experiment `09` participant full names, name tokens, aliases, and emails (plus `Max Sieb` and excluded/prospect names) found **zero** rater names, **zero** emails, **zero** `(rater_id, item_id)` rows, and **zero** API keys/tokens across `experiments/35..39/`, `plan/`, and `experiments/README.md` (roster IDs `T01..T30`, `V01..V04`, `A1` only). `.gitignore`, `CLAUDE.md`, `paper_latex/`, and `sealed/` have zero diffs.
6. **True model & harness attribution:**
   - All Stage-1 CPU runs accurately report `no model, python on skampere1` (`Python 3.12.3`, `NumPy 2.2.6`, `SciPy 1.17.1`, `Matplotlib 3.10.8`), `$0.00`, `0` model calls, while distinguishing cached upstream judge forecasts (`GPT-6 Astra`, `Claude Opus 5.5`, `Gemini 4 Argon`) and Stage-1 orchestration (`Claude Opus 4.6 (thinking)` in `Antigravity CLI` in `plan/plan.md:3`, `plan/STAGE1_DONE.md:3`). No file claims a model ran when it did not.
7. **Helper prompts `plan/helpers/h3.md` and `plan/helpers/h5a.md`:**
   - Both start cold in plain direct text (no markdown title/role-play preamble, no timing/human-mimicry text), define `ub9sc` / `ub9` on line `2`, unset all four API keys before CLI calls (`h3.md:10`, `h5a.md:16`), forbid commits/pushes/`.gitignore`/`sealed/`/`paper_latex/` edits, and require `results.md` to name model and harness (`h3.md:21`, `h5a.md:18`). `h3.md:10,13-14` explicitly enforces frontier models only (`gpt-6-astra` high, `claude-opus-5-5` high), `$0` plan-only spend (`80%` weekly quota cap), and `Vals` + `Stanford` wrappers first; see Nits **#6** and **#7** for `ensure_ascii=False` in `h3.md:11` and adding the outer-agent `Vals`/`Stanford` lane line in `h5a.md:16`.
8. **`plan/patch_paper_updates.diff` (`git apply --check` + number trace, not applied):**
   - `git apply --check plan/patch_paper_updates.diff` exited `0` (not applied; `paper_latex/` remains clean), and every inserted number traces to its source receipt in `Exps 26, 27 (11-30), 28, 29, 30, 32, 34, 35, 36, 37`. Fix Finding **#4** (page-9 main-body overflow + `05_data.tex:17` `tab:data` caption still saying `247`) before applying.

---

## What Could Not Be Checked

1. **Remote `~/agents-config` refresh:** `git -C ~/agents-config pull --ff-only` failed with `error: cannot open '.git/FETCH_HEAD': No space left on device` on `/dfs/scratch0/brando9/agents-config`; QA read the local `/dfs/scratch0/brando9/agents-config/INDEX_RULES.md` and `skills/mega-tech-report/build_mega_report.py` as present on disk.
2. **Live Google Sheets / Google Docs / Drive links:** Network/OAuth checks against live Google Sheets (`33` + `T30`) and companion Google Docs were not run; rating counts (`247`, `250`, `251`, `254`) were verified against the committed CSV snapshots and SHA-256 manifests in `experiments/09_*/`, `27_*/`, `28_*/`, and `29_*/`.
3. **Live subscription CLI auth and weekly quota headroom (`Experiment 38` / `plan/helpers/h3.md`):** Per instructions (`0` model calls, API keys unset), no live smoke calls were made against `vals-codex`, `codex-su`, `claude-vals`, or `claude-stanford`.
4. **External sibling-repo primary checkouts (`brando90/cert-judge` Exp 41/67, `brando90/veribench` Exp 171/175):** Historical counts cited in `patch_paper_updates.diff:131` (`17` mismatched + `7` matched + `1` missing = `25` tasks; `20` tasks in the `59`-artifact corrected-label set) were verified against `experiments/26_*/RESULTS_old_and_new_06_08_08_and_certjudge_11-24-2026.md:27,49-50` and `paper_latex/ICML_2027_Trustworthy_Judges/05_data.tex:14`, not re-audited from a separate `cert-judge` checkout (whereas `/lfs/skampere1/0/brando9/vb100` Exp `100` and `/lfs/skampere1/0/brando9/at3449` on `skampere1` *were* inspected directly).

# 12-02-2026: Experiment 49 — Lean outcomes do not yet validate the judge

> **Relabeled 12-03-2026 (ub9sc, Brando's goal statement 08:26-08:33 PT): OFF-TARGET, context only.** This experiment asks whether a judge predicts whether Lean admits a file. The project is a formal-spec judge (does a judge catch false, inconsistent, vacuous or incomplete specs, against VeriBench gold specs and human ratings); Lean admission is not a target and this result is never the headline. Numbers below are unchanged.

As of 12-02-2026 22:45 PST. Lane: **personal-codex**, host **skampere1**. Analysis: **deterministic CPU code, no model call**, Python/NumPy/SciPy. New checks: **Lean 4.22.0 + Mathlib 79e94a09**, no differential testing (no DT). Codex execution configured for `gpt-6-astra`, `ultra`; cached judge models/harnesses listed below.

**Bottom line: overall semantic validation INCONCLUSIVE. G0 (human agreement of the clean-compilation target): NOT SUPPORTED; H1 (rank agreement on the operational target): INCONCLUSIVE; H2 (validation-selected frontier versus CONST on the operational target): NOT SUPPORTED.** The usable expanded judge evaluation has no additional forecast tasks and is underpowered under the requested 40-additional-task rule. The inventory itself exceeds that rule: 50 additional tasks have saved positive semantic receipts, but there are no negative semantic examples in that natural-output panel and zero exact candidate-hash joins to the rated packet. These results neither validate nor refute the cert-judge behavioral proxy; that proxy was not scored in this experiment.

On the observed rated files, clean compilation passes **1/99**; ordinary compilation passes **86/99**, with **1 unresolved of 100 planned**. The clean-target human forecast has test ranked probability score (RPS) **0.0550 [0.0316, 0.0902]**, versus CONST **0.0550 [0.0316, 0.0902]**; paired difference **0.0000 [0.0000, 0.0000]**. The frozen G0 rule is not weakened after this result.

## Preregistered verdicts
| Test | Literal verdict | Evidence and decision rule |
|---|---|---|
| G0: clean compilation predicts human distributions | NOT SUPPORTED | RPS upper difference bound must be below zero; CE/TVD must not increase. Observed dRPS 0.0000 [0.0000, 0.0000]. |
| H1: operational versus human judge ranking | INCONCLUSIVE | Kendall tau-b undefined; 0/10000 finite draws. Required tau >=0.5 and lower bound >0; fewer than 90% finite draws gives INCONCLUSIVE. |
| H2: selected frontier versus binary CONST | NOT SUPPORTED | Selected `H2_astra` by validation RPS, lexicographic tie break. Test dRPS 0.0000 [0.0000, 0.0000]; upper bound must be below zero. |
| H1 and H2 on semantic truth | INCONCLUSIVE | No matched semantic target on the human panel; additional saved truths are all positive. Compilation is not substituted for semantic truth. |

## RPS, cross-entropy (CE), total variation distance (TVD): human test panel
Lower is better. Every interval is a paired whole-task percentile bootstrap (10,000 draws; seed 20261202), with training fits and validation selection fixed. RPS is expected individual-rating RPS, including irreducible human disagreement; CE is in nats, clipped at 1e-6. TVD is a distributional distance, not a strictly proper scoring rule. Correlations are secondary. p-val=n/a: decisions use the preregistered interval rules.
| Forecast | RPS [95%] | CE [95%] | TVD [95%] | dRPS vs CONST [95%] | Spearman [95%] | Pearson [95%] |
|---|---|---|---|---|---|---|
| CONST | 0.0550 [0.0316, 0.0902] | 0.9373 [0.4575, 1.7234] | 0.3752 [0.3416, 0.4185] | 0.0000 [0.0000, 0.0000] | undefined | undefined |
| H2_astra | 0.0865 [0.0784, 0.0962] | 0.8295 [0.5898, 1.1039] | 0.4487 [0.4144, 0.4872] | 0.0315 [0.0024, 0.0522] | 0.5039 [0.1654, 0.7675] | 0.8472 [0.0701, 0.9706] |
| H2_opus | 0.0807 [0.0772, 0.0851] | 0.7377 [0.5646, 0.9573] | 0.4295 [0.4083, 0.4573] | 0.0256 [-0.0078, 0.0465] | 0.4631 [-0.0580, 0.6089] | 0.9090 [-0.0580, 0.9861] |
| H3_astra_native_probs | 0.0313 [0.0077, 0.0594] | 0.6029 [0.1484, 1.2183] | 0.2021 [0.0936, 0.3262] | -0.0238 [-0.0473, -0.0021] | 0.3739 [0.0000, 0.6171] | 0.8376 [0.0645, 0.9766] |
| Lean_clean_conditional | 0.0550 [0.0316, 0.0902] | 0.9373 [0.4575, 1.7234] | 0.3752 [0.3416, 0.4185] | 0.0000 [0.0000, 0.0000] | undefined | undefined |
| h4_agy_argon | 0.0225 [0.0074, 0.0412] | 0.3895 [0.1825, 0.6441] | 0.2047 [0.1349, 0.2822] | -0.0325 [-0.0548, -0.0187] | 0.4383 [-0.0134, 0.7522] | 0.9254 [-0.0308, 0.9784] |
| h4_agy_opus | 0.0344 [0.0256, 0.0458] | 0.5440 [0.4208, 0.7057] | 0.3262 [0.2896, 0.3629] | -0.0207 [-0.0508, -0.0031] | 0.2532 [-0.1131, 0.5100] | 0.8931 [-0.0740, 0.9708] |
| h4_codex_astra | 0.0246 [0.0043, 0.0505] | 0.4076 [0.1190, 0.7807] | 0.1657 [0.0766, 0.2727] | -0.0304 [-0.0507, -0.0149] | 0.5468 [-0.1032, 0.7815] | 0.8981 [-0.0238, 0.9857] |
| shuffled_Lean_control | 0.0550 [0.0316, 0.0902] | 0.9373 [0.4575, 1.7234] | 0.3752 [0.3416, 0.4185] | 0.0000 [0.0000, 0.0000] | undefined | undefined |
| theorem_ratio | 0.0534 [0.0228, 0.0959] | 0.9119 [0.3867, 1.7367] | 0.3491 [0.2971, 0.4146] | -0.0016 [-0.0096, 0.0068] | 0.1010 [-0.1498, 0.4094] | -0.0247 [-0.1316, 0.0496] |

## Binary clean-compilation test panel
Binary RPS is Brier loss. These forecasts predict bounded clean acceptance only. A compiler failure or rejected source token does not establish false specifications. The fit uses the training labels only; a one-class training panel uses the preregistered smoothed constant fallback.
| Forecast | RPS/Brier [95%] | CE [95%] | TVD [95%] | dRPS vs CONST [95%] | AUROC [95%] | Spearman [95%] | Pearson [95%] |
|---|---|---|---|---|---|---|---|
| CONST | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| H2_astra | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| H2_opus | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| H3_astra_native_probs | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| h4_agy_argon | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| h4_agy_opus | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| h4_codex_astra | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| shuffled_Lean_control | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |
| theorem_ratio | 0.0001 [0.0001, 0.0001] | 0.0123 [0.0123, 0.0123] | 0.0122 [0.0122, 0.0122] | 0.0000 [0.0000, 0.0000] | undefined | undefined | undefined |

AUROC means area under the receiver operating characteristic curve. Undefined correlations/AUROC are retained, not replaced with zero. All finite-draw counts, paired CE/TVD differences, means, and signed biases are in [summary.json](results/summary.json). Single cached configuration per judge; no new repeats were run. H2 uses three saved repeats per file.

## Denominators and missingness
| Split | Observed tasks | Observed files | Ratings on observed files | Clean positives | Compiler positives |
|---|---:|---:|---:|---:|---:|
| test | 10 | 39 | 120 | 0 | 35 |
| train | 10 | 40 | 129 | 0 | 33 |
| val | 5 | 20 | 63 | 1 | 18 |

Planned input: 316 ratings, 100 files, 25 tasks, four files per task. All candidate hashes match the native packet commitment. Split: cert-judge 69C, 10 train / 5 validation / 10 test tasks. Human data and judge settings were exposed in earlier studies: this is a diagnostic replication, not an independent sealed human test. H3 demonstrations used a historical split and are not newly disjoint from the 69C test tasks.

Unresolved files: `native-heavy-11-11-2026__item017`. They remain in [lean_outcomes.json](results/lean_outcomes.json). Comparisons condition on observed files; task clusters may therefore differ in size. This can bias results if runtime is related to task difficulty. Timeouts are not negative labels.

## Inventory: adding tasks versus changing the target
| Source | Files / tasks | Beyond rated tasks | Status |
|---|---|---|---|
| TTJ native packet, new Lean checks | 100 / 25 planned | 0 | 99 resolved; operational compile target only |
| Tiny256 historical experiment 145 | 1024 / 256 | 980 files / 245 tasks | Names/axioms acceptance has documented wrong-proposition and audit weaknesses; excluded as semantic truth |
| VeriBench experiment 171 saved accepted truth | 51 / 51 | 50 files / 50 tasks | All positive, zero native candidate-hash matches; saved certificates, not replayed by this experiment |
| Independently checked Tiny256 extension | 40 / 40 | 40 files / 40 tasks | Ordinary compile 40; clean compile 0; status counts `{'checked': 40}` |

The extension uses one existing GPT-6 Astra (Terminus 2) solver file on each of the first 40 eligible tasks in the fixed SHA-256 order. It measures compiler yield, not judge validity. No extra frontier call was made because G0 did not support the compilation target. Fifty saved semantic positives do not repair the missing human-target join or provide negative examples. Source revision, task mapping, candidate/reference hashes, adapter/private-scope flags, and source byte hashes are in [extended_inventory.json](results/extended_inventory.json). The source universe is historical VeriBench Tiny256 within public veribench@1.3; this is not a new run of the full public release. No duplicate task copies are counted as additional tasks.

## Controls and interpretation
- Actual Lean positive control accepted; false theorem rejected; `sorry`, added axiom, and `native_decide` controls rejected by the clean target. A proved vacuous theorem passes clean compilation. This is a direct demonstration that clean compilation alone does not establish semantic coverage.
- The first control run collided with Lean's existing `control` declaration; renamed to `ttj49_control` before any native check. The failure transcript is retained. The 120-second file limit was not increased after observing timeouts.
- Source-token counts among all planned rated files (not disjoint): {'native_decide': 98, 'sorry': 5}. Tokens are counted after stripping nested comments and strings. This is a source gate, not transitive axiom certification.
- The human rubric explicitly asks for statement coverage, not proof quality. Rejecting an entire artifact because it contains a `native_decide` test can therefore reject a highly rated statement set. No negative compiler label is interpreted as a semantic counterexample.
- CONST is the training artifact marginal. The strong simple baseline is theorem-count ratio (six-class conditional histogram for the human target; train-only logistic map for the binary target). Verified visible-test results for the exact native packet were not found, so that baseline is unavailable rather than filled with invented passes.
- Oracle and shuffled controls, exact loss identities, task resampling, constant-target degeneracy, and lexical handling are checked in `scripts/test_analysis.py`. The one-bin conditional forecast equals CONST exactly, avoiding floating-point differences that could trigger a spurious strict decision.

## Harnesses, models, calls and spending
| Work | Harness and model | New calls | Input / output tokens billed here | Cost |
|---|---|---:|---|---:|
| Inventory, joins, losses, bootstrap | Deterministic CPU Python; no model call | 0 | 0 / 0 | $0.00 |
| New compiler outcomes | Lean 4.22.0, pinned Mathlib; no model | 0 | 0 / 0 | $0.00 |
| Cached H2_astra / H3_astra / h4_codex_astra | Codex CLI, gpt-6-astra, high; historical prompt versions H2/H3/H4 | 0 | 0 / 0 | $0.00 |
| Cached H2_opus | Claude Code, claude-opus-5-5, high | 0 | 0 / 0 | $0.00 |
| Cached h4_agy_opus | Antigravity, claude-opus-5-5-high; historical Claude CLI recovery mixture retained | 0 | 0 / 0 | $0.00 |
| Cached h4_agy_argon | Antigravity, gemini-4-argon-high | 0 | 0 / 0 | $0.00 |

Total incremental API cost: **$0.00 of $60 cap**. Cached inference costs belong to the original experiments and are not charged again. No GPU job, new solver generation, open-weight judge, email, external document, or message was sent. Pi and open-weight extras were not measured in this frontier-target study.

## Reproduction and remaining limits
Run `scripts/inventory.py`, `scripts/inventory_extra.py`, `scripts/check_lean.py`, then `scripts/check_lean.py --extra` sequentially; `scripts/analyze.py`, `scripts/test_analysis.py`, and `scripts/render_report.py` produce the tables. For scoring-only reproduction, the committed `inputs.json` and `lean_outcomes.json` are sufficient. `analyze.py --out <fresh-directory>` must reproduce `summary.json` and `predictions.json` byte-for-byte. Raw extra solver files remain in the owned runtime directory and can be re-extracted from the pinned Git revision; only hashes and outcome receipts are published; extra-file compiler stdout stays local.

The preregistration is immutable at `6e1d18a`. [AMENDMENTS.md](AMENDMENTS.md) records the timestamp correction, control-name repair, optional extension size, and missingness handling before metric scoring. Checks and transcript receipts are in `logs/`. Independent review after December 7 should attack target validity, source-gate false negatives, missingness, source/forecast joins, task independence, and constant-target statistics; see [HANDOFF.md](HANDOFF.md).

**What failed last:** the attempt to obtain a useful second target for this human-rated panel. The available compiler target and the all-positive, nonmatching semantic receipts do not settle judge correctness. No claim of certification is warranted.

## Additional historical and constructed inventory
Core614 (TTJ experiment 04) has 1352 saved historical acceptance rows on 339 tasks: 1304 files on 327 tasks outside the rated set, and 0 task overlap with the Tiny256 inventory. These historical flags have the same proposition-binding limitations and are not counted as semantic truth.
TTJ experiment 08 has 48 constructed controls over 6 families: 36 eligible certificates (18 positive, 18 negative), with the remaining cases ineligible. These demonstrate that balanced certified controls exist, but they are not independent natural VeriBench outputs and were not counted toward the additional-natural-task rule. Source hashes and aggregate counts are in extended_inventory.json; neither earlier experiment was rescored.

## Post-hoc diagnostic: ordinary compilation
This was declared after the primary result and remains exploratory. It asks whether dropping the source-token gate makes ordinary compilation useful, without changing any preregistered verdict or admitting new model calls. The same observed files, splits, train-only maps, baselines and paired task bootstrap apply.
| Human forecast | RPS [95%] | CE [95%] | TVD [95%] | dRPS vs CONST [95%] | Spearman [95%] | Pearson [95%] |
|---|---|---|---|---|---|---|
| CONST | 0.0550 [0.0316, 0.0902] | 0.9373 [0.4575, 1.7234] | 0.3752 [0.3416, 0.4185] | 0.0000 [0.0000, 0.0000] | undefined | undefined |
| ordinary_compile_conditional | 0.0511 [0.0170, 0.0884] | 0.9136 [0.3381, 1.7639] | 0.3353 [0.2550, 0.4257] | -0.0039 [-0.0168, 0.0150] | 0.2104 [-0.1983, 0.6309] | 0.4164 [-0.1671, 0.7369] |
| theorem_ratio | 0.0534 [0.0228, 0.0959] | 0.9119 [0.3867, 1.7367] | 0.3491 [0.2971, 0.4146] | -0.0016 [-0.0096, 0.0068] | 0.1010 [-0.1498, 0.4094] | -0.0247 [-0.1316, 0.0496] |

| Ordinary-compilation forecast | RPS/Brier [95%] | CE [95%] | TVD [95%] | dRPS vs CONST [95%] | AUROC [95%] | Spearman [95%] | Pearson [95%] |
|---|---|---|---|---|---|---|---|
| CONST | 0.0985 [0.0335, 0.1920] | 0.3555 [0.2020, 0.5762] | 0.2480 [0.1829, 0.3415] | 0.0000 [0.0000, 0.0000] | 0.5000 [0.5000, 0.5000] | undefined | undefined |
| H2_astra | 0.0932 [0.0277, 0.1860] | 0.3383 [0.1818, 0.5577] | 0.2336 [0.1662, 0.3300] | -0.0053 [-0.0101, -0.0004] | 0.5821 [0.4286, 0.7303] | 0.1487 [-0.1230, 0.3917] | 0.3876 [-0.1130, 0.6324] |
| H2_opus | 0.0943 [0.0288, 0.1884] | 0.3417 [0.1858, 0.5624] | 0.2363 [0.1696, 0.3317] | -0.0042 [-0.0077, -0.0004] | 0.5929 [0.4167, 0.7500] | 0.1854 [-0.1329, 0.6770] | 0.4383 [-0.1247, 0.6936] |
| H3_astra_native_probs | 0.0868 [0.0229, 0.1730] | 0.3215 [0.1633, 0.5335] | 0.2188 [0.1505, 0.3114] | -0.0117 [-0.0265, 0.0005] | 0.5857 [0.3357, 0.8000] | 0.0907 [-0.1527, 0.3020] | 0.3963 [-0.1861, 0.6548] |
| h4_agy_argon | 0.0870 [0.0230, 0.1739] | 0.3219 [0.1641, 0.5355] | 0.2185 [0.1513, 0.3101] | -0.0115 [-0.0262, 0.0009] | 0.4143 [0.0789, 0.7632] | -0.0902 [-0.4125, 0.2663] | 0.4133 [-0.3242, 0.6791] |
| h4_agy_opus | 0.0870 [0.0262, 0.1701] | 0.3223 [0.1764, 0.5205] | 0.2254 [0.1617, 0.3134] | -0.0115 [-0.0261, -0.0018] | 0.6857 [0.5809, 0.8041] | 0.1979 [0.0711, 0.4099] | 0.4748 [0.0241, 0.6807] |
| h4_codex_astra | 0.0839 [0.0193, 0.1714] | 0.3131 [0.1488, 0.5358] | 0.2079 [0.1381, 0.3022] | -0.0146 [-0.0321, 0.0009] | 0.3929 [0.0694, 0.7027] | -0.1128 [-0.4443, 0.1957] | 0.4049 [-0.1847, 0.6684] |
| theorem_ratio | 0.0979 [0.0282, 0.1978] | 0.3527 [0.1838, 0.5942] | 0.2397 [0.1679, 0.3411] | -0.0006 [-0.0053, 0.0055] | 0.4714 [0.4265, 0.5000] | -0.0786 [-0.1886, -0.0367] | -0.0705 [-0.1718, -0.0367] |

Ordinary-compilation-based human dRPS is -0.0039 [-0.0168, 0.0150]. Validation selects `h4_agy_argon`; binary test dRPS is -0.0115 [-0.0262, 0.0009]. Both RPS intervals include zero. Secondary ranking agreement is Kendall tau-b 0.6000 [-0.3333, 0.8667], also including zero. This diagnostic therefore does not rescue the claim. Full receipts: [plain_compile_exploratory.json](results/plain_compile_exploratory.json).

Degenerate intervals on the primary clean target reflect constant observed targets and fitted predictions, not reliable generalization. The complete target-construction and source restrictions remain material.

## Comparison with Grok Bot's Exp 46

As of 12-02-2026 22:34 PST, after this experiment's results.md was written. At origin/main `86b13bc`, experiment 46 has a preregistration and run logs but no results.md, so no completed verdict can be compared. Its design forecasts theorem-axiom-audited admission on constructed files and newly generated outputs, using an explicit admission probability prompt and a longer timeout. This experiment uses unchanged human-rated files, cached human-rating forecasts, a lexical whole-file gate, and a 120-second timeout. The targets, prompts and populations differ; equal numerical scores or verdicts are not expected. Ordinary compilation is exploratory here. No experiment-46 file was edited and none of its content was read before experiment 49's preregistration was pushed.

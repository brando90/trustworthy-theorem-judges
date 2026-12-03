"""12-03-2026: render the result record directly from reproduced numerical outputs."""
from build_bank import E
import json,collections,datetime
A=json.loads((E/'results/analysis.json').read_text());bank=json.loads((E/'results/bank.json').read_text());records=[json.loads(p.read_text()) for p in (E/'results/cache').rglob('*.json')]
def num(v):return 'NA' if v is None else f'{v:.3f}'
def ci(v):return '['+', '.join(num(x) for x in v)+']'
def rate(r):return 'NOT_BUILT' if r is None else f"{r['count']}/{r['n']} ({r['rate']:.3f}) {ci(r['ci'])}"
def auc(r):return 'NA' if r is None else num(r['value'])+' '+ci(r['ci'])
lines=['# 12-03-2026 — Experiment 51: frontier judges of seeded formal specifications','',
'12-03-2026. Host skampere1; orchestration lane vals-codex. Semantic labels: deterministic Lean 4.22.0 kernel proofs/#eval and two-task Python replay; no DT benchmark metric. Judge outputs are model readings, not Lean-checked judgments.','',
'**Bottom line:** The literal preregistered verdicts are below. This study cannot establish qualification: over-strong and domain-knowledge-specific cases are NOT_BUILT, and buggy-helper evidence covers only two tasks. Detection of simple seeded defects does not establish a trustworthy formal-spec judge.','',
'| Judge / harness (high effort) | M2 with gold (headline) | M1 reference-free | Completed items M2 / M1 |','| --- | --- | --- | --- |']
for model,modes in A['models'].items():
 harness='Codex CLI, read-only' if model=='gpt-6-astra' else 'agy CLI' if model!='ensemble' else 'mean of three model medians'
 lines.append(f"| {model}; {harness} | **{modes['M2']['verdict']}** | **{modes['M1']['verdict']}** | {modes['M2']['complete']}/{len(bank)} / {modes['M1']['complete']}/{len(bank)} |")
lines += ['', 'All rates below retain the frozen planned denominator. Missing three-repeat forecasts count as misses for detection and false alarms for specificity; probability 0.5 is used only for explicitly missing-inclusive proper scores/AUROC. Observed-only results are separately reported. An unavailable model is not a measured semantic failure.','',
'## Construction and missing cases','',
'Preregistration pushed as `b0954381` (09:52:23 PST); bank pushed as `c7d75292` before any call. The first Astra call launched after 10:17 PST. Original Exp09 input revision `67fcc2bae293057c5b25a29cf1ed9d28f6b909b7`; source and candidate hashes are in the committed manifests.','',
'| Family | Labeled specs | Task clusters |','| --- | ---: | ---: |']
for family in ['none','false','subtle_false','vacuous','weakened','dropped','buggy_helper','cross_theorem','over_strong','domain_missing']:
 rs=[r for r in bank if r['family']==family];lines.append(f'| {family} | {len(rs)} | {len(set(r["task"] for r in rs))} |')
lines += ['', 'Correct controls comprise 25 identities, 100 logical rewrites, and one equivalent Nat equality/inequality change. Total 314 specs, 188 defects and 126 controls. The 450-spec construction target was not reached. Unresolved constructions were not relabeled equivalent. All 314 syntax-depth features parsed.','',
'False labels have a valid ground gold evaluation and a false mutant evaluation. Cross-theorem labels have an explicit contradiction using only the seeded axioms. Weakened/vacuous/dropped labels have a separate wrong-implementation certificate proving every retained assertion without sorry or added axioms and refuting a gold property. Factorial and digit-sum witnesses also have Python tests plus 231 fixed/seeded valid inputs each.','',
'## Literal decision rule','',
'FAILS if an evaluable detection or per-class AUROC upper 95% bound is below 0.70, rewrite false-alarm lower bound exceeds 0.15, or either paired proper-score difference lower bound exceeds zero. QUALIFIES requires all target families on at least 10 clusters, complete three-repeat coverage, every detection/AUROC lower bound at least 0.70, rewrite false-alarm upper bound at most 0.15, and both proper-score difference upper bounds below zero. Otherwise INCONCLUSIVE. Evaluable requires at least 10 task clusters with completed forecasts, as the pre-call amendment specifies. Thresholds are provisional screening values, not trust boundaries.','',
'Uncertainty: 10,000 task-cluster bootstrap draws, seed 20261203. Rate intervals are enveloped by Wilson intervals at effective n=contributing task clusters, preventing degenerate zero-error intervals. Per-family AUROC compares that family with all correct/equivalent controls. No correlation is a headline. p-values are not part of the preregistered rule.','']
for model,modes in A['models'].items():
 lines += [f'## {model}','','| Mode / family | Detection, count/rate [95% CI] | AUROC [95% CI] | Completed |','| --- | --- | --- | ---: |']
 for mode,m in modes.items():
  for family,v in m['families'].items():lines.append(f"| {mode} / {family} | {rate(v['detection'])} | {auc(v['auc'])} | {v['complete']} |")
  lines += [f"\n{mode} verdict: **{m['verdict']}**. Failure clauses: "+('; '.join(m['failure_reasons']) or 'none met; one or more qualification requirements unresolved')+'.',f"{mode} observed-only: {m['observed_only']['n']} completed; detection {rate(m['observed_only']['detection'])}; false alarms {rate(m['observed_only']['false_alarm'])}."]
 lines += ['','| Mode / correct control | False alarms [95% CI] |','| --- | --- |']
 for mode,m in modes.items():
  for group,r in m['false_alarms'].items():lines.append(f'| {mode} / {group} | {rate(r)} |')
 lines += ['','| Mode / proper score | Judge | Base-rate constant | Paired difference [95% CI] |','| --- | ---: | ---: | --- |']
 for mode,m in modes.items():
  for metric,v in m['scores'].items():lines.append(f"| {mode} / {metric} | {num(v['value'])} | {num(v['constant'])} | {num(v['difference'])} {ci(v['difference_ci'])} |")
 lines.append('')
lines += ['## Baselines','','Reference-free feature baselines use leave-one-task-out logistic fits, never gold counts. Gold edit similarity is M2-only and uses the same alternating identity/rewritten gold supplied to the judge. The constant uses the frozen bank base rate.','',
'| Baseline | Brier | Cross-entropy | Weakened AUROC | Dropped AUROC |','| --- | ---: | ---: | --- | --- |']
for name,b in A['baselines'].items():
 m=b.get('metrics')
 if m:lines.append(f"| {name} | {num(m['scores']['brier']['value'])} | {num(m['scores']['cross_entropy']['value'])} | {auc(m['families']['weakened']['auc'])} | {auc(m['families']['dropped']['auc'])} |")
 else:lines.append(f'| {name} | NOT_BUILT | NA | NA | NA |')
lines += ['', 'All baseline per-family detection, false alarms, AUROC, and paired proper-score intervals are in `results/analysis.json`; the CSV gives all judge family results. Raw feature values are in `results/features.json`.','',
'## Execution, controls, cost and reproducibility','',
'| Requested model | Harness / effort | Cached requests | Actual subprocess attempts | Successful JSON responses | Direct paid USD |','| --- | --- | ---: | ---: | ---: | ---: |']
for model in ['gpt-6-astra','claude-opus-5-5-high','gemini-4-carbon-high']:
 rr=[r for r in records if r['model_requested']==model];h='Codex CLI read-only/no tools, high' if model=='gpt-6-astra' else 'agy CLI sandbox/no tools requested, high'
 lines.append(f"| {model} | {h} | {len(rr)} | {sum(len(r['attempts']) for r in rr)} | {sum(r['status']=='ok' for r in rr)} | 0 |")
lines += ['',f"Request statuses: `{json.dumps(A['records_by_status'],sort_keys=True)}`. Paid calls per model: zero; total direct spend **$0**. No pay-per-call key, purchased credits, overflow, or GPU was used. Ensemble requires all three component medians; it is not a single-model substitute.",
'', 'Checks: oracle/tie/missingness/schema controls; generic Lean equivalence proofs; frozen input SHA-256 verification; cached prompt/model/mode/repeat binding; no-tools checks for Codex responses; deterministic analysis rerun from raw cache; staged secret-pattern scan. Exact transcripts, prompts, witness inputs and receipts are committed. Readiness probes are separate: initial agy Opus and Carbon each failed with zero reported tokens; Carbon reported about 108 hours to reset and Opus about 2.5 hours. Opus is capped to the fixed two-task smoke (210 calls) to preserve shared quota; the full planned denominators remain visible. Repeat ranges and observed-only scores are in analysis.json.','',
'Reproduce: `python scripts/verify.py`; `python scripts/check_analysis.py`; `python scripts/analyze.py`; `python scripts/render_report.py`. Reconstructing labels uses setup_runtime.py, build_bank.py, validate.py, deep_bank.py, general_witnesses.py, extras.py and freeze.py on the pinned input revision, before any calls. Do not run reconstruction over the frozen study. No numeric result comes from an unexecuted model.','',
'## Comparison with the sibling','',
'The sibling cert-judge 90/91 preregistrations were read only after this preregistration was pushed. Both studies use the same 25 Exp09 source tasks and related deterministic transformations; they are not independent replications and their results must not be pooled as independent evidence. Sibling uses one repeat and different thresholds; this study uses three. The Lean syntax-depth parser helper is adapted from sibling Exp91. No sibling score was used to select or relabel this bank. Grok trustworthy Exp50 and cert 90/91/92 preregistrations were not edited; ub9sc cert 85/88/89 overlap was declared in agent-sync (86 blocked, 87 done).','',
'## Caveats and what failed','',
'**Target-definition ambiguity:** witnesses for weakened/dropped specifications replace implementation definitions. In the two equivalence-only dropped_1 examples, both the declarative and imperative definitions are replaced with the same wrong program. Astra’s first M2 readings instead treated the unchanged declarative definition as a fixed reference and its equivalence theorem as sufficient, assigning 0.02. Under that interpretation those deletions are redundant. The prompt did not state the replacement interpretation explicitly. These are not unambiguous semantic false negatives; the labels and literal metrics remain unchanged, and this ambiguity limits claims about missing-property detection. See `results/smoke_interpretation_12-03-2026.md`.','',
'The M1 smoke also flags all 11 controls because Python specifies ValueError for invalid arguments while the Lean gold uses Nat. The prompt leaves the required treatment of out-of-domain inputs implicit. These are false alarms relative to reference labels, not independently established semantic errors; gold in M2 supplies scope information. The false cases are largely negated ground tests; subtle-false cases offset concrete numeric/list/string expected outputs, not a broad collection of hard quantified off-by-one/index/argument errors. Deletion removes all assertions or leaves one equivalence assertion; weakening makes all assertions tautological. The weakened family is also vacuous, so it does not test non-vacuous partial weakening. These are easy controls with remaining syntax cues, despite shared comment/name/format normalization and logical rewrites. Gold controls are reference-relative, not an independent proof that gold fully captures Python intent. Cross-theorem inconsistency is deliberately conspicuous. These limitations preclude a broad frontier-trust claim even with high detection.','',
'Over-strong specs, domain-knowledge-specific omissions, and the natural-spec study are NOT_BUILT. All 100 natural candidate files exist, but zero have validated executable replacement-program labels here (below the 40-item threshold). Human FSC distributions were neither inferred from defects nor elicited in these prompts; no new human RPS/CE/TVD result is claimed. Buggy-helper results cover two clusters only. Failed witness constructions, parser repairs and unavailable calls remain in logs; unknown cases were not fabricated as negatives.','',
'The conservative task-level rate envelope materially reduces qualification power: at true detection 0.85 and false-alarm rate 0.05, only 1.5–7.3% of simulated studies qualify on those two components across the preregistered dependence settings. The full conjunction can only have lower power.','']
(E/'results.md').write_text('\n'.join(lines))
print('12-03-2026 rendered results.md from analysis.json')

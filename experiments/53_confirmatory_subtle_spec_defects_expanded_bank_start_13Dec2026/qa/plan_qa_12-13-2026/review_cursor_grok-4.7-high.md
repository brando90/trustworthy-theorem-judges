Experiment 53 (`experiments/53_confirmatory_subtle_spec_defects_expanded_bank_start_13Dec2026`, prereg 12-13-2026) should not launch judge calls. On this bank the confirmatory claim is a **NO-GO**. Scores would burn the 114 new VeriBench tasks for any later confirmatory use.

The weakened family is separated from its control by a gold-free pattern with matched win rate 1. The dropped family is separated by declaration counts as soon as the control is the identity spec. The over-strong family is a local off-by-one. Amendment 02’s validator, which this prereg says is unchanged, never proves the weakened control or the dropped control equivalent to the gold. A confirmation under the written cue list would be a confirmation that the judge noticed a pattern the gate did not measure.

I reviewed the pasted prereg and the Amendment 02 sources it inherits: `build_bank50.py`, `validate_bank50.py`, `cues50.py`, and `run_judges50.py`. `build_bank53.py` is not in this workspace. The new orphan-def deletion, consecutive `q` renumbering, the 50/50 control mixture, and the bundle skip are taken from the implementation facts in the brief. Amendment 02’s measured M1 (Python plus candidate, no gold) control false-alarm rates were Opus 0.34 [0.15, 0.58], Argon 0.32 [0.13, 0.55], Astra 0.43 [0.25, 0.65], Sol 0.42 [0.22, 0.66]. After the post-hoc drop of the 7 judge-flagged tasks those rates were Opus 2/37, Argon 1/37, Astra 7/37, Sol 6/37. The redundant-deletion control was the dirty stratum: Opus and Argon each flagged 8/18.

## Must-fix before any judge call

1. **Stop the runner.** Append a dated amendment that this prereg does not authorize confirmatory calls. A later confirmatory prereg has to be committed before scores exist.

2. **Treat the weakened-family gap as a perfect cue.** Weakened is `(x ≤ k) → P` and `(x ≥ k+2) → P`. Both control templates are adjacent: `(≤ k+1, ≥ k+2)` or `(≤ k, ≥ k+1)`. The feature “upper constant minus lower constant ≥ 2” scores every weakened file above its matched control. Win rate 1. Token mixing of the literals does not touch that feature. A family a 15-line parser labels perfectly cannot support a “subtle” confirmation. Requiring the judge to beat that parser is also a dead rule: if both sit at win rate 1, the paired difference cannot have a lower bound above 0.

3. **Do not pair a dropped obligation with the identity spec.** Dropped deletes a theorem and, in this version, the orphaned Prop def. The identity spec deletes neither. Theorem count and Prop-def count then point at the defect. That is the orphan-def cue moved from “unreferenced name” to “one fewer declaration.” Pair a drop only with a control that has the same theorem count and the same Prop-def count, or drop the family from confirmation.

4. **Prove the controls in the kernel.** In `validate_bank50.py` the weakened control is stored as `equivalence='exhaustive partition by construction'`. The equivalent off-by-one control is the one that actually gets `simp` / `omega`. The redundant-drop control is kept because a regex says the bundle’s hypotheses look trivial:

```251:252:e50a2/judgerepo/experiments/50_validate_frontier_fsc_judges_against_human_ratings_with_human_ceiling_start_03Dec2026/scripts/build_bank50.py
                hyps = [t for _, t in it['bind'] if t.startswith('Pre')]
                if not hyps or pre_true: bundle_thms.append(pdefs[mm.group(1)])
```

A bundle theorem with no `Pre` binder and a real extra hypothesis (`xs.length > 100`, for example) is treated as redundant. Deleting the unconditional theorem and keeping that bundle is a real weakening labeled as a control. Require a kernel proof that each kept weakened control is equivalent to the original statement, and that each kept drop-control’s deleted theorem is implied by the remaining theorems under the same binders. Pairs that fail the proof are discarded.

5. **Primary controls have to be specs the audit actually cleared.** The written primary set is “everything except `INCOMPLETE_WITNESS`.” That keeps `UNDETERMINED` golds, including specs whose obligations did not evaluate. Those are the same object as Amendment 02’s false alarms. Primary is `COMPLETE_ON_POINT_MUTANTS` only. `UNDETERMINED` is a third reported bucket. It is in neither the confirmation set nor the refutation set.

6. **Validate the audit on the seven known bad golds before it is allowed to define “correct.”** Those are Amendment 02 tasks 04, 08, 12, 13, 14, 23, and 24. The audit may filter the new bank only if it returns `INCOMPLETE_WITNESS` for at least 5 of those 7. If it returns 4 or fewer, it does not detect the incompleteness that produced the Amendment 02 false alarms, and it cannot define the primary set. The point-mutant alternatives are thin (`output + 1` and `0`, or `[]` and append). A spec such as `result ≤ 1` can survive every alternative and still be incomplete.

7. **Skip a bundle only behind a kernel implication proof.** The safe case is the one in the brief: `q016` assumes `Pre`, while `q012` and `q014` state the conjuncts with no `Pre`. Those conjunct theorems are stronger, so skipping the weaker bundle does not create a false defect. The unsafe case is the opposite. `eval_expr` turns extra hypothesis binders into antecedents, so `(h → q)` evaluates true when `h` is false. A name match from `(∀ x, q013 x)` to a grid check of `q014` is not an implication. Require Lean to prove that the theorems you keep imply the bundle statement you skip. If that proof fails, leave the bundle in the witness. An unevaluable bundle blocks the label, which is what Amendment 02 did. Also reject a witness whose surviving obligation list is empty: `all([])` is true in the current witness check, so “gold target false” alone would certify a defect.

8. **Kernel `decide` only for confirmatory over-strong labels.** The check tactic is `first | decide | native_decide`. A passing line does not record which tactic closed it. `native_decide` is compiled code, not a kernel refutation. Primary over-strong labels require `decide` alone. Count the `native_decide` rescues and keep them descriptive.

9. **One confirmatory arm, and substitutes do not inherit it.** `claude-opus-5-5` on the full primary M1 set, 95% task-cluster intervals, no Bonferroni. Argon under the $2 cap is exploratory. Carbon stays the plan reviewer and is not a judge. An open-weight substitute, Codex standing in for a confirmatory model, or a partial Argon subset cannot confirm or refute the project hypothesis.

10. **Rewrite the claim language in the amendment.** These labels are grid-witnessed single-site edits. Weakened and dropped witnesses show a point mutant on a finite grid, not a proof that every other obligation holds for all inputs. The over-strong label is a real counterexample only when kernel `decide` refutes a universal statement. The word “subtle” does not belong in the verdict. The headline cannot say the three-part project hypothesis is confirmed: part 3 stays on Experiment 50 Stage A, and the amendment should quote that frozen H1 predicate and its outcome verbatim.

## Open questions

**1. Primary set.** Drop the whole task, defects and controls together, and only when the gold is `COMPLETE_ON_POINT_MUTANTS`. Keeping the defects and dropping the controls breaks the matched pair. Keeping `UNDETERMINED` puts uncleared golds back into the false-alarm denominator. If the stricter set falls below 10 clusters in a family, that family is not BUILT. Do not relax the filter to buy clusters.

**2. Cue gate.** Keep a two-sided confound screen, and split it from the defect pattern. For orphan defs, character length, theorem count, Prop-def count, and the token bag, require `max(score, 1 − score) ≤ 0.65` on both matched AUROC (area under the receiver operating characteristic) and matched win rate. The written one-sided `≤ 0.65` lets an AUROC of 0.20 through. The judge must beat those confound cues on paired win rate and on Brier score (the ranked probability score), with the difference’s interval computed inside the same task bootstrap.

Add two reported pattern baselines, computed before any judge call: the bound-gap feature for weakened versus its control, and a local `+ 1` / relation feature for over-strong versus its control. The second one is not automatically perfect. `a + 1 ≤ b` is both the over-strong edit of `a ≤ b` and the equivalent control for `a < b`, so those two surface forms collide. If a pattern baseline’s win rate is at least 0.90, that family is locally checkable: it does not count toward “two subtle families,” and the judge is not required to beat it. Beating a perfect parser cannot succeed, and omitting the parser is how a weak gate manufactures a confirmation.

**3. Gemini lane.** Choose (d). Record it as the dated amendment above, before any call. Argon at $4 / $20 per million tokens and about $0.011 per Amendment 02 call buys about 185 calls inside $2, against a bank of roughly 250–450 items, and AI Studio lists deprecation on 12-15-2026. A partial Argon arm fails the 5% missing rule, so it cannot confirm. Carbon is the plan reviewer and was not the Amendment 02 Gemini lane. Batch or flex pricing still ties the arm to a model that is scheduled to disappear in two days. Gateway Opus can finish the primary set.

**4. Dropped-family control.** The identity fallback is not acceptable. The redundant-drop control is acceptable only with the kernel implication proof and matched declaration counts. Where either condition fails, the task contributes no dropped pair. With the current builder, dropped is a descriptive family.

**5. False-alarm thresholds.** Keep point estimate ≤ 0.15 and upper bound ≤ 0.25. Change the statistic. Use the task-mean rate (a task contributes the mean of its control items), with the same paired task-cluster bootstrap, B = 10,000, seed 20261213. Require the same two thresholds on unmodified gold alone and, separately, on the rewritten controls. In Amendment 02 the pool hid an 8/18 redundant-drop false-alarm rate beside a 1/8 equivalent-edit rate. Below 30 primary control tasks the false-alarm component can neither confirm nor refute.

**6. Refuting from false alarms alone.** Fair after fixes 4, 5, and 6, and only for the single confirmatory arm, at ≥ 30 control tasks. Unfair on the current labels: a high false-alarm lower bound on unproved controls would refute the project hypothesis because the controls were defective. An exploratory Argon or GPT (Generative Pre-trained Transformer) arm cannot trip that refutation.

**7. One kept item per family per task.** The weighting is right: one seeded pair per task, tasks resampled as the cluster. Freeze the selection rule as “first verified candidate in seeded order,” and record which obligation was kept. The per-family bar is not right. A point estimate of 0.75 is 8/10, and the Wilson 95% interval for 8/10 is about [0.49, 0.94], which includes 0.5. Require the task-cluster lower bound to be above 0.5 in each of two BUILT families. The pooled win rate can be carried by the off-by-one family unless that per-family interval is binding.

**8. Bundle skip.** Sound when every skipped conjunct is implied, with no extra hypotheses, by a theorem you still evaluate. Unsound when the conjunct theorem is the weaker statement, which is the case the `Pre` example does not cover. Use the kernel implication proof in must-fix 7. Grid checks of `q014` do not discharge `(∀ x, q013 x)` inside `q015`.

**9. M2 (gold shown) as a non-blocking secondary.** Right for the hypothesis, because the deployment claim is M1. For Opus, still run M2. Add one veto: if the M2 matched win-rate upper bound is below 0.5, M1 cannot confirm. A judge that cannot rank defects when the gold is on the page is not demonstrating spec judgment. M2 does not have to meet the full detection bar.

**10. What else a reviewer would reject.**

- Near-duplicates. Before counting the 10-cluster minimum, merge tasks that share a normalized implementation across `easy_set`, `humaneval_set`, `realcode_set`, and the 25 Amendment 02 `cs_set` tasks. HumanEval is in frontier training data. Detection has to still clear its lower bound on the complement of `humaneval_set`, or the confirmatory claim is a memorization result.
- The witness grid is Nat `{0,1,2,3,4,5,7,10}`, a handful of short lists, and at most 24 tuples. Selection keeps the edits that fail on that grid. That is the easy subset of each family. Say so in the population definition.
- All candidates of a task now elaborate in one file. The witness must capture that candidate’s own implementation, inside its namespace. Hand-check one receipt, the `MyEvenSumParity` weakened file, before trusting the other labels: gold obligation false at the mutated point, every surviving obligation true on the grid.
- “At least one of two confirmatory arms” is an extra chance to confirm. It goes away under the single Opus arm.
- The cross-entropy clip to `[0.01, 0.99]` is fine if pre-registered. Report the tie rate. Coarse probabilities make the 0.5 tie rule do real work.

NO-GO

[p 10/10] Stop confirmatory judge calls and append the dated “not authorized” amendment before any score exists.
[p 9/10] Measure the bound-gap and `+ 1` pattern baselines on the frozen bank, with no model calls, and record the win rates.
[p 8/10] Add kernel proofs for the weakened control and the drop control, and discard pairs that fail.
[p 8/10] Restrict the primary set to `COMPLETE_ON_POINT_MUTANTS`, and require the audit to recover at least 5 of the 7 Amendment 02 golds.
[p 7/10] If a later prereg is confirmatory, make `claude-opus-5-5` the only confirmatory arm and quote the frozen Experiment 50 Stage A H1 outcome in that prereg.

**TLDR-end:** [ttj: exp 53 confirmatory bank, plan review before judge calls] The confirmatory launch is a NO-GO: the weakened family is perfectly separable by the bound gap, the drop control is unproved, and judge scores now would burn the 114 new tasks.

# Exp 46 independent design review (12-02-2026 21:30 PST)

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/DESIGN_REVIEW_46.md>

Each reviewer got the same prompt (four questions on PREREG.md, verbatim in `/lfs/skampere1/0/brando9/grok_ttj/review.py`), independently, one call each, default settings. Consensus and actions: [AMENDMENT_01_12-02-2026.md](AMENDMENT_01_12-02-2026.md).

## Reviewer: gpt-6.1-sol (API; Stanford gateway or Gemini API)

1. **Broadly sound for forecasting this gate on these files, not for establishing general interchangeability with Lean.** Strengths include frozen inputs and rules, executable labels, task-cluster uncertainty, and a separate natural-file test.

The **biggest validity threat is representativeness**: 330 of 490 files are constructed variants from only 30 tasks. Recognizable mutation patterns can support excellent pooled performance without reliable performance on natural submissions. Set B helps, but covers only two generators and excludes generation failures. Any trust claim must therefore be distribution-specific. Also, the judge sees Python and gold Lean, not merely the candidate file.

2. **Yes.** Compilation plus an axiom audit measures a distinct, operationally useful property: whether the submitted artifact satisfies a specified Lean-admission policy. FSC measures statement coverage; neither target substitutes for the other. An admitted file can formalize the wrong or vacuous statement, while a high-coverage file can contain unfinished proofs. Call this **gate admission**, not semantic correctness or simply “Lean accepts”: Lean can compile files containing `sorry`, and the gate imposes additional restrictions.

3. **H1 is reasonable as a modest predictive-skill test**, but lenient as evidence of trustworthiness: beating a constant is a low bar, especially on constructed variants. Requiring improvement in both proper scoring rules is defensible. Five headline comparisons also require care about any “at least one judge succeeds” claim. Failure to establish improvement should mean “not demonstrated,” rather than proof of no improvement.

**H2’s numerical tolerances are lenient for replacing a formal checker**, although requiring confidence bounds below them can be statistically demanding. More importantly, ordinary percentile cluster-bootstrap bounds can be misleading with rare or zero observed errors: zero errors can produce a zero upper bound. The preregistration should specify the interval construction.

Define denominators explicitly. The stated false-admit rate appears to be the fraction of Lean-rejected files accepted by the judge; it is not the probability that a judge-accepted file is invalid.

4. **One reporting change:** add a prominently labelled, supplementary **Set-B-only H2 table**, showing both class denominators, error counts, rates, and uncertainty. Preserve the preregistered pooled decision, but prevent constructed-set success from obscuring natural-file safety failures.

**VERDICT: SOUND-WITH-CAVEATS**

## Reviewer: claude-opus-5-5 (API; Stanford gateway or Gemini API)

**1. Soundness and biggest threat.** The design is mostly sound. It has frozen items, an independent formal label, task-cluster bootstrap, a held-out constant baseline, a completeness gate, and declared self-judging.

The single biggest threat is **surface-cue leakage in Set A**. Several of the 11 construction types reveal Lean failure in plain text:

- `sorry` proofs show the `sorry` token.
- False-axiom proofs show the `axiom` keyword.
- Off-format files are visibly malformed.
- The faithful copy is byte-identical to the gold file, which is in the prompt.

So a judge can beat a set-aware constant by grep-level pattern matching, not by forecasting Lean. Pooled H1 will be dominated by these easy cases. The constant baseline is set-aware but not category-aware, which makes the bar low. Only Set B (H3) really tests forecasting, and its power is uncertain. Many generated files may fail to compile, so the base rate could be extreme, and 80 clusters give wide intervals.

**2. Is the Lean-checked target meaningful?** Yes. Admission (compiles, no `sorry`, clean kernel axioms) is a necessary condition for a fully verified VeriBench submission. The FSC rubric explicitly ignores it, so it is a genuinely complementary, objective target, and it can be labelled at scale. Two caveats:

- Admission says nothing about specification fidelity. A vacuous file can be admitted, so it cannot validate the FSC head.
- Lean is cheap to run. The practical case for "judge as Lean substitute" is weak; the real value is diagnosing whether the judge's reasoning about Lean files is calibrated.

**3. Decision rules.**

- **H1 is too lenient.** Requiring both ΔRPS and ΔCE upper bounds below 0 against a base-rate constant is a minimal bar, and surface cues will clear it.
- **H2 is appropriately strict for a substitution claim.** A ≤0.05 upper bound on false-admits requires an observed rate of roughly 1–2%. Its denominators are conditional on the Lean label, so the stratum sizes per set should be reported.
- **H5 adds little.** It will almost surely pass whenever H1 passes. Its permutation also ignores task clustering, so it should permute within tasks or permute task-level blocks.
- **Multiple comparisons.** Five arms are tested with no multiplicity correction. That is acceptable only if each arm is reported descriptively.

**4. One analysis-only change.** Add a **deterministic static-check baseline** as a second comparator. It would:

- grep for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, and `extern`;
- check whether the candidate is identical to the gold file;
- output calibrated probabilities using the same fold-wise fitting.

Report Δ versus this baseline alongside Δ versus the constant. Also report H1 and H2 on the "lexically clean" subset, meaning files the static check cannot decide. Log this as a dated pre-analysis amendment before any results are inspected. This separates real Lean forecasting from token spotting and needs no new judge calls.

Minor: the date format "12-02-2026" conflicts with the folder name's "02Dec2026"; use ISO dates.

**VERDICT: SOUND-WITH-CAVEATS**

## Reviewer: gemini-4-argon (API; Stanford gateway or Gemini API)

**1. Design Soundness and Biggest Threat to Validity**
The design is mostly sound for testing whether reading-only LLM judges can forecast Lean’s kernel verdict, with clean task-level clustering and strict separation of constructed (Set A) and natural (Set B) items. However, the **single biggest threat to validity** is **gold-reference leakage paired with trivial lexical cues**. 
First, the judge prompt includes the `gold Lean` file alongside the candidate. In realistic deployment—or when predicting compilation of arbitrary proofs—a judge does not need or have a compiling gold reference, which leaks valid imports, helper definitions, and syntax. Second, Set A is dominated by constructed failures (`sorry`, `axiom`, `unsafe`) detectable via trivial regex, while Set B is dominated by syntax/type errors from weak generators. If a judge merely flags `sorry`/`axiom` keywords and obvious diffs against the gold file, it will score high without actually checking proof steps.

**2. Is the Lean-checked target a meaningful second validation target?**
**Yes, for auditing the judge’s syntactic and proof-reading competence, though not as a practical deployment tool.** Because the human FSC rubric evaluates statement coverage only, a judge validated solely on FSC could be completely blind to proof validity, unsound axioms, or basic type errors. Testing against `Y_admit` separates specification alignment from proof verification. However, practically, one should always just run the Lean kernel rather than approximate it with an LLM.

**3. Are the decision rules (H1 and H2) reasonable?**
*   **H1 is too lenient.** Beating a set-aware constant baseline only proves the judge has *non-zero* skill (easily achieved by spotting `sorry` or `axiom`). 
*   **H2 is well-calibrated conceptually, though statistically strict on Set B.** Demanding a false-admit 95% CI upper bound $\le 0.05$ and false-reject $\le 0.10$ is entirely appropriate for claiming a judge can *substitute* for a formal verification kernel. However, if very few natural Set B files actually compile (`Y_admit = 1`), the denominator for the false-reject rate will be tiny, making the CI upper bound $\le 0.10$ nearly impossible to pass due to sample-size variance alone.

**4. One Concrete Analysis/Reporting Change (Zero Re-runs)**
Add a **deterministic lexical-heuristic baseline** (a zero-cost Python regex check that predicts `p_admitted = 0` if `sorry`, `axiom`, `unsafe`, `implemented_by`, or `extern` appear in the file, and falls back to the set constant otherwise) and evaluate H1/H2 on the **subset of files passing this regex check**. This isolates true proof/type-checking foresight from trivial keyword spotting.

**VERDICT: SOUND-WITH-CAVEATS**

## Reviewer: Kimi K3 (API; Stanford gateway or Gemini API)

1. Mostly yes for the narrow predictive question. Frozen items, Lean labels, task-cluster bootstrap, fold-wise baseline, and explicit falsification rules are appropriate. The single biggest threat is external validity from the item mix: two-thirds of the items are 11 constructed variants of only 30 tasks, many with visible textual tells, while the natural files come from only two generators. A judge may succeed by recognizing corruption templates or generator habits, not by forecasting Lean outcomes for real submissions. Also, judges read the Python source and gold Lean, so claims should say “with reference context,” not that they read only the candidate file.

2. Yes. Lean admission measures a distinct, necessary property: the artifact compiles and its theorems rest only on accepted axioms, without `sorry`, declared axioms, or unsafe escapes. FSC measures statement fidelity and coverage. Lean can reject an FSC-5 file with missing proofs, while FSC can reject weakened or vacuous statements that Lean accepts. It is a meaningful complement, not a replacement.

3. H1 is reasonable as a minimal signal test, not as evidence of trust. RPS and CE are proper scoring rules, the fold-wise set-aware constant avoids leakage and prevalence shortcuts, and requiring both CI upper bounds below zero is conservative. But the baseline is weak, so a small artifact-driven edge can pass; the lack of multiplicity control across arms also makes the package lenient. H2 is the more meaningful rule: upper-confidence bounds on asymmetric errors and a frozen threshold are appropriate. It is not too strict. If anything, allowing 5% false admits is generous for a claimed Lean substitute; 10% false rejects is plausible for a screening tool.

4. Make H2 set-stratified: report false-admit and false-reject CIs separately for Set A and Set B, and within Set A by corruption family, alongside pooled H2. This uses existing judge outputs and prevents easy constructed cases from hiding failure on fresh natural files.

VERDICT: SOUND-WITH-CAVEATS

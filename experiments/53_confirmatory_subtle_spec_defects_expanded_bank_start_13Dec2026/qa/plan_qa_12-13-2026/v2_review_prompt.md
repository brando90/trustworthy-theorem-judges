Hey, Brando here. Second plan review tonight, and I need you to be tough but FAST: keep your answer under 900 words so it finishes. My bot's Exp 53 confirmatory run on brando90/trustworthy-theorem-judges was stopped by your NO-GO an hour ago (both of you said the W/O/D single-site families are locally checkable). The bot verified it with gold-free parsers. Guard gap matched win was 1.000 on 111 tasks, O offset-strength 0.992–1.000 (even after a token-matched O2 rebuild), and D declaration count 0.996. The old judged Amendment 02 bank shows the same (W 1.000, O 0.958). We made no judge calls on the 114 new tasks.

Below is the bot's v2 design draft. Review it as a top-venue reviewer would. Specifically:
1. Is the crossed 2×2 (program P/P′ × spec S/S′) design actually cue-free? Each program text and each spec text appears once as a defect and once as a control. Find the leak if there is one: e.g., the Lean executable defs change with P′, mutant naturalness, S′ edit shape, or task-level effects.
2. Is the label rule sound (kernel decide refutation for defect cells; grid truth plus point-mutant audit for control cells)? What would make a control label wrong?
3. Is there a sound crossed construction for the COMPLETENESS half, or should completeness stay descriptive?
4. Option B (impl-blind M0s re-score of the 71 burnt Amendment 02 items, gateway Opus/Astra/Sol, included usage, descriptive only): worth running tonight, or noise? Any must-fix before running it?
5. Feasibility tonight: CPU build + Lean validation on skampere1, then a separate PREREG plus another QA before any v2 judge call. Is anything missing that would make you say NO-GO again?

End with one word for v2 (GO-TO-BUILD / REDESIGN) and one word for Option B (RUN / SKIP), then up to 5 one-line must-fixes.

---
# Exp 53 → v2 design draft (12-13-2026, 23:55 PT): a cue-free test of formal-spec coverage judgment

Status: DRAFT for plan QA. Nothing here is pre-registered and no judge call has been made.

## Why v1 failed

The plan-QA NO-GO is recorded in `PLAN_QA_12-13-2026.md`, with the numbers in `results/pattern_baselines53.json`. Every v1 family pairs a defect with a control that is the same statement edited a different way:
- W: punctured partition versus exhaustive partition.
- O: one-step stronger versus an equivalent rewrite.
- D: deletion versus a redundant deletion.

A single-item parser that reads only the candidate scores the defect above its twin in ~100% of pairs (W gap 1.000, O strength 0.992–1.000, D declaration count 0.996). The same holds on the already-judged Exp 50 Amendment 02 bank (W 1.000 on 2 tasks, O 0.958 on 6 tasks). Exp 51 found the same with gold-edit similarity (AUROC 1.000). **So no matched-pair result on these families can show that a judge checks the spec against the program.**

## Core idea: a crossed 2×2 (program × spec) design

For each task, build:
- two programs, P (original) and P′ (a natural mutant: one boundary, constant or operator change, applied consistently to the Python and to the Lean executable definitions);
- two specs, S (gold for P) and S′ (gold for P′, made by applying the matching single-site edit to S's obligation that pins the changed behavior).

The four cells are:

| | spec S | spec S′ |
|---|---|---|
| program P | control (correct) | defect (S′ is over-strong or wrong for P) |
| program P′ | defect (S is wrong for P′) | control (correct) |

Each program text and each spec text appears exactly once as a defect and once as a control. So any judge feature that reads only the program, or only the spec, has expected matched win 0.5 **by construction**. A judge can only win by checking agreement between program and spec, which is the target skill. Any pattern parser of the v1 kind is exactly at chance.

**Labels (Lean, kernel `decide` only for primary):**
- The defect cells need a concrete refutation: some obligation of the spec evaluates false on that cell's own Lean implementation at a grid input that satisfies `Pre`.
- The control cells need every obligation of the spec to evaluate true on the grid, plus the existing gold audit status `COMPLETE_ON_POINT_MUTANTS` for S. For S′, the same audit is run against P′.
- Python replay must confirm that the Lean and Python versions of P′ agree on the grid.

This covers the **soundness** half of the judge's job ("every stated requirement is true of the intended behavior"). The **completeness** half cannot be crossed the same way: one spec text cannot be complete for one program and incomplete for another without failing soundness for one of them. Completeness stays a descriptive, non-confirmatory readout unless QA proposes a sound crossed construction.

**Primary metric:** for each task, crossed win = mean over the 2 matched comparisons of [p(defect cell) > p(control cell) with the same program] and [p(defect cell) > p(control cell) with the same spec]. Ties count 0.5. This is the task-weighted mean with a paired task-cluster bootstrap (B = 10,000, seed 20261213), alongside ΔRPS/ΔCE against the constant. Single confirmatory arm: `claude-opus-5-5` via the Stanford gateway, M1 (Python + Lean file, no gold). The Exp 53 Amendment 01 must-fixes apply:
- primary = `COMPLETE_ON_POINT_MUTANTS` only;
- ≥ 30 tasks;
- de-duplicate against cs_set;
- check the HumanEval complement;
- Pre-respecting witnesses;
- `*_func` / `*_imp` twins;
- `def Post` bundles;
- no empty-obligation witnesses.

**Open risks:**
1. Natural P′ mutations must be applied consistently in Python and in Lean. We would automate a small operator set (boundary `<`↔`≤`, `range(n)`↔`range(n+1)`, constant ±1), keep only items where Python replay agrees, and accept a low yield.
2. S′ construction: "the matching edit" must be found automatically (the obligation that P′ falsifies, edited so P′ satisfies it and the audit is complete for P′). It may be easier to choose S′ = S with the violated obligation replaced by its P′-true version, found by searching a small edit set and checking with Lean.
3. The prompt shows the Lean executable definitions too. In the crossed design those change with the program, which is intended.

## Option B (cheap, exploratory, tonight): impl-blind ablation on the burnt Amendment 02 bank

This re-scores the 71 Amendment 02 items in mode M0s ("spec only": the Lean file with executable definitions stripped, no Python, no gold) with gateway `claude-opus-5-5`, `gpt-6-astra` and `gpt-6.1-sol` (included usage). It compares the matched win and ΔRPS with the existing Amendment 02 M1 scores. If the M0s win ≈ M1 win, the Amendment 02 "detection" is explained by spec shape alone, which is consistent with the parser result. It costs 213 calls and needs no Gemini, and it is descriptive only (24 tasks, wide CIs). It cannot confirm anything; it only tells the paper how to word Amendment 02.

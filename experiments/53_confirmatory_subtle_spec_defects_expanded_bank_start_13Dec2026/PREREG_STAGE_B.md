# Exp 53 Stage B PREREG (exploratory, descriptive): do the Amendment 02 judges need the program? (12-13-2026, 23:56 PT)

Committed before any Stage B judge call. This is not confirmatory and cannot change any verdict.

**Question.** Exp 53 found that the Amendment 02 defect families are locally checkable: gold-free parsers reach matched win W 1.000 and O 0.958 on the Amendment 02 bank, and the same values hold on the stripped strings below. A parser being able to do it does not mean the judges did. Stage B asks whether the Amendment 02 judges' M1 detection survives when the program is withheld.

**Items.** The 71 Exp 50 Amendment 02 frozen items (24 cs_set tasks). They were already judged, so this burns no new task.

**Mode M0s ("code-body-blind").** `scripts/stageB_strip53.py` → `results/stageB_m0s_bank.json`:
- every non-Prop executable `def` (main function, `*Imp`/`*_imp` twins, helpers, private defs) becomes an `opaque` signature stub with the same name and type;
- non-`q###` helper theorems are removed;
- the Python program is withheld.

Prop defs, `Pre`, `q###` theorems, inductive types and type aliases are kept verbatim. The prompt is the Amendment 02 rubric, with the first sentence saying that bodies and Python are withheld (`scripts/run_stageB53.py`). Identifier names remain, so task priors are still available. That is why this is "code-body-blind", not "intent-blind".

**Judges.** `claude-opus-5-5`, `gpt-6-astra` and `gpt-6.1-sol`, all via the Stanford AI API gateway (stdlib streaming HTTP), on skampere1, using included usage. There is no Gemini call, so the Gemini spend is $0. Each item gets one call per model: 213 requests, at most 2 parse attempts, and at most 4 transport retries. First a 3-item Opus smoke test checks for non-degenerate JSON and no leaked bodies.

**Analysis** (frozen in `scripts/stageB_analyze53.py`). Task-cluster bootstrap with B = 10,000, seed 20261213, 95% intervals. For each model, M0s versus the existing M1 scores on the same items:
1. ΔRPS (binary = Brier) and ΔCE (clip [0.01, 0.99]) against the leave-one-task-out constant.
2. Matched-pair win rate: task-weighted pooled over W/D/O, plus each family separately. Pairs are W↔CW, O↔CO, and D↔CD (else C0).
3. Catch rate per family (p ≥ 0.5), false-alarm rate on controls, AUROC, and tie rate.
4. Paired M1 − M0s differences in pooled win and in RPS, plus Spearman between M1 and M0s.

The pattern parsers are rerun on the M0s strings: W 1.000, O 0.958, D 0.70.

**Pre-specified reading** (per model, descriptive):
- "Spec text suffices": M0s pooled win ≥ 0.85, and the M1 − M0s win 95% interval includes 0 with upper bound ≤ 0.10.
- "The program helped": the M1 − M0s win lower bound is > 0.
- Otherwise "unresolved at 24 tasks".

The same reading applies to RPS, with signs reversed. No result here is used for any claim beyond the wording of the Amendment 02 and Exp 53 sections.

**Plan QA** (12-13-2026, v2 round; `qa/plan_qa_12-13-2026/v2_*`). Both reviewers said Option B: RUN, after these fixes, all applied:
- stub all executable bodies, including twins and helpers, and strip private lemmas;
- update the instruction sentence;
- rerun the parsers on the stripped strings;
- freeze the paired script;
- smoke-test 3 items.

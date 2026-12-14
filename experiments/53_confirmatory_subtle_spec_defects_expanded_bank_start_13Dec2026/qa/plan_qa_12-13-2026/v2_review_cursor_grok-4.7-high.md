The crossed 2×2 balances single-text cues and still sets the label equal to token agreement between the program and the spec. v2 is a redesign. Option B can run. The weakened (W), over-strong (O), and dropped (D) rates below are the ones in your draft; `results/pattern_baselines53.json` is not in this checkout, so those figures were not re-opened here.

**1. Cue-free?** Main effects are balanced. A feature of the program text alone, or of the spec text alone, is a defect in one cell and a control in the other, so those matched wins sit at 0.5 when both directions are averaged. Task difficulty cancels inside a within-task pair. Mutant naturalness, an edited-looking S′, and Lean executable definitions that change with P′ are all main effects of one text.

The label is the interaction. S′ is the matching edit of the site P′ changed (`<`↔`≤`, `range(n)`↔`range(n+1)`, constant ±1). In every cell, agreement of that code token and that obligation token is the control, and disagreement is the defect. A gold-free aligner reading one cell — Python, the Lean executable definition, and the theorem side by side — gets crossed win 1.0. It never needs the twin cell. That is the Exp 51 gold-edit similarity result with the edit now inside the prompt. The same interaction is available from a HumanEval docstring that still states the original behavior: agreement between docstring and spec tracks S versus S′. Your balance sentence is right for one-text parsers and silent on this two-text cue. The draft’s “2 matched comparisons” wording can also drop a direction. Averaging only (P, S′) against (P, S) lets an “S′ looks edited” scorer win on every task, and the 0.5 argument no longer applies.

**2. Labels.** A defect label is sound when kernel `decide` refutes a judge-visible obligation of that cell at an input that satisfies `Pre`, on the same Lean definition the prompt shows. A control label is wrong when the grid skips the boundary the edit changed, when `Pre` excludes that input and `Pre → Post` is vacuously true on the grid, when the Python the judge reads diverges from Lean off the replay grid, or when the decided obligation is absent from the shown bundle. `COMPLETE_ON_POINT_MUTANTS` means every on-grid point mutant falsifies some obligation. The Exp 53 prereg already treats that as a point-mutant screen. Paired with grid `decide`, it still marks a false spec correct off the grid. S′ needs that check re-run on the text that is shown.

**3. Completeness.** Keep it descriptive. A spec that is true of both P and P′ is incomplete for both “behave as P” and “behave as P′.” No single spec text is complete for one of those programs and incomplete for the other while staying sound for both. “S rejects P′” is already the soundness cell. A weak-versus-discriminating pair puts the weak text in the incomplete cell for every program, so a spec-only shape cue wins again, which is the v1 failure mode (D declaration count 0.996; W gap 1.000 on 111 tasks).

**4. Option B.** Run it after a parser check. The gold-free parsers show a spec-side cue exists (Amendment 02: W 1.000, O 0.958). They do not show that those judges used it. Against M1 wins at that ceiling, 24 tasks can separate an M0s win still near 1 from one near 0.5. A middling gap will be too wide to quote, which the draft already says. Strip bodies to a signature stub so a dropped win is the loss of the algorithm. A deleted definition leaves unbound names and the drop is then ambiguous. Rerun the parsers on those exact strings, freeze the paired M0s−M1 script, and keep the Amendment 02 rubric. Then the 213 included-usage calls. Descriptive only.

**5. Another NO-GO.** A skampere1 central-processing-unit (CPU) build and Lean validation of this generator, plus a separate preregistration and another QA pass, still freezes a bank whose aligner is at ceiling. The missing gate is a two-input baseline on the yielded items, run before any v2 judge call.

v2: REDESIGN

Option B: RUN

1. Make S′ Lean-true for P′ by an edit that is outside the mutated token, and lock the preregistration only if a frozen aligner (raw token match, `<`/`≤`/`±1` normalization, edit-script similarity) has crossed win ≤ 0.65 on that bank; the matching-operator generator fails this by construction.
2. Set the primary estimand to the unweighted mean of all four within-task pairs, one blinded call per cell, with Amendment 02 `sorry`, comment, and layout normalization, and with docstrings held fixed so they are a third copy of neither S nor S′.
3. Certify each control by a kernel-accepted proof of every judge-visible obligation on that cell’s implementation, re-run on the shown S′, and keep the all-namespace validation file out of the prompt.
4. Leave completeness as a descriptive readout; keep “S rejects P′” in the soundness table.
5. For Option B, freeze signature-stub M0s strings, rerun the gold-free parsers on them, freeze the paired script, then spend the 213 calls.

[p 9/10] Replace the matching-token S′ generator before any skampere1 build of this bank, because that build freezes a two-text cue at ceiling.
[p 8/10] Require a kernel proof of the shown obligations for every control cell, because grid `decide` plus the point-mutant screen still accepts a false spec.
[p 8/10] Run the Option B parser-on-stripped-prompts check and then the 213 calls, because that is what shows whether Amendment 02’s judges used the spec-side cue.

**TLDR-end:** [ttj: exp53 v2 plan review] The crossed design still labels each cell by whether the edited spec token matches the program, so the confirmatory build waits on a new generator. The spec-only Amendment 02 rescore can run as a descriptive wording check after the stripped-prompt parser.

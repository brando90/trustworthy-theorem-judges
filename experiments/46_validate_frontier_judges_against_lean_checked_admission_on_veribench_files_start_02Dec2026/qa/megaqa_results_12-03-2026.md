# Mega QA of Exp 46/47 results (12-03-2026), non-Claude lanes

## Reviewer: gpt-6.1-sol (harness: scripts/common46.call; Stanford AI API gateway for gpt-*, Gemini API for gemini)

1. **Exp 46: wrong Set B range.** Bottom line: “14/27 to 15/27” false admits. Actual frontier range: **14/27–22/27**; Gemini is **22/27**, CP upper **0.937**. Add Gemini to the abbreviated Set B table.

2. **Exp 46: misleading numerical summary.** “On Set B ΔRPS is about −0.06” excludes Gemini’s **−0.0257**. Replace with: **“Set B ΔRPS ranges from −0.0257 to −0.0617 across individual frontier arms; the ensemble achieves −0.0668.”**

3. **Other checkable numbers match.** Both results files’ pooled metric tables, displayed CIs, AUROCs, H3 values and pooled pairwise differences match `tables_46.md`, allowing stated rounding. However, Exp 47’s Set A CI **[+0.0277, +0.0685]** and parsing percentages **8.8% / 5.2%** cannot be verified from the supplied tables. Its Set A point difference **+0.0475** agrees with the displayed scores. Call counts, tokens, costs, retry rates and QA claims require the referenced receipts/artifacts; they are not independently checkable here.

4. **Exp 47 H2: wrong unconditional verdict.** “Best open-weight … FALSE” and “Best open-weight is DeepSeek” ignore two incomplete arms. Under the completeness gate, the planned best-of-three comparison is **INCOMPLETE**. Replace with: **“H2: INCOMPLETE across the preregistered open-weight arms. Among complete arms only, DeepSeek is outside the equivalence margin versus opus: +0.0507 [+0.0316, +0.0721]; this comparison is descriptive and selection-affected.”**

5. **Other reported hypothesis verdicts are supported.** Exp 46’s H1–H7 verdicts and incomplete-arm labels follow the supplied rules/numbers. Exp 47’s DeepSeek H1 comparison passes; its overall H1 is correctly undecided. Its DeepSeek H3 passes **conditional on the unprovided Set A CI being correct**; explicitly label overall H3 **INCOMPLETE**, too.

6. **Exp 46 overstates inability.** “They do not see compile and kernel failures that no keyword reveals in natural files” is contradicted by significant clean-subset improvements for every frontier arm and positive Set B results for three arms plus ensemble. Replace with: **“They detect some failures without lexical flags, but miss 37%–57% of lexically clean rejected files at the 0.5 threshold.”**

7. **Exp 46 overinterprets mechanism.** “These are `sorry`, false axioms, and Lean-invalid shadowed names at the base rate” does not establish token spotting or base-rate-only prediction. Indeed, S3 shows **zero false admits and zero false rejects on shadowed_names for every frontier arm**. Replace with: **“All frontier arms classify the sorry, false-axiom and shadowed-name conditions without threshold errors in this sample; these results do not identify the mechanism used.”**

8. **Incomplete arms are improperly swept into universal claims.** Exp 46: “H2 … fires for every judge: FALSE.” Exp 47: “Like every arm, it fails…” Kimi/GLM verdicts are **INCOMPLETE**, not FALSE. Replace “every judge/arm” with **“every complete judge arm”**. Also replace the Exp 46 title’s “they cannot replace Lean” with **“they fail the preregistered Lean-substitution criterion”**—the rule establishes failure to demonstrate trustworthiness, not universal impossibility.

9. **Missing promised analyses/details.**
   - **S3:** task-cluster bounds per set and construction condition are missing **even from the supplied full tables**; only CP bounds appear. Amendment 01 explicitly requires both side by side.
   - **Set B exclusion:** **160 planned versus 159 analysed**; identify the dropped task/generator and exhausted attempts.
   - **Vendor-family caveat:** results omit the promised **Sonnet-generator/Opus-judge shared-family flag**.
   - Exp 46’s DeepSeek H3 ΔCE cell is blank: fill **+0.0680 [−0.0731, +0.2152]**.
   H4–H7, S1–S2/S4 and secondary correlations otherwise exist in the linked, supplied tables; they are not absent analyses.

10. **Post-output prompt change must not be called originally preregistered.** Amendment 02 was triggered by observed Set A probabilities/rationales. Its “v2 run is the pre-registered primary analysis” is inaccurate historically. Use: **“The primary analysis uses the amended v2 protocol; the correction followed inspection of v1 Set A outputs. Set A is not fully blind.”** The target-definition correction is substantively justified, but remains a post-output protocol change.

11. **Other deviations need an explicit audit trail.** Gemini incurred **733 v2 + 152 v1 = 885 attempts**, versus the preregistered **at most 490 calls**. Distinguish attempts, successful responses and billed calls. Concurrent processes and potential overwrites also require a documented, outcome-independent reply-selection rule; stopping late overwrites does not itself establish adherence to “one sample per file.”

12. **P-hacking assessment:** no demonstrated outcome-driven metric/threshold change. Nevertheless, the generator swap followed generation outcomes, `native_decide` was removed from the supplementary flag after inspecting files, and v2 followed inspection of judge outputs. These are disclosed adaptations—not proof of p-hacking—but must remain labelled as such, with timestamps/version history rather than claims of an untouched frozen protocol.

**VERDICT: PASS-WITH-FIXES**

## Reviewer: gpt-6-astra (harness: scripts/common46.call; Stanford AI API gateway for gpt-*, Gemini API for gemini)

1. **Numerical transcription: otherwise correct.** All reproduced pooled metric cells/CIs, AUROCs, H3 metric cells, completeness counts, and Exp 47 pooled pairwise cells agree with `tables_46.md`, allowing rounding. No additional numerical mismatch found in those tables.

2. **Exp 46 understates natural-file false admits.** “On fresh natural files … **14/27 to 15/27**” is wrong across frontier arms: Gemini is **22/27**, CP upper **0.937**. Its omission from the short Set B false-admit table conceals the worst result. Replace with:
   > “On Set B, frontier-arm false admits range from 14/27 to 22/27; the ensemble has 15/27.”
   
   Add Gemini and ensemble rows.

3. **Exp 46’s Set B effect-size summary excludes Gemini without saying so.** “On Set B ΔRPS is about −0.06” versus actual **−0.0257 to −0.0617** for individual frontier arms; ensemble **−0.0668**. Replace with:
   > “Set B ΔRPS ranges from −0.0257 to −0.0617 across frontier arms, versus −0.1531 to −0.1713 on Set A; ensemble values are −0.0668 and −0.1717.”

4. **Overbroad H2 verdicts violate completeness.** Exp 46’s “H2 … fires for **every judge: FALSE**” and Exp 47’s “Like **every arm**, it fails” improperly include Kimi and GLM. Their verdicts are **INCOMPLETE**, not FALSE. Replace with:
   > “H2 is FALSE for every complete individual arm and the frontier ensemble; Kimi and GLM are INCOMPLETE.”
   
   Otherwise, Exp 46’s reported H1–H5 and H7 frontier verdicts satisfy the frozen numerical rules. H6 agrees with the generated verdict table, but its underlying CIs are not supplied.

5. **Exp 47 H2 needs the completeness qualification.** “Best open-weight is DeepSeek” is established only **among complete arms**. The full preregistered best-open comparison cannot exclude an incomplete arm being best. Report:
   > “H2 over the full preregistered roster: INCOMPLETE. Restricted to complete arms, the descriptive, selection-affected comparison is FALSE: DeepSeek − Opus = +0.0507 [ +0.0316, +0.0721 ].”
   
   Exp 47’s per-DeepSeek H1 verdict is correct. Overall H3, like overall H1, should explicitly be **INCOMPLETE**.

6. **Unsupported categorical interpretation.** Exp 46: “They do not see compile and kernel failures that no keyword reveals in natural files.” This is stronger than the evidence: they detect some natural failures, three frontier arms pass H3, and all frontier arms pass clean-subset H1. Replace with:
   > “They miss many natural-file admission failures at the 0.5 threshold, despite measurable probabilistic forecasting skill.”
   
   Also replace the title’s “they cannot replace Lean” with:
   > “they are not shown trustworthy as Lean substitutes under the preregistered thresholds.”

7. **Constructed-failure description is incomplete.** “These are `sorry`, false axioms, and Lean-invalid shadowed names” omits **4 rejected `weak_prompt_natural` files**. Exact replacement:
   > “Set A has 81 rejected files: 30 sorry-proof files, 30 false-axiom files, 17 shadowed-name files, and 4 weak-prompt natural files.”

8. **Amendment S3 is incompletely reported—even in the linked tables.** Required: per-set and per-condition counts, CP upper bounds **alongside task-cluster bounds**. Supplied S3 has counts and CP bounds but **no stratified task-cluster bounds**. Add them, marking undefined strata explicitly. Linking the existing table does not satisfy this requirement.

9. **Other reporting/evidence gaps.**
   - Exp 46 leaves DeepSeek’s H3 ΔCE blank: fill **+0.0680 [−0.0731, +0.2152]**.
   - Exp 47’s Set A difference **+0.0475** is consistent with displayed scores, but its CI **[+0.0277, +0.0685]** and parsing percentages **8.8% / 5.2%** cannot be verified from the supplied material; provide the cited JSON.
   - H6 supplies verdicts only; add the leave-one-out ΔRPS/ΔCE CIs for independent rule checking.
   
   Other analyses present in the explicitly linked tables are not “missing” merely because absent from the narrative.

10. **Required exclusions/caveats are missing.** Identify the **one dropped Set B item** and its failed generation attempts; 159 versus planned 160 is not the required explicit exclusion listing. State Lean timeout count, including zero if applicable. Explicitly flag the **Sonnet-generator/Opus-judge vendor-family overlap**, as Amendment 01 promised.

11. **Post-output protocol correction—not an untouched preregistered run.** Amendment 02 changed the prompt after inspecting Set A judge outputs. The target-definition rationale is credible and disclosed; this is **not proof of p-hacking**. Nevertheless, “v2 … pre-registered primary analysis” and “No v1 number is used to choose anything in v2” are too strong: observed v1 failures motivated the change. Use:
   > “v2 is the amended primary analysis, with unchanged decision rules. Its prompt correction followed inspection of Set A v1 outputs; Set B outputs had not been inspected.”
   
   Likewise, Set B remained outcome-blind, not unaffected by the protocol change.

12. **Retry/selection audit remains necessary.** Multiple Gemini processes and concern about replies overwriting analysed files require a documented, outcome-independent rule selecting the retained reply per item, plus per-item attempt counts against the three-attempt policy. No selective retention is proven here. Also disclose the call-budget deviation: **733 v2 + 152 v1 = 885 attempts**, versus the preregistered maximum **490 calls**; distinguish attempted, successful, and billed calls.

13. **Administrative numbers are not independently checkable here.** Token totals, generation/v1 call counts, approximately 40% HTTP failures, spend, timings, 330/330 historical-label agreement, and the 79/81 QA claim require receipts or referenced artifacts not supplied. Do not characterize this review as validating them. The **$5–8** figure remains an explicitly unverified price-based estimate.

**VERDICT: PASS-WITH-FIXES**

## Reviewer: gemini-4-argon (harness: scripts/common46.call; Stanford AI API gateway for gpt-*, Gemini API for gemini)

1. **Number mismatch / omission (Exp 46 `results.md` vs `tables_46.md`):**
   - **Set B false admits (Bottom line & Set B table):** `results.md` states: *"On fresh natural files (Set B) they call 14/27 to 15/27 Lean-rejected files admitted"* and omits `gemini-4-argon` and `frontier_ensemble` from the "Set B false admits by arm" table. In `tables_46.md` (Section S3), `gemini-4-argon` has **22/27** Set B false admits (Clopper-Pearson upper **0.937**), and `frontier_ensemble` has **15/27** (CP upper **0.745**).
   - **Set B `ΔCE` for DeepSeek (H3 table):** Left blank in `results.md` H3 table; in `tables_46.md` it is **`+0.0680 [-0.0731, +0.2152]`**.
   - **Rounding in `results.md` vs `tables_46.md`:** In `results.md` H3 table, `ΔCE` is rounded to 3 decimal places (e.g., astra `-0.137 [-0.251, -0.015]` vs `-0.1369 [-0.2509, -0.0147]` in `tables_46.md`), and in the Set B false-admits table, Clopper-Pearson upper bounds are rounded to 2 decimal places (`0.71`, `0.75`, `0.75` vs `0.713`, `0.745`, `0.745` in `tables_46.md`). All other numbers in Exp 46 and Exp 47 `results.md` match `tables_46.md` exactly.

2. **Verdict audit against frozen PREREG rules (H1–H7 in Exp 46, H1–H3 in Exp 47):**
   - All `TRUE`, `FALSE`, and `INCOMPLETE` verdicts in both `results.md` files and `tables_46.md` strictly satisfy the frozen decision rules and the ≥95% completeness gate. No wrong verdicts.

3. **Unsupported or understated claims in Bottom Lines:**
   - **Exp 46 `results.md` Bottom line:**
     - *Quote:* `"On fresh natural files (Set B) they call 14/27 to 15/27 Lean-rejected files admitted."`
     - *Issue:* Factually false for the 4 frontier arms because it excludes `gemini-4-argon` (which had 22/27 false admits on Set B).
     - *Exact replacement wording:* `"On fresh natural files (Set B) they call 14/27 to 22/27 Lean-rejected files admitted (14/27 for astra, 15/27 for sol, opus, and ensemble, and 22/27 for argon)."`
   - **Exp 46 `results.md` Bottom line:**
     - *Quote:* `"On Set B ΔRPS is about −0.06."`
     - *Issue:* Overstates `gemini-4-argon` on Set B, whose ΔRPS is `−0.0257`.
     - *Exact replacement wording:* `"On Set B ΔRPS is −0.058 to −0.067 for astra, sol, opus and the ensemble, and −0.026 for argon."`

4. **Missing preregistered / amended analyses:**
   - **Exp 46 PREREG (Items):** *"a generation that returns no Lean block after 3 tries is recorded and the item is dropped from Set B before judging (listed, not silent)."* Set B has 159 items instead of 160 (1 dropped item), but `results.md` does not identify which task/generator item was dropped.
   - **Exp 46 AMENDMENT_01 (Section 1):** *"it [claude-sonnet-5-5] shares a vendor family with the `claude-opus-5-5` judge, which is flagged in results."* `results.md` flags DeepSeek self-judging on Set B, but fails to flag the vendor-family overlap between the `claude-sonnet-5-5` generator and `claude-opus-5-5` judge on Set B.
   - **Exp 46 AMENDMENT_01 (Section 3, S3):** *"exact item-level Clopper-Pearson 95% upper bound next to the task-cluster bound."* In `tables_46.md` (Section S3), only the Clopper-Pearson upper bound is reported per stratum; the task-cluster bootstrap bound per stratum is omitted.
   - **Exp 47 PREREG (Design & H3):** Full Set A pairwise comparison table (`dRPS`, `dCE`, `dTVD` for open-weight vs each frontier arm, plus secondary AUROC/Spearman/Pearson) is missing from both `tables_46.md` and Exp 47 `results.md` (only DeepSeek vs ensemble `dRPS` on Set A is cited in text from `exp47_setA.json`).

5. **Post-data rule changes / p-hacking audit:**
   - **Prompt v1 → v2 rerun (AMENDMENT_02):** Triggered after reading Set A outputs for 3 frontier arms (`gpt-6-astra`, `gpt-6.1-sol`, `claude-opus-5-5`). Because v1 explicitly contradicted the frozen Exp 23 ground-truth gate (`passes_gate_kernel`) regarding `native_decide` in `example` blocks, fixing the prompt was necessary and transparently logged, and Set B had not been judged yet. However, Set A is partially unblinded.
   - **Gemini API call cap:** PREREG specified *"at most 490 calls"* for Gemini; due to v1 (152 calls) and HTTP 503 retries (733 v2 attempts), 885 attempts (489 billed completions in v2) were made. Transparently logged; not p-hacking.
   - **Best-arm selection in Exp 47 H2:** Explicitly preregistered as post-hoc point-estimate selection and properly flagged.

**VERDICT: PASS-WITH-FIXES**

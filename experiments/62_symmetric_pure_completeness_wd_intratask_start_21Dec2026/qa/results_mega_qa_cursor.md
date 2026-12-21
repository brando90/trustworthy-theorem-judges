## Results Mega QA — Exp 62 (Reviewer 2)

**(1) Metrics order:** Main table is correct: RPS → clipped CE (eps=1e-6) → **10-bin** ECE → strict 4-edge crossed-win + CP95 → tie-credited CW → AUROC → Spearman → Pearson.

**(2) Consistency:** Counts check out (N=36=18+18; 144×2 arms×3 models=864). Deltas/contrasts match table arithmetic (Opus dCE=+0.001484; pairwise dCE=+0.024479). Stratum W/D RPS/CE average to M1L. **Issue:** Opus Pearson `1.0000` with Spearman `0.9639`/`0.9248` and non-degenerate class means is incompatible if Pearson is exact (perfect linearity ⇒ two point masses ⇒ Spearman=1); gpt rows are fine.

**(3) Honesty:** Amendment 01 correctly treats `proj_weak_align` as semantic type-binding, not a failed surface cue. M0L “retaining Lean type signature” is stated and used in H2 without hiding it.

**(4) Overclaim:** “H1 CONFIRMED / solved at ceiling” is strong vs strict CP95 floor **0.903**; point estimate 36/36 is fine if framed that way.

**VERDICT: ACCEPT-WITH-FIXES**  
Fixes: (a) report true Opus Pearson (or note 4-dp rounding) so it coheres with Spearman/means; (b) rephrase H1 as 36/36 point estimate with CP95 [0.903, 1.000], not unqualified “solved/confirmed.”

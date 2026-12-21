**TLDR-start:** [Experiment 57: Results Mega QA]

**Verdict: ACCEPT-WITH-FIXES.**

All reported Clopper–Pearson bounds are correct, assuming independent binomial trials. Counts and point-estimate differences are consistent within rounding. The preregistration and amendment texts were omitted, so compliance remains unverified.

**Required fixes before committing**

1. **Bootstrap consistency.** Astra’s ΔRPS upper bound of +0.1516 implies a paired lower bound near −0.4016 with identical bootstrap draws and negligible M1L loss. Reported −0.4004 warrants reconciliation or disclosure of separate resampling.
2. **Leakage.** Replace “zero leakage” with “no detectable directional leakage.” Few discordant pairs provide limited power.
3. **H57a.** State that performance depends on program-body availability. The ablation cannot establish semantic reasoning, and identical prompts structurally constrain crossed wins.
4. **H57b.** Describe overconfidence relative to the balanced, unidentifiable target. The one-sided predictions support rejection bias, but attributing it specifically to `sorry` requires a control.
5. **Proper scores.** Separate RPS and clipped CE from binned ECE, which is a calibration diagnostic. Specify that displayed zero CE values are rounded. Restrict the approximately 3× gap to CE (2.68×–3.23×), acknowledge clipping sensitivity, and avoid implying statistically established between-model differences.

**TLDR-end:** [Experiment 57: Core findings supported, interpretation and statistical reporting need revision.]
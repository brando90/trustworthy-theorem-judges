**Verdict: ACCEPT-WITH-FIXES**

**Internal consistency.** Clopper–Pearson bounds match exact two-sided 95% intervals: 32/32 → [0.8911, 1.0000], 0/32 → [0.0000, 0.1089], 8/8 → [0.6306, 1.0000], 9/9 → [0.6637, 1.0000], 0/9 → [0.0000, 0.3363]. Table ΔRPS/ΔCE vs const, paired M1L−M0L point estimates, leak counts (64 pairs), and parse 164/164 all add up. Astra/Sol mass is entirely `p=0.5` or `p≥0.9`, and implied extreme means are ≈0.999, so “often 1.0” is numerically supported. One-sided high-`p` plus `frac(p≤0.1)=0` supports stub rejection, given that high `p` means defective.

**Honesty / proper-score rigor.** Core H57a/H57b pattern holds: M0L RPS/CE worse than constant, crossed wins 0/32, correlations ≈0. Several claims overreach.

**Fixes before `results.md`:**
1. Replace “Zero leakage” with low, roughly symmetric identical-prompt disagreement (6/64, 3/64, 3/64).
2. Attribute the ~3× severity gap to **CE** (Astra 3.23×, Sol 2.68× vs Opus). RPS is nearly flat across models (0.341–0.367).
3. Stop listing TVD/10-bin ECE as a proper score; keep RPS and CE as the proper scores.
4. Soften “CONFIRMED” / “EXPOSED”; state p-polarity explicitly for the sorry-rejection reading.
5. Note Opus still has some `p<0.5` (`mean(|p−0.5|)` exceeds `mean(p)−0.5`).

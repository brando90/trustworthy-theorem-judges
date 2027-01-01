# Results · Opus fallback forecast sensitivity · 01-01-2027

As of 01-01-2027, **Opus is closer to Argon than to Astra under every allowed replacement of the ten fallback forecasts**, on both mean absolute expected-score gap and mean total variation. When the ten rows are omitted, the largest observed changes in the Opus gaps are 0.007022 score points and 0.003002 total variation. Arbitrary replacements can shift the gaps considerably more. These ranges quantify sensitivity to a fixed block of forecasts and leave a causal harness effect unresolved.

## Scientific outcomes

Joined all 175 distinct artifact IDs across the three 11-26-2026 Experiment 28 exports at `4dd5116ae1b915a2119e275710469708e95c00c7`. The comparisons use Claude Opus 5.5 via Antigravity on 165 rows and Claude Code on 10, GPT-6 Astra via Codex, and Gemini 4 Argon High via Antigravity. The ten Claude Code rows are items 091–100, as documented by [Experiment 96](../96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/results.md). The 165-row column uses the same artifacts for every pair and fixes the Opus harness only. The [preregistration](PREREG.md) preceded computation at `315827dd`. The [aggregate output](summary.json) records the pinned paths and shared request bundle identifier.

Each artifact gets equal weight. The expected-score gap is the absolute difference of the forecasts’ means on the 0–5 scale. Total variation is half the sum of the six absolute probability differences and ranges from zero to one. “Replacement shift” is the change from the observed 175-row mean when only the ten Opus forecasts are replaced.

| Metric | Pair | Full (175) | Antigravity Opus subset (165) | Fallback subset (10) | Full minus 165 | Sharp full-panel bounds | Replacement shift |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Absolute expected-score gap | Opus–Astra | 0.452069 | 0.459091 | 0.336200 | −0.007022 | [0.432857, 0.686183] | [−0.019211, +0.234114] |
| Absolute expected-score gap | Opus–Argon | 0.235874 | 0.240000 | 0.167800 | −0.004126 | [0.226286, 0.480217] | [−0.009589, +0.244343] |
| Absolute expected-score gap | Astra–Argon | 0.350846 | 0.354448 | 0.291400 | −0.003603 | [0.350846, 0.350846] | [0, 0] |
| Total variation | Opus–Astra | 0.346840 | 0.349842 | 0.297300 | −0.003002 | [0.329851, 0.386966] | [−0.016989, +0.040126] |
| Total variation | Opus–Argon | 0.162657 | 0.164382 | 0.134200 | −0.001725 | [0.154989, 0.211977] | [−0.007669, +0.049320] |
| Total variation | Astra–Argon | 0.270109 | 0.271055 | 0.254500 | −0.000946 | [0.270109, 0.270109] | [0, 0] |

The signed difference **Opus–Astra gap minus Opus–Argon gap** stays positive. The same replacement goes into both Opus comparisons, even where the two separate expected-score intervals overlap.

| Metric | Observed signed difference (175) | Sharp difference under shared replacement |
| --- | ---: | ---: |
| Absolute expected-score gap | +0.216194 | [+0.189920, +0.223223] |
| Total variation | +0.184183 | [+0.160320, +0.189406] |

Across all three pairs, Astra–Argon can become the closest pair by expected-score gap because its fixed value lies inside the Opus–Argon interval and below the Opus–Astra interval. The total variation ordering of all three pairs holds throughout.

## Why the bounds are sharp

Let $p_i$ be a fixed comparator forecast on fallback artifact $i$, $q_i$ a replacement Opus forecast, and $\mu(p)=\sum_{k=0}^5 k p_k$. For a metric $d$, let $S_d$ be the sum of the 165 observed gaps in that Opus comparison. The full gap is $(S_d+\sum_i d(q_i,p_i))/175$. For both metrics, choosing $q_i=p_i$ gives zero on that row, so the lower endpoint is $S_d/175$.

- **Expected-score gap.** The mean $\mu(q_i)$ lies in $[0,5]$. The greatest absolute distance from $\mu(p_i)$ is $\max\{\mu(p_i),5-\mu(p_i)\}$, realized by a point mass at the farther endpoint.
- **Total variation.** Write $q_i=\sum_k q_{ik}\delta_k$, where $\delta_k$ puts all mass on score $k$. The triangle inequality gives $\mathrm{TV}(q_i,p_i)\leq\sum_k q_{ik}\mathrm{TV}(\delta_k,p_i)=\sum_k q_{ik}(1-p_{ik})\leq 1-\min_k p_{ik}$. A point mass at a least-probable score attains the last bound.

Choose the maximizing witness separately for each fallback artifact and add its gap to $S_d$ before dividing by 175. This produces the attained upper endpoint for each metric and pair. Astra–Argon is fixed because neither forecast is replaced.

For the shared-replacement difference, let $a_i$ and $g_i$ be Astra and Argon. The reverse triangle inequality bounds $d(q_i,a_i)-d(q_i,g_i)$ between $-d(a_i,g_i)$ and $+d(a_i,g_i)$. This applies to total variation and also to absolute distance between scalar expectations. Choosing $q_i=a_i$ or $q_i=g_i$ attains the corresponding bound. Sum those endpoints over the ten artifacts, add the observed signed sum from the 165, and divide by 175. Each range concerns one statistic. By continuity along mixtures of the minimizing and maximizing completions, intermediate values are also feasible.

## Interpretation and remaining gate

The observed values describe the complete published panel. The sharp intervals condition on the 165 saved Opus forecasts and the two full comparator exports, and permit independent replacement for each fallback artifact. They are identified ranges under those assumptions. The study provides no sampling interval or population-level uncertainty estimate. The observed deletion difference changes item composition and mixes item selection with harness. A harness-effect estimate would require matched Antigravity Opus forecasts on the same ten items and a way to distinguish harness from run-to-run variation. The three historical cross-harness overlaps cover zero of the ten fallback items. Agreement with human ratings, performance on new artifacts, and the actual missing Antigravity forecasts remain unmeasured here.

Experiment 39 remains sealed. Its remaining prerequisites are ten Antigravity Opus forecasts for items 091–100, an Argon label-in-prompt Pearson correlation of at least 0.99 (last recorded 0.621678), and the existing workload sign-off. Any changed judge features must be re-pinned before collection. These requirements are documented in the [prior audit](../96_audit_opus_harness_and_argon_label_control_offline_start_31Dec2026/results.md#remaining-gate).

## Implementation tests

The [reproduction commands](README.md#reproduce-from-the-repository-root) rerun the calculation and test suite. The suite has 15 synthetic tests. It checks the ID join, failure on invalid input, metric arithmetic, equal artifact weights, 441 single-row peer/replacement combinations, and all 441 joint replacements in a two-fallback-row fixture. The offline replay reproduced the aggregate output byte for byte. A separate decimal recomputation with explicit endpoint witnesses agreed on 64 aggregate values within $10^{-15}$. The executable opens only the three pinned local forecast blobs. No labels or new model calls enter the analysis.

# Experiment 80 Amendment 01 — Resolution of `agy` Plan QA (`GO-WITH-FIXES`, Before Any LLM Calls)

- **Date:** 12-25-2026 (before any LLM call in Experiment 80).
- **Source:** `qa/plan_qa_agy.txt` (`gemini-4-carbon-high` 1-pass Light Plan QA).

## Resolved Findings
1. **Existential theorem-splicing fix & `{fn_def}` in `Cert80_I` (`scripts/dual_witness_verifier80.py`):** Replaced raw `{val}`/`{xval}` theorem-type splicing with untrusted-input-free existential theorems (`∃ args, Pre args ∧ ¬ Post ...`) proved via typed `mk_cert`, added explicit `=`-precedence splice-exploit controls (`splice_exploit_blocked = True`), and exposed `{fn_def}` before `def f_bug` in `Cert80_I`. Re-verified `100%` trusted controls on amended `bank79.json` (`10/10` adversarial, `splice_exploit_blocked = True`, `24/24` Channel 1, `24/24` Channel 2, `0/24` Channel 1 FP, `0/24` Channel 2 FP).
2. **Runner `cli_lanes.py` & JSON-boolean fixes (`scripts/run_exp80.py`):** Fixed `raw, meta = call_single_attempt(model, req["prompt"], att, timeout=timeout)`, normalized unquoted JSON booleans `True`/`False` to Lean `"true"`/`"false"`, rejected boolean `p_valid`, listed `;` in the prompt's forbidden list, and set `--timeout 360`.
3. **Post-run RPS & failure-mode breakdown (`scripts/analyze80.py`):** Added per-model binary RPS (`mean((p_valid - y)^2)`), full category/failure-mode breakdown, and direct comparison with Experiment 79 `M2`.

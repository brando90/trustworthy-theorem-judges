# Experiment 86 Amendment 01 — Resolution of `agy` Plan QA (`GO-WITH-FIXES` -> `GO`, Before Any LLM Calls)

- **Date:** 12-25-2026 (committed BEFORE any LLM calls).
- **Source:** `qa/plan_qa_agy.txt` (`gemini-4-carbon-high` 1-pass Light Plan QA).

## Resolved Findings
1. **Fixed mid-statement `:=` truncation, `Prop` predicate truncation, and Lean identifier regex (`scripts/extract_wild86.py`):** Replaced naive `split(":=", 1)` with bracket/paren/comment-aware top-level proof delimiter search; preserved full `Prop`/`structure`/`inductive` specification predicates (no 10-line cap); updated identifier regex to `[^\s:(\[{=]+` preserving `?`, `!`, and Unicode; added proof-body `native_decide` tracking; aligned low-stratum selection to `<= 4.5` (`20` items) and updated counts (`2,731` theorems, `max_sig_chars = 25,284`).
2. **Hardened `scripts/sandbox_oracle86.py` (`10/10` self-tests passing):** Restricted `f_bug_py` to top-level `FunctionDef` only; blocked `__*`, `getattr`, `globals`, `locals`, `vars`, `breakpoint`, `builtins`; selected `f_bug` by name; added `copy.deepcopy(args)` across `pre`/`src`/`f_bug` calls; redirected user `stdout` to `StringIO` before sentinel JSON output; enforced `RLIMIT_CPU` + `5s` timeout; enforced `symbol_match` when a non-empty `cited_symbol` is supplied.
3. **Stripped `item_id` and `task` from prompts (`scripts/run_exp86.py`).**
4. **Statistical & framing upgrades (`scripts/analyze86.py`):** Added BOTH `slice40`-LOTO and `full100`-LOTO constant baselines, added `10,000`-draw task-cluster bootstrap 95% CI on `ΔHuman` alongside the permutation p-value, reported raw `verdict == "defective"` counts beside filtered counts, and renamed `"Executable-Oracle"` to `"Python-Disagreement Witness Filter"` to make clear that Python disagreement checks `source.py(x) != f_bug(x)` rather than Lean kernel satisfaction.

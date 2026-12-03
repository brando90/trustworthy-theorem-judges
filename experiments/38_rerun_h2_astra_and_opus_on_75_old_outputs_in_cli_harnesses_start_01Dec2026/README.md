# Experiment 38: Same-harness CLI rerun of H2 GPT-6 Astra and Claude Opus 5.5 on the 75 old outputs (start 12-01-2026)

**Doc link:** `experiments/38_rerun_h2_astra_and_opus_on_75_old_outputs_in_cli_harnesses_start_01Dec2026/README.md`

**As of:** 12-02-2026 21:30 PST.

**TLDR:** Pre-registered 450-call subscription-CLI rerun: 225 Codex CLI `gpt-6-astra` high calls plus 225 Claude Code `claude-opus-5-5` high calls, covering the 75 old outputs × 3 repeats at $0.00 extra. It tests whether the Experiment 25 old-set overscoring (+0.51 and +0.56) is judge-intrinsic or a harness/effort artifact.

**Status (12-02-2026): run complete, 450/450 valid scores. Verdict `FAIL — HARNESS_SHIFT_FOUND (diagnostic)`.**

- GPT-6 Astra's old-set bias under Codex CLI is +0.41 [−0.02, +0.82]. Its lower bound falls below 0, so H1 fails for Astra.
- Claude Opus 5.5's bias persists at +0.50 [+0.19, +0.84].
- The pooled set-aware dRPS moves by under 0.005 for both judges, so H2 holds.
- Diagnostic, not confirmation; no DT; not Lean-checked proofs. Not yet committed: awaiting Brando's QA.

- [PREREG.md](PREREG.md): hypotheses, SHA-256 pins (225-request H2 JSONL `d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483`, verified), metrics and pass/fail rule.
- [results.md](results.md): bottom line, tables (RPS, CE and TVD first), harness and lane for every call, the failed-attempt list and caveats.
- [38_same_harness_cli_rerun_on_75_old_outputs.tex](38_same_harness_cli_rerun_on_75_old_outputs.tex): result fragment.
- `scripts/`:
  - `render_requests.py`: renders the requests into `/tmp`; never committed.
  - `run_h2_cli.py`: resumable runner with an 80% quota gate.
  - `analyze.py`: metrics and plot.
- `tests/test_exp38.py`: run `python3 -m pytest -q tests/` from this folder.
- `results/`:
  - parsed scores CSV;
  - `metrics_12-02-2026.json`;
  - plot;
  - raw response logs (no prompts).
- Rerun order:
  1. `python3 scripts/render_requests.py`
  2. `python3 scripts/run_h2_cli.py --judge astra --route vals-codex --out results/raw_old75_cli_astra.jsonl`
  3. `python3 scripts/run_h2_cli.py --judge opus --route claude-stanford --out results/raw_old75_cli_opus.jsonl`
  4. `python3 scripts/analyze.py`
- Original cold-runnable prompt: `../../plan/helpers/h3.md`.

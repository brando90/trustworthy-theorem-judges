# Exp 46/47 relaunch and infrastructure log

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/RELAUNCH_LOG.md>

All times PST, 12-02-2026. Raw replies that parsed are cached and never re-asked, so a relaunch only re-asks missing or unparsed cells.

- 21:05 smoke test on skampere1: Lean 3/3 Set A rows as expected (faithful 1, dropped 1, false-axiom 0); all 7 judge arms parsed on 2 items; Set B generation 0/4 because replies hit the 12k max_tokens before the Lean block.
- 21:10 launch `run_a.sh` (Lean Set A, 24 workers; `judge.py all 4 0 A`).
- 21:12 generator max_tokens 12k -> 32k (commit 1fc20aa); launch `run_b.sh` (generation -> Lean Set B -> judges Set B).
- 21:15 Lean Set A complete: 330/330 rows, 249 admitted.
- 21:25 observed: `gemini-4-argon` 89/94 attempts HTTP 503 (Google API overload at 4 concurrent); open-weight arms (`GLM 5.3`, `DeepSeek V4.1 Flash 1017`) sometimes spend all 16k tokens reasoning and return no JSON, and the gateway returns the identical cached reply on an identical retry (0.2 s). Fix: kill `judge.py all` for Set A and relaunch one process per arm; `JUDGE_MAX_TOKENS=48000` for the open-weight arms (a cap, not a sampling change; makes the retry a different request); Gemini at 1 worker with 8 attempts and 30 s x attempt backoff. Prompt, model, sampling and parsing unchanged.

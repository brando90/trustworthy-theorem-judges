# Exp 46/47 relaunch and infrastructure log

**Doc link:** <https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/RELAUNCH_LOG.md>

All times PST, 12-02-2026. Raw replies that parsed are cached and never re-asked, so a relaunch only re-asks missing or unparsed cells.

- (times before 21:29 are approximate)
- 21:05 smoke test on skampere1: Lean 3/3 Set A rows as expected (faithful 1, dropped 1, false-axiom 0); all 7 judge arms parsed on 2 items; Set B generation 0/4 because replies hit the 12k max_tokens before the Lean block.
- 21:10 launch `run_a.sh` (Lean Set A, 24 workers; `judge.py all 4 0 A`).
- 21:12 generator max_tokens 12k -> 32k (commit 1fc20aa); launch `run_b.sh` (generation -> Lean Set B -> judges Set B).
- 21:15 Lean Set A complete: 330/330 rows, 249 admitted.
- 21:18 observed: `gemini-4-argon` 89/94 attempts HTTP 503 (Google API overload at 4 concurrent); open-weight arms (`GLM 5.3`, `DeepSeek V4.1 Flash 1017`) sometimes spend all 16k tokens reasoning and return no JSON, and the gateway returns the identical cached reply on an identical retry (0.2 s). Fix: kill `judge.py all` for Set A and relaunch one process per arm; `JUDGE_MAX_TOKENS=48000` for the open-weight arms (a cap, not a sampling change; makes the retry a different request); Gemini at 1 worker with 8 attempts and 30 s x attempt backoff. Prompt, model, sampling and parsing unchanged.
- 21:20 Set B generator `GLM 5.3` replaced by `claude-sonnet-5-5` (AMENDMENT_01): 24/24 GLM attempts exhausted 32k tokens with no Lean block. Old generation process killed, `generate.py 8` relaunched with the new generator list (cached DeepSeek files kept).
- 21:22 independent design review (4 reviewers, all SOUND-WITH-CAVEATS) -> AMENDMENT_01 analyses S1-S4.
- 21:30 `gemini-4-argon` Set A relaunched at 3 workers, 8 attempts (1 worker was too slow: about 1 parsed item per 2 min with 503 backoffs). Gateway arms by then: claude-opus-5-5 251/330, gpt-6-astra 237/330, gpt-6.1-sol 220/330 parsed.
- 21:35 new ssh sessions to skampere1 could no longer read the AFS home (keys, user site-packages, elan); processes started earlier kept running. Fix, no change to any computation: `HOME=/lfs/skampere1/0/brando9`, a venv on /lfs (openai 2.24.0, numpy, scipy, matplotlib), elan from `/lfs/skampere1/0/brando9/.elan/bin`, and `common46.key()` falls back to the /lfs key directory (keys are read at run time, never written to the repo or logs).
- 21:40 Set B pipeline relaunched after the session break (`run_b2.sh`: Lean Set B on the 159 generated files; cached generations reused). Lean Set B complete: 159 files, 132 admitted.
- 21:45 v1 prompt found to misdefine admission (AMENDMENT_02). All v1 judge processes killed by PID; v1 replies kept under `results/judge_raw/` as a failed run (committed in 2e3fc64).
- 21:55 v2 launched (`run_v2.sh`): one process per arm, all 7 arms on Sets A and B, same per-arm settings as 21:18/21:30 (Gemini 3 workers, 8 attempts; open-weight `JUDGE_MAX_TOKENS=48000`). Smoke test on W7_083 before launch behaved as intended (faithful 0.99, sorry 0.0).
- 21:58 progress (A parsed): claude-opus-5-5 302, gpt-6.1-sol 260, gpt-6-astra 256, DeepSeek 41, gemini-4-argon 19, Kimi K3 17, GLM 5.3 10. Failures so far: Gemini 7 HTTP 503 (retried), GLM 5.3 2 and Kimi K3 1 gateway HTML error pages (retried). No relaunch needed.

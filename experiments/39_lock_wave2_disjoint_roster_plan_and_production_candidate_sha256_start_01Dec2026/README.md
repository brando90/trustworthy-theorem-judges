# Experiment 39: Lock Wave-2 disjoint T/A/H roster plan and single-vector production-candidate SHA-256 (start 12-01-2026)

**Doc link:** `experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/README.md`

**TLDR:** This is a pre-registered `$0.00` CPU governance and candidate-pinning step: N5 Part A only; N5 Part B, rater dispatch, is out of scope. It produces the machine-checked Wave-2 disjoint T/A/H roster plan required by `PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md` §4. It also pins single-vector full-`DEV_HISTORY_445` parameter SHA-256 manifests for `candidate_fsc_v1_full50_modal` and `fg8_3fam_struct_full50`.

**Status, as of 12-02-2026:** Run complete. PREREG verdict **`PASS (pre-Wave-2 governance & freeze ready; awaiting Phase 1 hygiene + Brando Exp 15 sign-off)`**.

- G1, disjointness: 0 violations.
- G2, bit-identical single-vector refits: pass.
- G3, `m = 51` matches the Experiment 34 power receipt: pass.

Wave-2 is **not open**. Three things block it:

- Brando's Experiment 15 sign-off on `m`.
- The `item091..item100` Opus harness unification.
- `agy_argon` passing label-in-prompt `>= 0.99`.

Nothing has been committed. Brando commits after QA.

- [PREREG.md](PREREG.md): verification gates `G1`–`G3`, SHA-256 pins, and boundaries.
- [results.md](results.md): verdicts, diagnostic reference table, denominators, skipped cells, caveats.
- [WAVE2_DISJOINT_ROSTER_PLAN_12-01-2026.md](WAVE2_DISJOINT_ROSTER_PLAN_12-01-2026.md) and [results/wave2_disjoint_roster_plan_12-01-2026.json](results/wave2_disjoint_roster_plan_12-01-2026.json): the roster plan for Amendment §4. It contains:
  - the `m` options and the default `m = 51`;
  - the `30/15/51` task-family-group slots from VB256 after the `DEV_HISTORY_445` exclusion;
  - the reserved solver run IDs;
  - the rater codes `W2_H01`..`W2_H18`.
- [production_candidate_pre_wave2/PRODUCTION_CANDIDATE_MANIFEST.json](production_candidate_pre_wave2/PRODUCTION_CANDIDATE_MANIFEST.json): SHA-256 digests of the two parameter files and in-sample forecasts, the input pins, and the open hygiene gates.
- Receipts:
  - [results/g1_g3_verification_12-01-2026.json](results/g1_g3_verification_12-01-2026.json)
  - [results/g2_production_candidate_and_reference_metrics_12-01-2026.json](results/g2_production_candidate_and_reference_metrics_12-01-2026.json)
- Scripts:
  - [scripts/build_and_verify_wave2_lock.py](scripts/build_and_verify_wave2_lock.py) for G1 and G3; `--verify-only` re-checks the saved plan.
  - [scripts/fit_production_candidate.py](scripts/fit_production_candidate.py) for G2.
- Tests: [tests/test_wave2_lock.py](tests/test_wave2_lock.py), 20 tests.
- Result fragment: [39_wave2_disjoint_roster_and_candidate_sha256_lock.tex](39_wave2_disjoint_roster_and_candidate_sha256_lock.tex).
- Cold-runnable execution prompt: `../../plan/helpers/h5a.md`.

Reproduce (CPU, no keys needed):

```bash
unset OPENAI_API_KEY ANTHROPIC_API_KEY GEMINI_API_KEY XAI_API_KEY
python3 scripts/build_and_verify_wave2_lock.py
python3 scripts/fit_production_candidate.py
python3 -m pytest -q tests/test_wave2_lock.py
```

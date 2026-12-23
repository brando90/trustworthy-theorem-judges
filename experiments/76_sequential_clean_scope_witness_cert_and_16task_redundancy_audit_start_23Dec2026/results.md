# Experiment 76 Results — Clean-Scope Sequential Lean Witness Certification & 16-Task Exp 71 Redundancy Sensitivity Audit

- **Date:** 12-23-2026 (America/Chicago) | **Spend:** `$0.00` (`0` new LLM calls; 100% deterministic Lean 4.22.0 + Mathlib and CPU Python).

## 1. Part A — Clean-Scope Sequential Deduplicated Lean 4.22 + Mathlib Witness Certification (`192/192` Receipts)
- **Controls & Execution Accounting:** `clean_scope_stripped_exp71_unsound_false = True` (verified across `16/16` files), adversarial allowlist rejected `5/5`, sound-control false positives `0/16`. Cache accounting: `65` unique cache keys (`33` receipt Lean compilations + `32` `p >= 0.5` non-Lean early returns, plus `16` sound-control Lean runs = `49` actual Lean compilations).
- **Pooled Certified FA & Preregistration Reconciliation:** Pooled across `exp70 + exp71`, certified FA (`y=1`) is **`0/32` (`0.0%`, CP95 `[0.000, 0.109]`)** on all `3/3` models. The preregistered `16/16` zero-timeout target on `exp71` was **not met**: `1` shared `120.091s` timeout occurred on `humaneval_set__humaneval_13__gcd__subtle_unsound` (witness `"0 0"`), reused via cache across all 3 models (`3` timeout receipts total), giving **`15/16` (`93.8%`)** verified recall on all `3/3` models.

| Source | Model | Certified FA (`y=1`) [CP95] | Verified Recall (`y=0`) | Categories |
|---|---|---:|---:|---|
| `exp70` | `claude-opus-5-5` | 0/16 [0.000, 0.206] | **15/16** | `disproof_failed=1, verified=15` |
| `exp70` | `gpt-6-astra` | 0/16 [0.000, 0.206] | **15/16** | `disproof_failed=1, verified=15` |
| `exp70` | `gemini-4-neon-high` | 0/16 [0.000, 0.206] | **16/16** | `verified=16` |
| `exp71` | `claude-opus-5-5` | 0/16 [0.000, 0.206] | **15/16** | `timeout=1, verified=15` |
| `exp71` | `gpt-6-astra` | 0/16 [0.000, 0.206] | **15/16** | `timeout=1, verified=15` |
| `exp71` | `gemini-4-neon-high` | 0/16 [0.000, 0.206] | **15/16** | `timeout=1, verified=15` |

## 2. Part B — 16-Task Semantic Redundancy Audit & Sensitivity Re-Scoring (`N = 13` Unresolved Retained Tasks)
- **Audit Summary & Honest Scoping:** `3/16` tasks identified redundant (`easy_set__11_myfirstchar, security_set__security_6858__safe__102_unsafebarekeybaselookup_safe, security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe`); `13/16` unresolved tasks retained for sensitivity re-scoring. **Scoping note:** `lean_opaque_check_proved_redundant = False` reflects non-provability under our bounded `[irreducible]` `simp_all`/`omega`/`decide` tactic (including timeouts) and does **not** constitute a Lean proof of semantic non-redundancy (as confirmed by the 2 previously known redundant tasks also returning `False` under the automated tactic, and by dual-company `agy` QA independently identifying 4 additional uninterpreted-function redundant tasks in Lean 4.22.0—2 pointwise [`humaneval_22`, `security_128`] and 2 at the universally quantified theorem level [`finance_exposure`, `gov_cert_sigstore`]—whose exclusion to `N = 11` or `N = 9` further strengthens every `H71a`/`H71c`/`H75b` effect).
- **Statistical Tests:** `95%` task-bootstrap CIs (`B = 10,000` draws) and exact `2^13` two-sided paired task sign-flip tests with Holm correction (`m = 3`). Note that `H71a` is re-scored here against the constant baseline (`0.2222`) only; original Experiment 71 `H71a` also requires beating the edit-similarity baseline.

| Model | Tasks | `M2` RPS [95% CI] | H71a `M2 - Const` ΔRPS [95% CI] (Holm p) | H71c `M2 - M1` ΔRPS [95% CI] (Holm p) | H75b `M2 - M1_equiv` ΔRPS [95% CI] (Holm p) |
|---|---:|---:|---:|---:|---:|
| `claude-opus-5-5` | 13 | 0.1067 [0.0454, 0.1719] | -0.1155 [-0.1768, -0.0504] (0.0171) | -0.1474 [-0.2065, -0.0901] (0.0010) | -0.1604 [-0.2176, -0.1036] (0.0010) |
| `gpt-6-astra` | 13 | 0.1769 [0.1005, 0.2543] | -0.0453 [-0.1217, +0.0321] (0.2874) | -0.1504 [-0.2272, -0.0720] (0.0088) | -0.1494 [-0.2272, -0.0680] (0.0166) |
| `gemini-4-neon-high` | 13 | 0.0673 [0.0003, 0.1366] | -0.1550 [-0.2219, -0.0856] (0.0059) | -0.1928 [-0.2668, -0.1120] (0.0007) | -0.1026 [-0.1782, -0.0292] (0.0007) |

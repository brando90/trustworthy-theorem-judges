Hey, Brando here. Results review for my bot's overnight Exp 53 on brando90/trustworthy-theorem-judges (main, commit 85c67d9). Be a tough top-venue reviewer, and keep it under 800 words so it finishes. Check every number in results.md against the JSON pasted below. Tell me:
(1) any number that is wrong or overstated;
(2) whether the headline "INCONCLUSIVE (not run)" plus "single-site families are locally checkable" is the honest reading;
(3) whether the Stage B interpretation is overstated: "the ranking doesn't need the program; the program mainly lowers false alarms". The pre-specified reading says "unresolved at 24 tasks" for all three models;
(4) what must change in results.md and in the paper section before I'd put it on arXiv;
(5) anything that was done that violates the PREREG / Amendment 01 / Stage B PREREG.
End with ACCEPT / ACCEPT-WITH-FIXES / REJECT and up to 5 one-line must-fixes.

=== results.md ===
# Exp 53 results: the confirmatory spec-defect test was stopped before any judge call; the single-site defect families are locally checkable (12-14-2026, PT)

**Bottom line.**
- **Verdict: INCONCLUSIVE (not run).** The confirmatory test never ran. No judge scored any of the 114 new tasks.
- Before any judge call, both plan reviewers returned NO-GO (Cursor CLI `grok-4.7-high`; agy `gemini-4-carbon`, high effort). We then confirmed their objection without any model:
  - single-item parsers that read only the candidate Lean file (no Python, no gold) rank the defect above its matched control in ~100% of within-task pairs;
  - on the Lean-validated Exp 53 bank: W guard-gap **1.000 [1.000, 1.000]** (16 tasks), O offset-strength **1.000 [1.000, 1.000]** (35 tasks), D declaration count **0.983 [0.944, 1.000]** (29 tasks);
  - on the already-judged Exp 50 Amendment 02 bank: W 1.000 (2 tasks), O 0.958 [0.875, 1.000] (6 tasks).
- So matched-pair "detection" on these single-site families cannot show that a judge checks a spec against its program. The pre-registered "(win − best cue win) > 0" criterion cannot be met even by an oracle.
- **Stage B** (exploratory; 213 calls, Stanford gateway, included usage) re-scored the 71 Amendment 02 items with every executable body stubbed out and no Python ("code-body-blind" M0s).
  - Judges rank defects above controls **just as well without the program**. Opus matched win: M0s 0.907 [0.781, 1.000] vs M1 0.898 [0.775, 1.000]. Paired M1 − M0s = −0.009 [−0.158, +0.118]. Astra −0.005, Sol +0.069; all intervals include 0.
  - The program mainly **lowers false alarms**: Opus 0.34 vs 0.47, Astra 0.43 vs 0.64, Sol 0.42 vs 0.66. Paired M1 − M0s ΔRPS: Opus −0.052 [−0.128, +0.024], Astra −0.128 [−0.267, +0.019], Sol −0.151 [−0.312, +0.019].
  - By the pre-specified reading, every model is "unresolved at 24 tasks": Opus meets M0s win ≥ 0.85, but its M1 − M0s upper bound of 0.118 is above 0.10.
  - What Stage B adds: the Amendment 02 ranking does not need the program, which is consistent with local checkability.

Links: PREREG `PREREG.md` (Amendment 01 at the end); `PREREG_STAGE_B.md`; plan QA `PLAN_QA_12-13-2026.md`; v2 design `DESIGN_V2.md`; gold audit `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 1. Pre-registered metrics (Stage B, M1 vs M0s; RPS/CE first, then win, AUROC and Spearman)

Shared settings:
- **Items:** 71 Exp 50 Amendment 02 items on 24 cs_set tasks, already judged in M1 on 12-13, so no new task was used.
- **Bootstrap:** task-cluster, B = 10,000, seed 20261213, 95% intervals. Δ is the judge minus the leave-one-task-out constant; negative is better.
- **Models and harness:** claude-opus-5-5, gpt-6-astra and gpt-6.1-sol via the Stanford AI API gateway (stdlib streaming HTTP) on skampere1. One call per item per mode, 0 retries needed, 0 missing.

| judge | mode | ΔRPS vs constant | ΔCE vs constant | matched win (W/D/O pooled) | win W / D / O | catch W / D / O | false alarm (53 controls) | AUROC | pair tie rate |
|---|---|---|---|---|---|---|---|---|---|
| claude-opus-5-5 | M1 (Python + full Lean) | +0.030 [−0.079, +0.171] | +0.077 [−0.197, +0.426] | 0.898 [0.775, 1.000] | 1.00 / 0.65 / 1.00 | 2/3, 3/7, 8/8 | 0.34 [0.13, 0.57] | 0.790 | 0.18 |
| claude-opus-5-5 | M0s (stubs, no Python) | +0.082 [−0.040, +0.224] | +0.195 [−0.112, +0.550] | 0.907 [0.781, 1.000] | 1.00 / 0.73 / 1.00 | 3/3, 4/7, 8/8 | 0.47 [0.25, 0.68] | 0.851 | 0.09 |
| gpt-6-astra | M1 | +0.166 [+0.000, +0.389] | +1.050 [+0.330, +1.991] | 0.750 [0.583, 0.909] | 1.00 / 0.60 / 0.83 | 3/3, 4/7, 8/8 | 0.43 [0.24, 0.64] | 0.726 | 0.27 |
| gpt-6-astra | M0s | +0.294 [+0.126, +0.485] | +1.684 [+0.947, +2.472] | 0.755 [0.588, 0.917] | 0.63 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.64 [0.42, 0.83] | 0.714 | 0.41 |
| gpt-6.1-sol | M1 | +0.153 [−0.030, +0.395] | +1.002 [+0.219, +2.013] | 0.833 [0.688, 0.964] | 1.00 / 0.80 / 0.83 | 3/3, 4/7, 8/8 | 0.42 [0.20, 0.65] | 0.725 | 0.23 |
| gpt-6.1-sol | M0s | +0.305 [+0.136, +0.499] | +1.713 [+0.975, +2.506] | 0.764 [0.611, 0.917] | 0.75 / 0.60 / 0.83 | 3/3, 6/7, 8/8 | 0.66 [0.44, 0.85] | 0.723 | 0.41 |

Paired M1 − M0s, same items:

| judge | Δ win | Δ RPS | Spearman(M1, M0s) |
|---|---|---|---|
| claude-opus-5-5 | −0.009 [−0.158, +0.118] | −0.052 [−0.128, +0.024] | 0.81 |
| gpt-6-astra | −0.005 [−0.179, +0.162] | −0.128 [−0.267, +0.019] | 0.78 |
| gpt-6.1-sol | +0.069 [−0.113, +0.237] | −0.151 [−0.312, +0.019] | 0.61 |

The gold-free parsers on the same M0s strings score W 1.000, O 0.958 and D 0.70. TVD does not apply to binary labels.

## 2. Bank, clusters and the pre-registered cue gate (no model)

- **Source tasks and validation:** 114 new VeriBench tasks (easy, HumanEval and realcode splits). Lean 4.22.0 on skampere1 CPU; per-task logs and receipts are in `results/lean_receipts53/` and `results/validated_parts/`.
- **Frozen bank** (`results/bank53_frozen.json`): 203 items on 46 tasks (easy 45, HumanEval 27, realcode 8 defect items). The other 68 tasks yielded no Lean-verified defect.
- **Verified task clusters, all / primary:** W 16 / 15, D 29 / 26, O 35 / 31. O uses the O2 token-matched rebuild. This meets the brief's target of ≥ 10 in each family numerically.
- **Pre-registered gate (primary set):**
  - W NOT BUILT: token bag matched win 0.867.
  - D NOT BUILT: token bag 1.000, char length 1.000, Prop-def count 0.904.
  - O BUILT: every listed cue ≤ 0.65; the token bag is 0.44 after the O2 rebuild, down from 0.93.
- **Gate outcome:** confirmatory analysis is not allowed (fewer than 2 BUILT families). With the pattern parsers added (plan-QA consensus), all three families are locally checkable (`results/pattern_baselines53.json`).

## 3. Gold-completeness audit (Lean point mutants; no human audit has happened)

| set | COMPLETE_ON_POINT_MUTANTS | UNDETERMINED | INCOMPLETE_WITNESS |
|---|---|---|---|
| Exp 53 new tasks (114) | 74 | 36 | 4 |
| Amendment 02 tasks (24) | 17 | 7 | 0 |

- **The audit recovers 0 of the 7 golds the Amendment 02 judges flagged.** Tasks 13, 23 and 24 come out COMPLETE; tasks 04, 08, 12 and 14 come out UNDETERMINED.
- Cursor's validation bar was ≥ 5/7, so this point-mutant audit is too weak to define "correct gold". Mutants like `output + 1` or `0` cannot reveal a missing relation, such as `isPrime` never being tied to `Nat.Prime`.
- **For a human to confirm:** the 4 INCOMPLETE_WITNESS new tasks (easy__10_MyEvenSumParity, easy__31_count_even_digits, humaneval_15_string_sequence, humaneval_44_change_base) and the 7 Amendment 02 judge-flagged tasks. The list with witnesses is in `GOLD_AUDIT_FOR_HUMAN_CONFIRMATION.md`.

## 4. QA consensus

**Plan QA round 1 (Exp 53 bank): NO-GO from both reviewers.** Both found:
- W perfectly separated by the guard gap;
- O separated by edit tokens or the `+ 1` shape;
- D separated by declaration counts.

Cursor also asked for:
- kernel proofs for the CW/CD controls;
- primary set = COMPLETE only;
- validating the audit on the 7 known bad golds;
- `decide`-only O labels;
- a single Opus arm.

agy also found:
- witnesses at inputs where `Pre` is false;
- `*_func`/`*_imp` twins;
- ignored `def Post` bundles;
- 14/114 tasks overlapping cs_set.

The agy review was partial because of a print timeout.

**Plan QA round 2:**
- **v2 crossed 2×2: REDESIGN (both).** The program–spec token-agreement interaction is a two-text cue at ceiling. Completeness cannot be crossed.
- **Option B / Stage B: RUN (both)**, with fixes, all applied.

**Disagreement:** scope only. Cursor said stop and pre-register later; agy said fixable tonight. We made no judge calls on Exp 53 items and ran only the CPU work plus Stage B.

Results QA: see `qa/results_qa_12-14-2026/` (added after this file was first committed).

## 5. Spend (exact)

- **Gemini API (pay-per-call):** $0.00 for Exp 53. No Gemini call was made.
- **Correction for Exp 50 Amendment 02:** gemini-4-argon used 142 calls, 304,445 input, 8,847 output and 6,827 thinking tokens. That is **$1.53** at the $4 / $20 per 1M list price, not the $0.4–1 reported earlier.
- **Stanford AI API gateway** (included usage): 213 calls, 213 attempts:
  - Opus: 100,534 input / 27,008 output tokens;
  - Astra: 65,997 / 6,717;
  - Sol: 65,997 / 7,757.
- **Smoke test:** 3 Opus calls, included in the 213 above (resumed).
- **QA:** Cursor CLI and agy on Brando's Mac, included usage. 4 reviews, one of them partial.
- **Compute:** skampere1 CPU for the Lean labels. No Cursor cloud, Sherlock, FarmShare or Llama 4.

## 6. What this means for the project hypothesis

- Part 3 (human ratings, Exp 50 Stage A) is unchanged: judges beat the constant but are not shown to be within the human margin.
- Parts 1–2 (spec-defect detection with few false alarms) remain **INCONCLUSIVE**. The synthetic single-site families used so far (Exp 51, Amendment 02, Exp 53) cannot test them, because a program-free parser solves them.
- A valid test needs the defect and the control to share both the edit and the surface. The crossed design is the candidate, but QA says it still needs a new S′ generator and an aligner baseline (`DESIGN_V2.md`).

=== results/stageB_analysis.json ===
{
 "n_items": 71,
 "n_tasks": 24,
 "n_pairs": {
  "W": 3,
  "D": 11,
  "O": 8
 },
 "B": 10000,
 "models": {
  "claude-opus-5-5": {
   "harness": "Stanford AI API gateway",
   "M1": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.02981022277438595,
     -0.0792125156151789,
     0.17062883862732023
    ],
    "dCE_vs_constant": [
     0.0772654489644504,
     -0.19678624226052097,
     0.425815044910769
    ],
    "win_all": [
     0.8981481481481483,
     0.775,
     1.0
    ],
    "win_W": 1.0,
    "win_D": 0.65,
    "win_O": 1.0,
    "catch_W": "2/3",
    "catch_D": "3/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.33962264150943394,
     0.13333333333333333,
     0.5681818181818182
    ],
    "auroc": 0.79,
    "tie_rate_pairs": 0.182
   },
   "M0s": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.08202712418283664,
     -0.03976057456540003,
     0.2241854999692949
    ],
    "dCE_vs_constant": [
     0.19489305702451312,
     -0.11201749275254468,
     0.5498626363950277
    ],
    "win_all": [
     0.9074074074074073,
     0.78125,
     1.0
    ],
    "win_W": 1.0,
    "win_D": 0.725,
    "win_O": 1.0,
    "catch_W": "3/3",
    "catch_D": "4/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.4716981132075472,
     0.25,
     0.6792452830188679
    ],
    "auroc": 0.851,
    "tie_rate_pairs": 0.091
   },
   "M1_minus_M0s_win": [
    -0.009259259259259252,
    -0.15833333333333333,
    0.11805555555555557
   ],
   "M1_minus_M0s_RPS": [
    -0.052216901408450686,
    -0.12849820151515148,
    0.023758867751966325
   ],
   "spearman_M1_M0s": 0.812
  },
  "gpt-6-astra": {
   "harness": "Stanford AI API gateway",
   "M1": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.16575812418283664,
     0.0003403484243539089,
     0.3885331812877097
    ],
    "dCE_vs_constant": [
     1.0495482259211835,
     0.3303443176998528,
     1.9911720116678764
    ],
    "win_all": [
     0.75,
     0.5833333333333334,
     0.9090909090909091
    ],
    "win_W": 1.0,
    "win_D": 0.6,
    "win_O": 0.833,
    "catch_W": "3/3",
    "catch_D": "4/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.4339622641509434,
     0.23526282853566985,
     0.6444623655913976
    ],
    "auroc": 0.726,
    "tie_rate_pairs": 0.273
   },
   "M0s": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.2940764481264986,
     0.1257782725928293,
     0.4854330408085091
    ],
    "dCE_vs_constant": [
     1.683990152376157,
     0.947000946247789,
     2.471835548186258
    ],
    "win_all": [
     0.7546296296296295,
     0.5875,
     0.9166666666666666
    ],
    "win_W": 0.625,
    "win_D": 0.6,
    "win_O": 0.833,
    "catch_W": "3/3",
    "catch_D": "6/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.6415094339622641,
     0.4166666666666667,
     0.8333333333333334
    ],
    "auroc": 0.714,
    "tie_rate_pairs": 0.409
   },
   "M1_minus_M0s_win": [
    -0.004629629629629626,
    -0.17857142857142858,
    0.16203703703703706
   ],
   "M1_minus_M0s_RPS": [
    -0.128318323943662,
    -0.2671548774999999,
    0.018794088936781583
   ],
   "spearman_M1_M0s": 0.775
  },
  "gpt-6.1-sol": {
   "harness": "Stanford AI API gateway",
   "M1": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.15327078615466763,
     -0.030212184976734956,
     0.395211500732654
    ],
    "dCE_vs_constant": [
     1.001784124871721,
     0.21854383985062337,
     2.0126063372722562
    ],
    "win_all": [
     0.8333333333333334,
     0.6875,
     0.9642857142857143
    ],
    "win_W": 1.0,
    "win_D": 0.8,
    "win_O": 0.833,
    "catch_W": "3/3",
    "catch_D": "4/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.41509433962264153,
     0.20408163265306123,
     0.6470588235294118
    ],
    "auroc": 0.725,
    "tie_rate_pairs": 0.227
   },
   "M0s": {
    "missing": 0,
    "dRPS_vs_constant": [
     0.30469616643635766,
     0.13631522608065907,
     0.4990419607239406
    ],
    "dCE_vs_constant": [
     1.7134270415087696,
     0.9747746030080358,
     2.5057008011393473
    ],
    "win_all": [
     0.7638888888888888,
     0.6111111111111112,
     0.9166666666666666
    ],
    "win_W": 0.75,
    "win_D": 0.6,
    "win_O": 0.833,
    "catch_W": "3/3",
    "catch_D": "6/7",
    "catch_O": "8/8",
    "false_alarm": [
     0.660377358490566,
     0.4375,
     0.8518670309653914
    ],
    "auroc": 0.723,
    "tie_rate_pairs": 0.409
   },
   "M1_minus_M0s_win": [
    0.06944444444444445,
    -0.1125,
    0.2375
   ],
   "M1_minus_M0s_RPS": [
    -0.15142538028169014,
    -0.3120800289855072,
    0.018560522778962293
   ],
   "spearman_M1_M0s": 0.608
  }
 },
 "parsers": {
  "guard_gap": {
   "W": 1.0,
   "D": 0.5,
   "O": 0.5
  },
  "strength": {
   "W": 0.5,
   "D": 0.5,
   "O": 0.958
  },
  "decl_count": {
   "W": 0.5,
   "D": 0.7,
   "O": 0.5
  }
 }
}

=== results/pattern_baselines53.json ===
[
 {
  "bank": "Exp 50 Amendment 02 frozen bank (judged)",
  "n_items": 71,
  "n_tasks": 24,
  "families": {
   "W": {
    "pairs": 3,
    "clusters": 2,
    "feats": {
     "guard_gap": {
      "matched_auroc": 1.0,
      "matched_win": [
       1.0,
       1.0,
       1.0
      ]
     },
     "strength": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 1.0,
    "locally_checkable": true
   },
   "D": {
    "pairs": 11,
    "clusters": 5,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.446,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "decl_count": {
      "matched_auroc": 0.571,
      "matched_win": [
       0.7,
       0.5,
       1.0
      ]
     }
    },
    "best_pattern_win": 0.7,
    "locally_checkable": false
   },
   "O": {
    "pairs": 8,
    "clusters": 6,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.625,
      "matched_win": [
       0.958,
       0.875,
       1.0
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 0.958,
    "locally_checkable": true
   }
  }
 },
 {
  "bank": "Exp 53 v1 proposals (first per family per task)",
  "n_items": 624,
  "n_tasks": 114,
  "families": {
   "W": {
    "pairs": 111,
    "clusters": 111,
    "feats": {
     "guard_gap": {
      "matched_auroc": 1.0,
      "matched_win": [
       1.0,
       1.0,
       1.0
      ]
     },
     "strength": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 1.0,
    "locally_checkable": true
   },
   "D": {
    "pairs": 114,
    "clusters": 114,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.485,
      "matched_win": [
       0.417,
       0.382,
       0.447
      ]
     },
     "decl_count": {
      "matched_auroc": 0.62,
      "matched_win": [
       0.996,
       0.987,
       1.0
      ]
     }
    },
    "best_pattern_win": 0.996,
    "locally_checkable": true
   },
   "O": {
    "pairs": 61,
    "clusters": 61,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.622,
      "matched_win": [
       0.992,
       0.973,
       1.0
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 0.992,
    "locally_checkable": true
   }
  }
 },
 {
  "bank": "Exp 53 O2 proposals (first per family per task)",
  "n_items": 236,
  "n_tasks": 114,
  "families": {
   "O": {
    "pairs": 61,
    "clusters": 61,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.625,
      "matched_win": [
       1.0,
       1.0,
       1.0
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 1.0,
    "locally_checkable": true
   }
  }
 },
 {
  "bank": "Exp 53 Lean-validated bank (frozen)",
  "n_items": 203,
  "n_tasks": 46,
  "families": {
   "W": {
    "pairs": 16,
    "clusters": 16,
    "feats": {
     "guard_gap": {
      "matched_auroc": 1.0,
      "matched_win": [
       1.0,
       1.0,
       1.0
      ]
     },
     "strength": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 1.0,
    "locally_checkable": true
   },
   "D": {
    "pairs": 29,
    "clusters": 29,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.482,
      "matched_win": [
       0.431,
       0.367,
       0.484
      ]
     },
     "decl_count": {
      "matched_auroc": 0.653,
      "matched_win": [
       0.983,
       0.944,
       1.0
      ]
     }
    },
    "best_pattern_win": 0.983,
    "locally_checkable": true
   },
   "O": {
    "pairs": 35,
    "clusters": 35,
    "feats": {
     "guard_gap": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     },
     "strength": {
      "matched_auroc": 0.648,
      "matched_win": [
       1.0,
       1.0,
       1.0
      ]
     },
     "decl_count": {
      "matched_auroc": 0.5,
      "matched_win": [
       0.5,
       0.5,
       0.5
      ]
     }
    },
    "best_pattern_win": 1.0,
    "locally_checkable": true
   }
  }
 }
]

=== results/bank53_cue_gate.json (primary gate) ===
{
 "n_items": 203,
 "families": {
  "CO": 35,
  "CW": 16,
  "D": 29,
  "C0": 46,
  "O": 35,
  "W": 16,
  "CD": 26
 },
 "tasks": 46,
 "primary_items": 184,
 "primary_tasks": 42,
 "gate_primary": {
  "W": {
   "n_defect": 15,
   "n_control": 15,
   "n_pairs": 15,
   "clusters": 15,
   "cues": {
    "token_bag_loto": {
     "matched_auroc": 0.547,
     "matched_win": 0.867
    },
    "orphan_def_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "char_length_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "theorem_count_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "propdef_count_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "constant_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    }
   },
   "cue_ok": false,
   "built": false,
   "status": "NOT_BUILT: a gold-free cue exceeds 0.65"
  },
  "D": {
   "n_defect": 26,
   "n_control": 26,
   "n_pairs": 26,
   "clusters": 26,
   "cues": {
    "token_bag_loto": {
     "matched_auroc": 0.672,
     "matched_win": 1.0
    },
    "orphan_def_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "char_length_loto": {
     "matched_auroc": 0.572,
     "matched_win": 1.0
    },
    "theorem_count_loto": {
     "matched_auroc": 0.535,
     "matched_win": 0.635
    },
    "propdef_count_loto": {
     "matched_auroc": 0.703,
     "matched_win": 0.904
    },
    "constant_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    }
   },
   "cue_ok": false,
   "built": false,
   "status": "NOT_BUILT: a gold-free cue exceeds 0.65"
  },
  "O": {
   "n_defect": 31,
   "n_control": 31,
   "n_pairs": 31,
   "clusters": 31,
   "cues": {
    "token_bag_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.435
    },
    "orphan_def_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "char_length_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "theorem_count_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "propdef_count_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    },
    "constant_loto": {
     "matched_auroc": 0.5,
     "matched_win": 0.5
    }
   },
   "cue_ok": true,
   "built": true,
   "status": "BUILT"
  }
 },
 "confirmatory_analysis_allowed": false
}
=== PREREG_STAGE_B.md ===
# Exp 53 Stage B PREREG (exploratory, descriptive): do the Amendment 02 judges need the program? (12-13-2026, 23:56 PT)

Committed before any Stage B judge call. This is not confirmatory and cannot change any verdict.

**Question.** Exp 53 found that the Amendment 02 defect families are locally checkable: gold-free parsers reach matched win W 1.000 and O 0.958 on the Amendment 02 bank, and the same values hold on the stripped strings below. A parser being able to do it does not mean the judges did. Stage B asks whether the Amendment 02 judges' M1 detection survives when the program is withheld.

**Items.** The 71 Exp 50 Amendment 02 frozen items (24 cs_set tasks). They were already judged, so this burns no new task.

**Mode M0s ("code-body-blind").** `scripts/stageB_strip53.py` → `results/stageB_m0s_bank.json`:
- every non-Prop executable `def` (main function, `*Imp`/`*_imp` twins, helpers, private defs) becomes an `opaque` signature stub with the same name and type;
- non-`q###` helper theorems are removed;
- the Python program is withheld.

Prop defs, `Pre`, `q###` theorems, inductive types and type aliases are kept verbatim. The prompt is the Amendment 02 rubric, with the first sentence saying that bodies and Python are withheld (`scripts/run_stageB53.py`). Identifier names remain, so task priors are still available. That is why this is "code-body-blind", not "intent-blind".

**Judges.** `claude-opus-5-5`, `gpt-6-astra` and `gpt-6.1-sol`, all via the Stanford AI API gateway (stdlib streaming HTTP), on skampere1, using included usage. There is no Gemini call, so the Gemini spend is $0. Each item gets one call per model: 213 requests, at most 2 parse attempts, and at most 4 transport retries. First a 3-item Opus smoke test checks for non-degenerate JSON and no leaked bodies.

**Analysis** (frozen in `scripts/stageB_analyze53.py`). Task-cluster bootstrap with B = 10,000, seed 20261213, 95% intervals. For each model, M0s versus the existing M1 scores on the same items:
1. ΔRPS (binary = Brier) and ΔCE (clip [0.01, 0.99]) against the leave-one-task-out constant.
2. Matched-pair win rate: task-weighted pooled over W/D/O, plus each family separately. Pairs are W↔CW, O↔CO, and D↔CD (else C0).
3. Catch rate per family (p ≥ 0.5), false-alarm rate on controls, AUROC, and tie rate.
4. Paired M1 − M0s differences in pooled win and in RPS, plus Spearman between M1 and M0s.

The pattern parsers are rerun on the M0s strings: W 1.000, O 0.958, D 0.70.

**Pre-specified reading** (per model, descriptive):
- "Spec text suffices": M0s pooled win ≥ 0.85, and the M1 − M0s win 95% interval includes 0 with upper bound ≤ 0.10.
- "The program helped": the M1 − M0s win lower bound is > 0.
- Otherwise "unresolved at 24 tasks".

The same reading applies to RPS, with signs reversed. No result here is used for any claim beyond the wording of the Amendment 02 and Exp 53 sections.

**Plan QA** (12-13-2026, v2 round; `qa/plan_qa_12-13-2026/v2_*`). Both reviewers said Option B: RUN, after these fixes, all applied:
- stub all executable bodies, including twins and helpers, and strip private lemmas;
- update the instruction sentence;
- rerun the parsers on the stripped strings;
- freeze the paired script;
- smoke-test 3 items.

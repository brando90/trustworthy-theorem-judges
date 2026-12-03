#!/usr/bin/env python3
"""Build and verify the dated Wave-2 disjoint T/A/H roster plan (Experiment 39, Gates G1 and G3).

CPU only. No model, API, prover or network call. No sealed/ directory is read.
No rater is contacted and no human name is written: rater slots are roster codes only.

Inputs (all already in Git):
  - Experiment 29 artifacts table (the 175 DEV_HISTORY_445 artifacts, 50 tasks).
  - Experiment 34 Wave-2 power receipt (G3 source of truth).
  - Experiment 23 VB256 task list (256 of the 896 veribench@1.3 tasks, SHA-256 pinned).
  - Experiment 02 prospective T/A/H amendment (SHA-256 recorded).

Outputs (inside experiment 39):
  - results/wave2_disjoint_roster_plan_12-01-2026.json   machine-readable roster plan
  - WAVE2_DISJOINT_ROSTER_PLAN_12-01-2026.md               human-readable roster plan
  - results/g1_g3_verification_12-01-2026.json             gate receipts

    python3 scripts/build_and_verify_wave2_lock.py            # build, then verify
    python3 scripts/build_and_verify_wave2_lock.py --verify-only
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
import platform
import random
import re
import socket
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parents[1]
DATE = "12-01-2026"  # PREREG / roster date (file names)
RUN_DATE = "12-02-2026"  # date this script was run and verified

AMENDMENT = ROOT / "experiments/02_design_a_judge_that_predicts_human_ratings_0_to_5_start_06Nov2026/PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md"
ARTIFACTS = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/data_11-27-2026/artifacts_11-27-2026.csv"
POWER = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/wave2_power_11-29-2026.json"
VB256 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256_all_splits.json"

PLAN_JSON = EXP / f"results/wave2_disjoint_roster_plan_{DATE}.json"
PLAN_MD = EXP / f"WAVE2_DISJOINT_ROSTER_PLAN_{DATE}.md"
VERIFY_JSON = EXP / f"results/g1_g3_verification_{DATE}.json"

PINNED_SHA256 = {
    "artifacts_11-27-2026.csv": "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    "vb256_all_splits.json": "b2e32dddc306088610152a186fee88c88828f85f2a4ad97215ee64dce80eda21",
}
AMENDMENT_BYTES = 14452

ASSIGNMENT_SEED = 20261201
SIZES = {"T_test": 51, "T_train": 30, "T_val": 15}

# ---------------------------------------------------------------------------
# DEV_HISTORY_445: exact lists from Amendment section 1.1 (cross-checked against the CSV).
DEV_OLD = [
    "0_bisect_right", "0_unsafeCopy_safe", "13_MyUppercase", "18_MyFibonacci", "1_MyAdd",
    "1_bisect_left", "1_unsafeMultiply_safe", "2_heappush", "33_MyMinimum", "3_heappop",
    "43_replace_spaces", "4_json_decoder", "4_unsafeCounter_safe", "5_unsafeFormatString_safe",
    "9_pathTraversal_safe", "binary_search", "bubble_sort", "humaneval_13__gcd",
    "humaneval_31_is_prime", "humaneval_3_below_zero", "humaneval_47_median",
    "humaneval_8_sum_product", "insertion_sort", "merge_sort", "selection_sort",
]
DEV_NEW = [
    "task_01_heap_sort", "task_02_edit_distance", "task_03_application_entitlements",
    "task_04_integer_string_sequence", "task_05_factorial", "task_06_counting_sort",
    "task_07_transport_layer_security_downgrade", "task_08_base32_encoding",
    "task_09_sum_of_digits", "task_10_lower_median", "task_11_html_escaping",
    "task_12_mean_absolute_deviation", "task_13_primality_testing",
    "task_14_statistical_quantiles", "task_15_prime_fibonacci_search",
    "task_16_certificate_hostname", "task_17_heapsort_algorithm", "task_18_topological_sorting",
    "task_19_string_prefixes", "task_20_integer_exponentiation", "task_21_tor_hidden_service",
    "task_22_shell_quoting", "task_23_duplicate_characters",
    "task_24_trusted_platform_module_hash_safe", "task_25_maximum_list_element",
]

# The 8 grouped families of Amendment section 1.1 (members verbatim) and the
# conservative name stems used to exclude packet-equivalent VeriBench tasks.
# Stems are matched as substrings of a letters-only, lower-case task name.
# Over-exclusion only shrinks the eligible pool; it never creates leakage.
DEV_GROUPS = {
    "bisect": {
        "members": ["0_bisect_right", "1_bisect_left"],
        "stems": ["bisect"],
    },
    "heap_heapsort": {
        "members": ["2_heappush", "3_heappop", "task_01_heap_sort", "task_17_heapsort_algorithm"],
        "stems": ["heap"],
    },
    "comparison_and_counting_sorts": {
        "members": ["bubble_sort", "insertion_sort", "merge_sort", "selection_sort", "task_06_counting_sort"],
        "stems": ["sort"],
    },
    "safe_unsafe_and_security_adjacent": {
        "members": [
            "0_unsafeCopy_safe", "1_unsafeMultiply_safe", "4_unsafeCounter_safe",
            "5_unsafeFormatString_safe", "9_pathTraversal_safe",
            "task_24_trusted_platform_module_hash_safe",
            "task_07_transport_layer_security_downgrade", "task_16_certificate_hostname",
            "task_21_tor_hidden_service", "task_22_shell_quoting",
        ],
        "stems": [
            "unsafecopy", "unsafemultiply", "unsafecounter", "formatstring", "pathtraversal",
            "trustedplatform", "tpmhash", "downgrade", "hostname", "hiddenservice", "torcircuit",
            "shellquot", "shlex",
        ],
    },
    "fibonacci": {
        "members": ["18_MyFibonacci", "task_15_prime_fibonacci_search"],
        "stems": ["fib"],
    },
    "median_quantiles": {
        "members": ["humaneval_47_median", "task_10_lower_median", "task_14_statistical_quantiles"],
        "stems": ["median", "quantile"],
    },
    "primality": {
        "members": ["humaneval_31_is_prime", "task_13_primality_testing"],
        "stems": ["prime", "primality"],
    },
    "string_text_transforms": {
        "members": [
            "13_MyUppercase", "43_replace_spaces", "task_11_html_escaping",
            "task_19_string_prefixes", "task_23_duplicate_characters",
        ],
        "stems": [
            "uppercase", "flipcase", "replacespace", "removespace", "htmlescap", "prefix",
            "duplicate",
        ],
    },
}

# Remaining 22 DEV tasks are not in a group; their own conservative stems.
SINGLETON_STEMS = {
    "1_MyAdd": ["myadd"],
    "33_MyMinimum": ["minimum"],
    "4_json_decoder": ["jsondecod"],
    "binary_search": ["binarysearch"],
    "humaneval_13__gcd": ["gcd"],
    "humaneval_3_below_zero": ["belowzero"],
    "humaneval_8_sum_product": ["sumproduct"],
    "task_02_edit_distance": ["editdistance", "levenshtein"],
    "task_03_application_entitlements": ["entitlement"],
    "task_04_integer_string_sequence": ["stringsequence"],
    "task_05_factorial": ["factorial"],
    "task_08_base32_encoding": ["base32"],
    "task_09_sum_of_digits": ["sumofdigits", "digitsum"],
    "task_12_mean_absolute_deviation": ["absolutedeviation"],
    "task_18_topological_sorting": ["topologic"],
    "task_20_integer_exponentiation": ["exponentiation"],
    "task_25_maximum_list_element": ["maximumlist", "listmax", "maxelement"],
}

EXPOSED_SOLVER_TAGS = ["agent0", "agent1", "agent2", "native-heavy-11-11-2026"]

# Amendment section 1.3, roster IDs only (no display names anywhere in this repository output).
EXCLUDED_ROSTER_LISTED = (
    ["A1"] + [f"T{i:02d}" for i in range(1, 31)] + ["V01", "V02", "V04"] + ["T10", "T19", "T23"]
)

# Prospective solver systems: the four frontier vendor harnesses named in Amendment section 2.2,
# planned as in the Experiment 09 native packet. Run IDs below are NEW and reserved, not generated.
SOLVER_SYSTEMS = [
    {"system": "codex_gpt_6_astra", "harness": "Codex CLI", "model": "gpt-6-astra", "planned_effort": "xhigh"},
    {"system": "claude_code_fable_5_1", "harness": "Claude Code", "model": "claude-fable-5-1", "planned_effort": "max"},
    {"system": "grok_cli_grok_4_7", "harness": "Grok CLI", "model": "grok-4.7", "planned_effort": "xhigh"},
    {"system": "antigravity_gemini_4_argon", "harness": "Antigravity CLI", "model": "gemini-4-argon", "planned_effort": "high"},
]
H_SLOTS = {
    "H_train": [f"W2_H{i:02d}" for i in range(1, 7)],
    "H_val": [f"W2_H{i:02d}" for i in range(7, 13)],
    "H_test": [f"W2_H{i:02d}" for i in range(13, 19)],
}
SPLITS = ("train", "val", "test")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def letters(s: str) -> str:
    return re.sub(r"[^a-z]", "", s.lower())


def core_name(task_id: str) -> str:
    """Letters-only core: drop split prefix, numeric prefixes, 'my', and safe/vulnerable/real suffixes."""
    last = task_id.split("__")[-1].lower()
    last = re.sub(r"^task_\d+_", "", last)
    last = re.sub(r"^humaneval_\d+_", "", last)
    last = re.sub(r"^\d+_", "", last)
    last = re.sub(r"^my_?", "", last)
    last = re.sub(r"_(safe|vulnerable|real)$", "", last)
    out = letters(last)
    out = re.sub(r"^my", "", out)
    return out


def all_stems() -> list[tuple[str, str]]:
    out = []
    for g, spec in DEV_GROUPS.items():
        out += [(s, f"group:{g}") for s in spec["stems"]]
    for t, stems in SINGLETON_STEMS.items():
        out += [(s, f"singleton:{t}") for s in stems]
    return out


def exclusion_reason(task_id: str, dev_cores: dict[str, str]) -> str | None:
    core = core_name(task_id)
    if task_id in dev_cores.values() or task_id in DEV_OLD + DEV_NEW:
        return "exact_dev_task_id"
    if core in dev_cores:
        return f"same_core_name_as_dev:{dev_cores[core]}"
    full = letters(task_id.split("__", 1)[-1])
    for stem, why in all_stems():
        if stem in core or stem in full:
            return f"stem:{stem}:{why}"
    return None


def family_key_links(task: dict) -> list[str]:
    """Keys whose equality forces two VeriBench tasks into one family group."""
    tid = task["task_id"]
    keys = [f"core:{core_name(tid)}"]
    m = re.search(r"humaneval_(\d+)_", tid)
    if m:
        keys.append(f"humaneval_problem:{m.group(1)}")
    return keys


def group_tasks(tasks: list[dict]) -> list[dict]:
    parent = {t["task_id"]: t["task_id"] for t in tasks}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    first = {}
    for t in tasks:
        for k in family_key_links(t):
            if k in first:
                a, b = find(first[k]), find(t["task_id"])
                if a != b:
                    parent[max(a, b)] = min(a, b)
            else:
                first[k] = t["task_id"]
    groups: dict[str, list[dict]] = {}
    for t in tasks:
        groups.setdefault(find(t["task_id"]), []).append(t)
    out = []
    for root, members in groups.items():
        members = sorted(members, key=lambda x: x["task_id"])
        splits = sorted({m["split"] for m in members})
        out.append({
            "family_group_id": "W2FAM__" + core_name(members[0]["task_id"]),
            "stratum_split": members[0]["split"] if len(splits) == 1 else "mixed:" + "+".join(splits),
            "member_task_ids": [m["task_id"] for m in members],
            "representative_task_id": members[0]["task_id"],
        })
    out.sort(key=lambda g: g["family_group_id"])
    ids = [g["family_group_id"] for g in out]
    if len(ids) != len(set(ids)):
        raise RuntimeError("family group id collision")
    return out


def largest_remainder(total: int, weights: dict[str, int], caps: dict[str, int]) -> dict[str, int]:
    keys = sorted(weights)
    wsum = sum(weights.values())
    raw = {k: total * weights[k] / wsum for k in keys}
    alloc = {k: min(int(raw[k]), caps[k]) for k in keys}
    order = sorted(keys, key=lambda k: (-(raw[k] - int(raw[k])), k))
    while sum(alloc.values()) < total:
        progressed = False
        for k in order:
            if sum(alloc.values()) >= total:
                break
            if alloc[k] < caps[k]:
                alloc[k] += 1
                progressed = True
        if not progressed:
            raise RuntimeError("not enough eligible family groups for the requested slots")
    return alloc


def load_dev():
    with ARTIFACTS.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    items = [r["item"] for r in rows]
    tasks = sorted({r["task"] for r in rows})
    if len(items) != 175 or len(set(items)) != 175:
        raise RuntimeError(f"expected 175 unique artifacts, got {len(set(items))}")
    if set(tasks) != set(DEV_OLD + DEV_NEW) or len(tasks) != 50:
        raise RuntimeError("artifact task set does not equal the Amendment section 1.1 list")
    grouped = {m for g in DEV_GROUPS.values() for m in g["members"]}
    if not grouped <= set(tasks) or (grouped | set(SINGLETON_STEMS)) != set(tasks):
        raise RuntimeError("grouped + singleton DEV lists do not partition the 50 tasks")
    return items, tasks


def build() -> dict:
    sha = {
        "amendment": sha256(AMENDMENT),
        "artifacts_11-27-2026.csv": sha256(ARTIFACTS),
        "vb256_all_splits.json": sha256(VB256),
        "wave2_power_11-29-2026.json": sha256(POWER),
    }
    for name, want in PINNED_SHA256.items():
        if sha[name] != want:
            raise RuntimeError(f"SHA-256 mismatch for {name}: {sha[name]} != {want}")
    if AMENDMENT.stat().st_size != AMENDMENT_BYTES:
        raise RuntimeError(f"amendment is {AMENDMENT.stat().st_size} bytes, expected {AMENDMENT_BYTES}")
    items, dev_tasks = load_dev()
    dev_cores = {core_name(t): t for t in dev_tasks}

    vb = json.loads(VB256.read_text())
    frame = [{"task_id": t["task_id"], "split": t["split"]} for t in vb["tasks"]]
    if len(frame) != 256 or vb.get("population_n") != 896:
        raise RuntimeError("VB256 frame is not 256 of 896 tasks")
    excluded, eligible = [], []
    for t in sorted(frame, key=lambda x: x["task_id"]):
        why = exclusion_reason(t["task_id"], dev_cores)
        (excluded if why else eligible).append({**t, **({"reason": why} if why else {})})
    groups = group_tasks(eligible)

    # Judge-independent, rating-independent stratified draw: shuffle family groups inside each
    # VeriBench split with one seeded RNG, allocate each Wave-2 split proportionally to the
    # number of eligible groups per stratum (largest remainder), test first, then train, then val.
    rng = random.Random(ASSIGNMENT_SEED)
    by_stratum: dict[str, list[dict]] = {}
    for g in groups:
        by_stratum.setdefault(g["stratum_split"], []).append(g)
    for s in sorted(by_stratum):
        rng.shuffle(by_stratum[s])
    remaining = {s: len(v) for s, v in by_stratum.items()}
    cursor = {s: 0 for s in by_stratum}
    weights = {s: len(v) for s, v in by_stratum.items()}
    t_sets = {}
    allocation = {}
    for split_name in ("T_test", "T_train", "T_val"):
        alloc = largest_remainder(SIZES[split_name], weights, remaining)
        allocation[split_name] = alloc
        chosen = []
        for s in sorted(alloc):
            take = by_stratum[s][cursor[s]: cursor[s] + alloc[s]]
            cursor[s] += alloc[s]
            remaining[s] -= alloc[s]
            for i, g in enumerate(take):
                chosen.append({**g})
        chosen.sort(key=lambda g: g["family_group_id"])
        for i, g in enumerate(chosen, 1):
            g["slot_id"] = f"W2_{split_name}_{i:02d}"
        t_sets[split_name] = chosen
    unassigned = [g for s in sorted(by_stratum) for g in by_stratum[s][cursor[s]:]]

    a_sets = {}
    for split in SPLITS:
        pins = []
        for i, sysd in enumerate(SOLVER_SYSTEMS, 1):
            pins.append({
                "slot_id": f"W2_A_{split}_{i:02d}",
                "run_id": f"w2-{split}-{sysd['system'].replace('_', '-')}-r01",
                **sysd,
                "generation_status": "RESERVED_NOT_GENERATED",
                "pin_fields_to_fill_at_generation": [
                    "harness_version", "model_version_string", "docker_image_sha256",
                    "prompt_version_sha256", "input_manifest_sha256", "wall_clock_limit_s",
                ],
            })
        a_sets[f"A_{split}"] = pins

    plan = {
        "experiment_id": 39,
        "date": DATE,
        "as_of_run_date": RUN_DATE,
        "title": "Wave-2 disjoint T/A/H follow-on roster plan (Amendment section 4)",
        "status": "PROPOSED_DEFAULT_PENDING_BRANDO_EXP15_SIGNOFF",
        "wave2_open": False,
        "binding_rule": (
            "This plan becomes the frozen Wave-2 roster only after Brando signs off on m. If he selects a "
            "different m, the same rule is re-run with the same seed and the new sizes, and the new file is "
            "dated. After any Wave-2 test rating is opened the roster may not be revised."
        ),
        "inputs_sha256": sha,
        "sample_size_options": {
            "source": "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026/results/wave2_power_11-29-2026.json",
            "exp30_extrapolation_floor_m": 23,
            "exp30_80pct_power_two_sided_5pct_for_0.0351_effect_m": 51,
            "exp15_middle_80pct_power_counts_for_gaps_0.0242_0.0123_0.0056": [13, 49, 234],
            "exp15_halfwidth_0.01_middle_low_high": [37, 3, 155],
            "default_recommendation": {
                "m_T_test": 51, "T_train": 30, "T_val": 15,
                "accepted_row": "Experiment 30 point effect 0.0351 at 80% power, two-sided 5%, task SD 0.0894 implied by the 20-task interval",
                "why": (
                    "m=23 holds the point estimate fixed and is a floor, not 80% power. m=51 is the smallest "
                    "listed size powered for the constant-bar contrast that the sealed test must clear. "
                    "Detecting a small increment over candidate-fsc-v1 needs the Experiment 15 rows (49 to 234 or more); "
                    "Brando decides whether that contrast is primary."
                ),
                "signoff_required_from": "Brando Miranda (Experiment 15 sizing)",
            },
        },
        "task_universe": {
            "benchmark": "veribench@1.3",
            "population_n": 896,
            "local_frame": "VB256 stratified random subset (Experiment 23 expt_v2_vb256/inputs/vb256_all_splits.json; selection used only split, IndustrySet domain and Python AST size, no scores)",
            "local_frame_n": 256,
            "frame_limitation": "The full 896-task catalog is not pinned locally; only the VB256 frame is used. Slots are drawn from it.",
            "excluded_n": len(excluded),
            "eligible_task_n": len(eligible),
            "eligible_family_group_n": len(groups),
            "excluded_tasks": excluded,
            "assignment_rule": {
                "seed": ASSIGNMENT_SEED,
                "rng": "python random.Random",
                "uses_judge_scores": False,
                "uses_human_ratings": False,
                "procedure": "family groups (union of equal core name and equal HumanEval problem number) shuffled within each VeriBench split; each Wave-2 split allocated proportionally to eligible groups per stratum by largest remainder; order test, train, val",
                "allocation_by_stratum": allocation,
            },
        },
        "dev_history_445": {
            "tasks": dev_tasks,
            "n_tasks": len(dev_tasks),
            "n_artifacts": len(items),
            "grouped_families": {g: v["members"] for g, v in DEV_GROUPS.items()},
            "n_grouped_families": len(DEV_GROUPS),
            "grouped_family_stems": {g: v["stems"] for g, v in DEV_GROUPS.items()},
            "singleton_task_stems": SINGLETON_STEMS,
            "exposed_solver_tags": EXPOSED_SOLVER_TAGS,
        },
        "T": t_sets,
        "T_unassigned_reserve": unassigned,
        "A": a_sets,
        "A_note": (
            "Identity = harness + model + generation run ID. The same vendor system appears in each split under a "
            "different reserved run ID, so no artifact or run leaks across splits; inference stays conditional on "
            "these four named frontier systems (Amendment section 2.2), not a random sample of future agents."
        ),
        "H": H_SLOTS,
        "H_note": (
            "Prospective roster codes only. No human is assigned, named or contacted (N5 Part B, not before 12-11-2026). "
            "The Experiment 09 collection owner maps recruited raters to these codes privately and must write the "
            "population claim (who these raters are a sample of) before dispatch."
        ),
        "excluded_roster_ids_listed": EXCLUDED_ROSTER_LISTED,
        "excluded_roster_ids_unique": sorted(set(EXCLUDED_ROSTER_LISTED)),
    }
    return plan


def nine_sets(plan: dict) -> dict[str, set[str]]:
    out = {}
    for k in ("T_train", "T_val", "T_test"):
        ids = set()
        for g in plan["T"][k]:
            ids.add(g["family_group_id"])
            ids.update(g["member_task_ids"])
        out[k] = ids
    for k in ("A_train", "A_val", "A_test"):
        ids = set()
        for p in plan["A"][k]:
            ids.add(p["slot_id"])
            ids.add(p["run_id"])
        out[k] = ids
    for k in ("H_train", "H_val", "H_test"):
        out[k] = set(plan["H"][k])
    return out


def verify_g1(plan: dict, dev_tasks: list[str], artifact_ids: list[str]) -> dict:
    sets = nine_sets(plan)
    pair = {}
    for a, b in itertools.combinations(sorted(sets), 2):
        pair[f"{a}&{b}"] = sorted(sets[a] & sets[b])
    pair_viol = sum(len(v) for v in pair.values())

    dev_cores = {core_name(t): t for t in dev_tasks}
    t_ids = sorted(set().union(*(sets[k] for k in ("T_train", "T_val", "T_test"))))
    t_tasks = [t for k in ("T_train", "T_val", "T_test") for g in plan["T"][k] for t in g["member_task_ids"]]
    dev_exact = sorted(set(t_ids) & set(dev_tasks))
    dev_core_hits = sorted(t for t in t_tasks if core_name(t) in dev_cores)
    stem_hits = sorted({f"{t}:{s}" for t in t_tasks for s, _ in all_stems()
                        if s in core_name(t) or s in letters(t.split("__", 1)[-1])})
    # group integrity: no family group or member task appears in two T splits
    member_split = {}
    group_leaks = []
    for k in ("T_train", "T_val", "T_test"):
        for g in plan["T"][k]:
            for t in g["member_task_ids"]:
                if t in member_split and member_split[t] != k:
                    group_leaks.append(t)
                member_split[t] = k
    # re-derive groups on the assigned tasks: every derived group must sit in one split
    regroup = group_tasks([{"task_id": t, "split": "x"} for t in member_split])
    for g in regroup:
        if len({member_split[t] for t in g["member_task_ids"]}) > 1:
            group_leaks.append(g["family_group_id"])
    all_ids = set().union(*sets.values())
    art_exact = sorted(all_ids & set(artifact_ids))
    lower_ids = {x.lower() for x in all_ids}
    solver_tag_hits = sorted({x for x in lower_ids for tag in EXPOSED_SOLVER_TAGS if tag in x}
                             | {x for x in lower_ids if re.search(r"item0\d\d|item100", x)})
    art_task_hits = sorted({a.split("__")[0] for a in artifact_ids} & all_ids)
    excluded = set(plan["excluded_roster_ids_unique"])
    roster_hits = sorted(all_ids & excluded)
    h_all = set().union(*(sets[k] for k in ("H_train", "H_val", "H_test")))
    h_pattern_bad = sorted(h for h in h_all if not re.fullmatch(r"W2_H\d\d", h))

    sizes = {k: len(plan["T"][k]) for k in ("T_train", "T_val", "T_test")}
    checks = {
        "pairwise_overlap_among_9_sets_violations": pair_viol,
        "n_pairs_checked": len(pair),
        "dev_exact_task_id_overlap": dev_exact,
        "dev_core_name_overlap": dev_core_hits,
        "dev_grouped_or_singleton_stem_overlap": stem_hits,
        "family_group_split_leaks": sorted(set(group_leaks)),
        "artifact_id_overlap_175": art_exact,
        "artifact_task_part_overlap": art_task_hits,
        "exposed_solver_tag_overlap": solver_tag_hits,
        "excluded_roster_id_overlap": roster_hits,
        "h_slot_code_pattern_violations": h_pattern_bad,
        "T_sizes": sizes,
        "T_sizes_match_default": sizes == SIZES,
        "A_sizes": {k: len(plan["A"][k]) for k in plan["A"]},
        "H_sizes": {k: len(v) for k, v in plan["H"].items()},
        "denominators": {
            "dev_tasks_checked": f"{len(set(dev_tasks))}/50",
            "dev_grouped_families_checked": f"{len(DEV_GROUPS)}/8",
            "artifact_ids_checked": f"{len(set(artifact_ids))}/175",
            "excluded_roster_entries_listed": len(plan["excluded_roster_ids_listed"]),
            "excluded_roster_ids_unique_checked": len(excluded),
        },
    }
    violations = (
        pair_viol + len(dev_exact) + len(dev_core_hits) + len(stem_hits) + len(set(group_leaks))
        + len(art_exact) + len(art_task_hits) + len(solver_tag_hits) + len(roster_hits) + len(h_pattern_bad)
        + (0 if checks["T_sizes_match_default"] else 1)
    )
    checks["total_violations"] = violations
    checks["G1_pass"] = violations == 0
    return checks


def verify_g3(plan: dict) -> dict:
    pw = json.loads(POWER.read_text())
    e30, e15 = pw["experiment_30_extrapolation"], pw["experiment_15_sizing"]
    opt = plan["sample_size_options"]
    rows = {
        "floor_m_23": (e30["crossing_task_count"], opt["exp30_extrapolation_floor_m"]),
        "power80_m_51": (e30["power_80_for_this_point_effect"], opt["exp30_80pct_power_two_sided_5pct_for_0.0351_effect_m"]),
        "exp15_middle_13_49_234": (e15["middle_80_percent_power_counts"], opt["exp15_middle_80pct_power_counts_for_gaps_0.0242_0.0123_0.0056"]),
        "exp15_halfwidth_37_3_155": (e15["halfwidth_0.01_middle_low_high"], opt["exp15_halfwidth_0.01_middle_low_high"]),
        "default_m_equals_power80": (e30["power_80_for_this_point_effect"], opt["default_recommendation"]["m_T_test"]),
        "effect_0.0351": (round(abs(e30["paired_rps_point"]), 4), 0.0351),
        "realized_T_test_size": (opt["default_recommendation"]["m_T_test"], len(plan["T"]["T_test"])),
    }
    out = {k: {"power_json": a, "roster_plan": b, "match": a == b} for k, (a, b) in rows.items()}
    out["G3_pass"] = all(v["match"] for v in out.values() if isinstance(v, dict))
    return out


def render_md(plan: dict, g1: dict, g3: dict) -> str:
    tu = plan["task_universe"]
    L = [
        f"# Wave-2 disjoint T/A/H follow-on roster plan ({DATE})",
        "",
        f"**Doc link:** `experiments/39_lock_wave2_disjoint_roster_plan_and_production_candidate_sha256_start_01Dec2026/WAVE2_DISJOINT_ROSTER_PLAN_{DATE}.md`",
        "",
        f"**Dated:** {DATE} (pre-registered roster date). **As of:** {RUN_DATE}, America/Los_Angeles (generated by `scripts/build_and_verify_wave2_lock.py`; machine-readable copy `results/wave2_disjoint_roster_plan_{DATE}.json`).",
        "",
        "**TLDR:** This is the follow-on roster required by Amendment section 4 of `PROSPECTIVE_T_A_H_SPLIT_AND_DATA_USE_AMENDMENT_11-29-2026.md`. "
        f"Default recommendation: `m = |T_test| = 51`, `T_train = 30`, `T_val = 15` family-group slots drawn from the `veribench@1.3` VB256 frame after excluding all `50` `DEV_HISTORY_445` tasks and their `8` grouped families; four reserved new frontier run IDs per solver split; rater slot codes `W2_H01`..`W2_H18`. "
        f"Gate G1 (disjointness) **{'PASS' if g1['G1_pass'] else 'FAIL'}** with `{g1['total_violations']}` violations; Gate G3 (power consistency) **{'PASS' if g3['G3_pass'] else 'FAIL'}**. "
        "Status: **proposed default pending Brando's Experiment 15 sign-off; Wave-2 is not open.**",
        "",
        "## 1. Sealed-test size `m` (Amendment section 4 item 1)",
        "",
        "| Option (Experiment 34 `wave2_power_11-29-2026.json`) | Task families | What it answers |",
        "| --- | ---: | --- |",
        "| Experiment 30 extrapolation crossing | 23 | Point estimate held fixed; upper 95% end shrinks as `1/sqrt(m)`. A floor, not 80% power. |",
        "| 80% power, two-sided 5%, Experiment 30 effect `0.0351`, task SD `0.0894` | **51 (default)** | Powered for the constant-bar contrast the sealed test must clear. |",
        "| Experiment 15 middle-case 80% power, gaps `0.0242 / 0.0123 / 0.0056` | 13 / 49 / 234 | CE-versus-Pearson (method 2 vs 4) increments, a different contrast. |",
        "| Experiment 15 `±0.01` RPS half-width, middle [low–high] | 37 [3–155] | Precision target, not a test. |",
        "",
        plan["sample_size_options"]["default_recommendation"]["why"],
        "",
        "Sign-off required: Brando Miranda (Experiment 15 sizing). " + plan["binding_rule"],
        "",
        "## 2. Task families (`T`, Amendment section 4 item 2)",
        "",
        f"- Universe: `veribench@1.3` ({tu['population_n']} tasks). Local frame: VB256 ({tu['local_frame_n']} tasks, SHA-256 `{plan['inputs_sha256']['vb256_all_splits.json']}`). {tu['frame_limitation']}",
        f"- Excluded from the frame: `{tu['excluded_n']}` tasks (exact `DEV_HISTORY_445` ID, same core name, or a conservative grouped-family/singleton stem; every reason is listed in the JSON). Eligible: `{tu['eligible_task_n']}` tasks in `{tu['eligible_family_group_n']}` family groups.",
        "- Grouping: tasks with the same core name (for example a safe/vulnerable pair or a real/synthetic pair) or the same HumanEval problem number form one group; a group is assigned to one split only.",
        f"- Draw: seed `{ASSIGNMENT_SEED}`, shuffle within each VeriBench split, proportional largest-remainder allocation, order test, train, val. No judge score and no human rating is read.",
        "",
        "| Wave-2 split | Slots | Allocation by VeriBench split |",
        "| --- | ---: | --- |",
    ]
    for k in ("T_test", "T_train", "T_val"):
        alloc = tu["assignment_rule"]["allocation_by_stratum"][k]
        L.append(f"| `{k}` | {len(plan['T'][k])} | " + ", ".join(f"{s} {n}" for s, n in sorted(alloc.items()) if n) + " |")
    L += ["", f"Unassigned eligible reserve groups: `{len(plan['T_unassigned_reserve'])}` (not part of any split; available only through a new dated roster before any test rating is opened).", ""]
    for k in ("T_test", "T_train", "T_val"):
        L += [f"### `{k}`", "", "| Slot | Family group | Member task IDs |", "| --- | --- | --- |"]
        for g in plan["T"][k]:
            L.append(f"| `{g['slot_id']}` | `{g['family_group_id']}` | " + ", ".join(f"`{t}`" for t in g["member_task_ids"]) + " |")
        L.append("")
    L += [
        "## 3. Solver configurations (`A`, Amendment section 4 item 3)",
        "",
        plan["A_note"],
        "",
        "| Slot | Reserved run ID | Harness | Model | Planned effort | Status |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for k in ("A_train", "A_val", "A_test"):
        for p in plan["A"][k]:
            L.append(f"| `{p['slot_id']}` | `{p['run_id']}` | {p['harness']} | `{p['model']}` | `{p['planned_effort']}` | {p['generation_status']} |")
    L += [
        "",
        "Version strings, Docker image, prompt and input-manifest SHA-256 values are filled at generation time and recorded before any rating of that run is opened. None of `agent0/1/2` or `native-heavy-11-11-2026__item001`..`item100` is reused.",
        "",
        "## 4. Raters (`H`, Amendment section 4 item 4)",
        "",
        "| Split | Roster slot codes |",
        "| --- | --- |",
    ]
    for k, v in plan["H"].items():
        L.append(f"| `{k}` | " + ", ".join(f"`{x}`" for x in v) + " |")
    L += [
        "",
        plan["H_note"],
        "",
        f"Excluded historical roster (Amendment section 1.3): `A1`, `T01`..`T30`, `V01`, `V02`, `V04`, and May-2026 `T10`, `T19`, `T23` — `{len(plan['excluded_roster_ids_listed'])}` listed entries, `{len(plan['excluded_roster_ids_unique'])}` unique IDs (the May-2026 IDs repeat `T10`, `T19`, `T23` inside `T01`..`T30`).",
        "",
        "## 5. Machine-checked disjointness (Amendment section 4 item 5, Gate G1)",
        "",
        "| Check | Result |",
        "| --- | --- |",
        f"| Pairwise overlap among the 9 sets ({g1['n_pairs_checked']} pairs) | {g1['pairwise_overlap_among_9_sets_violations']} |",
        f"| Exact `DEV_HISTORY_445` task-ID overlap (50 tasks) | {len(g1['dev_exact_task_id_overlap'])} |",
        f"| Same core name as a `DEV_HISTORY_445` task | {len(g1['dev_core_name_overlap'])} |",
        f"| Grouped-family (8 groups) or singleton stem hit | {len(g1['dev_grouped_or_singleton_stem_overlap'])} |",
        f"| Family group split across T splits | {len(g1['family_group_split_leaks'])} |",
        f"| Overlap with the 175 exposed artifact IDs (exact, task part) | {len(g1['artifact_id_overlap_175'])}, {len(g1['artifact_task_part_overlap'])} |",
        f"| Exposed solver tag (`agent0/1/2`, `native-heavy-11-11-2026`, `item001`..`item100`) | {len(g1['exposed_solver_tag_overlap'])} |",
        f"| Excluded roster IDs ({g1['denominators']['excluded_roster_ids_unique_checked']} unique) | {len(g1['excluded_roster_id_overlap'])} |",
        f"| T sizes equal 30 / 15 / 51 | {g1['T_sizes_match_default']} |",
        f"| **Total violations** | **{g1['total_violations']}** |",
        "",
        "**TLDR-end:** [ttj: exp 39 Wave-2 roster plan] Default `m = 51` (`30/15/51` family-group slots from VB256 after excluding `DEV_HISTORY_445`), four reserved new frontier run IDs per solver split, and rater codes `W2_H01`..`W2_H18`; G1 and G3 are machine-checked; Wave-2 stays closed until Brando signs off on `m` and the Experiment 33 Phase 1 hygiene gates pass.",
        "",
    ]
    return "\n".join(L)


def env_record() -> dict:
    return {
        "host": socket.gethostname(),
        "python": platform.python_version(),
        "agent_note": "no model, python on " + socket.gethostname(),
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verify-only", action="store_true")
    args = ap.parse_args(argv)
    if args.verify_only:
        plan = json.loads(PLAN_JSON.read_text())
    else:
        plan = build()
        PLAN_JSON.parent.mkdir(parents=True, exist_ok=True)
        PLAN_JSON.write_text(json.dumps(plan, indent=2) + "\n")
    _, dev_tasks = load_dev()
    items, _ = load_dev()
    g1 = verify_g1(plan, dev_tasks, items)
    g3 = verify_g3(plan)
    if not args.verify_only:
        PLAN_MD.write_text(render_md(plan, g1, g3))
    receipt = {
        "experiment_id": 39,
        "date": DATE,
        "plan_json_sha256": sha256(PLAN_JSON),
        "G1": g1,
        "G3": g3,
        "environment": env_record(),
        "model_calls": 0,
        "spend_usd": 0.0,
    }
    VERIFY_JSON.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"G1 {'PASS' if g1['G1_pass'] else 'FAIL'} violations={g1['total_violations']} sizes={g1['T_sizes']}")
    print(f"G3 {'PASS' if g3['G3_pass'] else 'FAIL'}")
    print("eligible groups", plan["task_universe"]["eligible_family_group_n"], "excluded tasks", plan["task_universe"]["excluded_n"])
    return 0 if (g1["G1_pass"] and g3["G3_pass"]) else 1


if __name__ == "__main__":
    sys.exit(main())

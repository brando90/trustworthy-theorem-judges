"""Unit tests for Experiment 39 (Gates G1, G2 package integrity, G3). CPU only, no model calls.

    python3 -m pytest -q tests/test_wave2_lock.py
"""
from __future__ import annotations

import copy
import hashlib
import json
import re
import sys
from pathlib import Path

import pytest

EXP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(EXP / "scripts"))

import build_and_verify_wave2_lock as L  # noqa: E402

PKG = EXP / "production_candidate_pre_wave2"


@pytest.fixture(scope="module")
def plan():
    return L.build()


@pytest.fixture(scope="module")
def dev():
    items, tasks = L.load_dev()
    return items, tasks


def g1(plan, dev):
    items, tasks = dev
    return L.verify_g1(plan, tasks, items)


def test_core_name_normalization():
    assert L.core_name("cs_set__heap_sort") == L.core_name("task_01_heap_sort") == "heapsort"
    assert L.core_name("humaneval_set__humaneval_13__gcd") == L.core_name("humaneval_13__gcd") == "gcd"
    assert L.core_name("security_set__security_6858__safe__8_crosssitescripting_safe") == "crosssitescripting"
    assert L.core_name("security_set__security_6858__vulnerabilities__8_crosssitescripting") == "crosssitescripting"
    assert L.core_name("13_MyUppercase") == "uppercase"


@pytest.mark.parametrize("task_id", [
    "cs_set__heap_sort", "cs_set__merge_sort", "humaneval_set__humaneval_13__gcd",
    "realcode_set__21_shlex_quote", "realcode_set__31_statistics_quantiles",
    "humaneval_set__humaneval_39_prime_fib", "realcode_set__24_json_decoder",
    "security_set__security_6858__vulnerabilities__0_unsafecopy",
])
def test_dev_equivalents_are_excluded(task_id, dev):
    _, tasks = dev
    assert L.exclusion_reason(task_id, {L.core_name(t): t for t in tasks}) is not None


def test_dev_lists_partition_50_tasks(dev):
    items, tasks = dev
    assert len(items) == 175 and len(tasks) == 50
    assert len(L.DEV_GROUPS) == 8


def test_built_plan_passes_g1_and_sizes(plan, dev):
    r = g1(plan, dev)
    assert r["G1_pass"] and r["total_violations"] == 0
    assert r["T_sizes"] == {"T_train": 30, "T_val": 15, "T_test": 51}
    assert r["n_pairs_checked"] == 36
    assert r["denominators"]["excluded_roster_ids_unique_checked"] == 34
    assert r["denominators"]["excluded_roster_entries_listed"] == 37


def test_plan_is_deterministic_and_matches_disk(plan):
    on_disk = json.loads(L.PLAN_JSON.read_text())
    assert on_disk == json.loads(json.dumps(plan))


def test_h_slots_are_codes_only(plan):
    all_h = [h for v in plan["H"].values() for h in v]
    assert all_h == [f"W2_H{i:02d}" for i in range(1, 19)]
    assert all(re.fullmatch(r"W2_H\d\d", h) for h in all_h)


def test_g1_catches_dev_task_injection(plan, dev):
    bad = copy.deepcopy(plan)
    bad["T"]["T_test"][0]["member_task_ids"].append("cs_set__heap_sort")
    assert not g1(bad, dev)["G1_pass"]
    bad = copy.deepcopy(plan)
    bad["T"]["T_val"][0]["member_task_ids"].append("merge_sort")
    assert g1(bad, dev)["dev_exact_task_id_overlap"] == ["merge_sort"]


def test_g1_catches_cross_split_overlap(plan, dev):
    bad = copy.deepcopy(plan)
    bad["T"]["T_train"].append(copy.deepcopy(bad["T"]["T_test"][0]))
    r = g1(bad, dev)
    assert not r["G1_pass"] and r["pairwise_overlap_among_9_sets_violations"] > 0
    bad = copy.deepcopy(plan)
    bad["H"]["H_val"].append("W2_H01")
    assert not g1(bad, dev)["G1_pass"]


def test_g1_catches_family_split(plan, dev):
    bad = copy.deepcopy(plan)
    multi = next(g for g in bad["T"]["T_test"] if len(g["member_task_ids"]) > 1)
    moved = multi["member_task_ids"].pop()
    bad["T"]["T_train"].append({"family_group_id": "W2FAM__moved", "member_task_ids": [moved],
                                "slot_id": "x", "stratum_split": "x", "representative_task_id": moved})
    assert g1(bad, dev)["family_group_split_leaks"]


def test_g1_catches_excluded_roster_and_exposed_solver(plan, dev):
    bad = copy.deepcopy(plan)
    bad["H"]["H_test"].append("T05")
    r = g1(bad, dev)
    assert "T05" in r["excluded_roster_id_overlap"] and not r["G1_pass"]
    bad = copy.deepcopy(plan)
    bad["A"]["A_val"][0]["run_id"] = "native-heavy-11-11-2026__item042"
    r = g1(bad, dev)
    assert r["exposed_solver_tag_overlap"] and r["artifact_id_overlap_175"] and not r["G1_pass"]
    bad = copy.deepcopy(plan)
    bad["A"]["A_train"][0]["run_id"] = "w2-train-agent1"
    assert not g1(bad, dev)["G1_pass"]


def test_g3_matches_power_json_and_detects_mismatch(plan):
    assert L.verify_g3(plan)["G3_pass"]
    bad = copy.deepcopy(plan)
    bad["sample_size_options"]["default_recommendation"]["m_T_test"] = 23
    assert not L.verify_g3(bad)["G3_pass"]


def test_production_manifest_hashes_and_gates():
    m = json.loads((PKG / "PRODUCTION_CANDIDATE_MANIFEST.json").read_text())
    assert m["G2_pass"] is True
    for fname, digest in m["file_sha256"].items():
        assert hashlib.sha256((PKG / fname).read_bytes()).hexdigest() == digest
    assert {"candidate_fsc_v1_full50_modal_parameters.json", "fg8_3fam_struct_full50_parameters.json"} <= set(m["file_sha256"])
    assert all(v["match"] for v in m["input_sha256"].values())
    gates = {g["gate"]: g["status"] for g in m["remaining_hygiene_gates_before_wave2"]}
    assert gates == {"exp33_phase1_opus_harness_unification": "OPEN_NOT_DONE",
                     "exp33_phase1_agy_argon_label_in_prompt": "OPEN_NOT_DONE"}
    for name in ("candidate_fsc_v1_full50_modal_parameters.json", "fg8_3fam_struct_full50_parameters.json"):
        p = json.loads((PKG / name).read_text())
        assert p["optimizer_success"] is True and p["n_fit_artifacts"] == 175 and p["wave2_data_used"] is False


def test_outputs_have_no_contact_or_rater_level_fields():
    paths = [L.PLAN_JSON, L.PLAN_MD, L.VERIFY_JSON, *PKG.iterdir()]
    for p in paths:
        text = p.read_text()
        assert "@" not in text.replace("@1.3", ""), p
        assert "rater_name" not in text and "ratings_all" not in text, p

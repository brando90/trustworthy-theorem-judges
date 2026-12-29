"""Deterministic unit tests for Experiment 91 (full 100/100 wild VeriBench audit)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

E91 = Path(__file__).resolve().parents[1]
ROOT = E91.parents[1]
RES = E91 / "results"


def test_manifests_and_hashes():
    m42 = json.loads((RES / "manifest42.json").read_text())
    m100 = json.loads((RES / "manifest100.json").read_text())
    assert m42["n_files"] == 42 and m42["n_tasks"] == 14 and m42["n_ratings"] == 104
    assert m100["n_files"] == 100 and m100["n_tasks"] == 25 and m100["n_ratings"] == 254
    assert m100["strata_counts"] == {"unanimous_5": 58, "high_4_to_4_99": 29, "low_le_3_99": 13}
    for it in m100["items"]:
        assert hashlib.sha256((ROOT / it["rel_candidate"]).read_bytes()).hexdigest() == it["cand_sha256"]
        assert hashlib.sha256((ROOT / it["rel_gold"]).read_bytes()).hexdigest() == it["gold_sha256"]
        assert hashlib.sha256((ROOT / it["rel_python"]).read_bytes()).hexdigest() == it["py_sha256"]


def test_phase1_completeness_and_zero_tools():
    for model in ("claude-opus-5-5", "gpt-6-astra"):
        ok_ids = set()
        for ln in (RES / f"screen91_{model}.jsonl").read_text().splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            if r.get("status") == "ok":
                ok_ids.add(r["item_id"])
                if model == "gpt-6-astra":
                    assert r["meta"]["n_tool_calls"] == 0
        assert len(ok_ids) == 42, f"{model}: expected 42 ok calls, got {len(ok_ids)}"


def test_lean_checker_receipts():
    lc = json.loads((RES / "lean_checker91.json").read_text())
    assert len(lc) == 4
    assert sum(x["n_decls"] for x in lc) == 15
    for x in lc:
        assert x["ok"] is True
        assert x["rc"] == 0
        assert not x["forbidden_axioms"]


def test_summary91_numbers_and_denominators():
    s = json.loads((RES / "summary91.json").read_text())
    assert s["denominators"]["total_files"] == 100
    assert s["denominators"]["total_tasks"] == 25
    assert s["denominators"]["total_ratings"] == 254
    assert s["denominators"]["total_calls"] == 200
    assert s["overall_prevalence"]["strict_k"] == 7
    assert s["overall_prevalence"]["silent_k"] == 6
    assert s["overall_prevalence"]["strict_tasks"] == 5
    assert s["h91b_screeners"]["opus"]["tp"] == 6 and s["h91b_screeners"]["opus"]["fp"] == 1
    assert s["h91b_screeners"]["astra"]["tp"] == 7 and s["h91b_screeners"]["astra"]["fp"] == 3
    assert s["h91b_screeners"]["union"]["tp"] == 7 and s["h91b_screeners"]["union"]["fp"] == 4
    assert s["h91b_screeners"]["lean_verified"]["fp"] == 0
    assert s["verdicts"]["H91a"] == "CONFIRMED"
    assert len(s["audited_union_items"]) == 11
    assert (RES / "fig_exp91_full100_wild_audit.pdf").is_file()

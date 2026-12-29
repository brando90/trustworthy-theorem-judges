#!/usr/bin/env python3
"""Build SHA-256-pinned manifests of the 42 complementary non-unanimous-5/5 wild files
and the complete 100/100 canonical 254-rating wild VeriBench cohort (Experiment 91).
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

E91 = Path(__file__).resolve().parents[1]
ROOT = E91.parents[1]
RES = E91 / "results"
RES.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, str(ROOT / "experiments/78_matched_method2_pearson_vs_method4_rps_ce_brier_with_recal_on_449_human_ratings_start_25Dec2026/scripts"))
import run_exp78 as base  # noqa: E402


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def static_lean_telemetry(text: str) -> dict:
    """Deterministic static scan fixing Exp 86's missed native_decide counts."""
    # Strip line comments and block comments conservatively for counts
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    no_comm = re.sub(r"--[^\n]*", "", no_block)
    n_sorry = len(re.findall(r"\bsorry\b", no_comm))
    n_native_decide = len(re.findall(r"\bnative_decide\b", no_comm))
    n_axiom = len(re.findall(r"^\s*axiom\b", no_comm, flags=re.M))
    n_thm_lemma = len(re.findall(r"^\s*(?:theorem|lemma)\s+", no_comm, flags=re.M))
    n_example = len(re.findall(r"^\s*example\b", no_comm, flags=re.M))
    has_vacuous_true = bool(re.search(r"^\s*(?:theorem|lemma)\s+\S+[^:\n]*:\s*True\s*:=", no_comm, flags=re.M))
    return dict(
        n_sorry=n_sorry,
        n_native_decide=n_native_decide,
        n_axiom=n_axiom,
        n_thm_lemma=n_thm_lemma,
        n_example=n_example,
        has_vacuous_true=has_vacuous_true,
    )


def main():
    items, forecasts, sources = base.load_exp50()
    d86 = json.loads((ROOT / "experiments/86_zero_truncation_wild_multitheorem_executable_oracle_audit_start_25Dec2026/results/stage1_wild100_untruncated.json").read_text())
    by_id86 = {x["item_id"]: x for x in d86["items"]}
    w40_raw = json.loads((ROOT / "experiments/86_zero_truncation_wild_multitheorem_executable_oracle_audit_start_25Dec2026/results/wild_slice40.json").read_text())
    w40_ids = {x["item_id"] for x in (w40_raw["items"] if isinstance(w40_raw, dict) else w40_raw)}
    m58 = json.loads((ROOT / "experiments/90_systematic_prevalence_audit_of_top_rated_5of5_wild_specs_start_28Dec2026/results/manifest58.json").read_text())
    ids58 = {x["item_id"] for x in m58["items"]}
    pkt_root = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"

    rows100 = []
    rows42 = []
    for iid in sorted(items):
        it = items[iid]
        if it["set"] != "new":
            continue
        rats = [int(r) for r in it["rats"]]
        mean_r = round(sum(rats) / len(rats), 6)
        is_unam5 = all(r == 5 for r in rats)
        has_any_5 = (5 in rats)
        if is_unam5:
            stratum = "unanimous_5"
        elif mean_r >= 4.0:
            stratum = "high_4_to_4_99"
        else:
            stratum = "low_le_3_99"

        meta86 = by_id86[iid]
        task = it["task"]
        cand_name = Path(meta86["candidate_file"]).name
        cand_path = pkt_root / task / "agent_lean" / cand_name
        gold_path = pkt_root / task / "gold_lean" / "reference.lean"
        py_path = pkt_root / task / "python_source" / "source.py"
        assert cand_path.is_file() and gold_path.is_file() and py_path.is_file(), (cand_path, gold_path, py_path)

        h4 = {}
        for k in ("A_argon", "A_opus", "A_astra"):
            q = [float(v) for v in forecasts[k][iid]]
            mu = sum(i * p for i, p in enumerate(q))
            h4[k] = {"p5": round(q[5], 6), "mean": round(mu, 6), "probs": [round(v, 6) for v in q]}
        avg_q = [sum(h4[k]["probs"][c] for k in ("A_argon", "A_opus", "A_astra")) / 3.0 for c in range(6)]
        h4["avg3"] = {
            "p5": round(avg_q[5], 6),
            "mean": round(sum(i * p for i, p in enumerate(avg_q)), 6),
            "probs": [round(v, 6) for v in avg_q],
        }

        row = dict(
            item_id=iid,
            task=task,
            candidate_file=cand_name,
            rel_candidate=str(cand_path.relative_to(ROOT)),
            rel_gold=str(gold_path.relative_to(ROOT)),
            rel_python=str(py_path.relative_to(ROOT)),
            n_ratings=len(rats),
            ratings=rats,
            mean_human=mean_r,
            is_unanimous_5=is_unam5,
            has_any_5=has_any_5,
            stratum=stratum,
            in_exp86_slice40=(iid in w40_ids),
            in_exp90=(iid in ids58),
            cand_sha256=sha256_file(cand_path),
            gold_sha256=sha256_file(gold_path),
            py_sha256=sha256_file(py_path),
            combined_bytes=cand_path.stat().st_size + gold_path.stat().st_size + py_path.stat().st_size,
            static_telemetry=static_lean_telemetry(cand_path.read_text(errors="replace")),
            h4_forecasts=h4,
        )
        rows100.append(row)
        if not is_unam5:
            assert iid not in ids58
            rows42.append(row)
        else:
            assert iid in ids58

    assert len(rows100) == 100, f"Expected 100 wild files, got {len(rows100)}"
    assert len(rows42) == 42, f"Expected 42 non-unanimous-5 files, got {len(rows42)}"
    assert len({r["task"] for r in rows100}) == 25
    assert len({r["task"] for r in rows42}) == 14
    assert sum(r["n_ratings"] for r in rows100) == 254
    assert sum(r["n_ratings"] for r in rows42) == 104
    assert sum(1 for r in rows42 if r["in_exp86_slice40"]) == 20

    m42 = dict(
        experiment="91_full_100_wild_spec_audit_and_lean_defect_ground_truth_start_29Dec2026",
        freeze="canonical_254_new_cohort_complement42",
        n_files=len(rows42),
        n_tasks=len({r["task"] for r in rows42}),
        n_ratings=sum(r["n_ratings"] for r in rows42),
        max_combined_bytes=max(r["combined_bytes"] for r in rows42),
        source_hashes=sources,
        items=rows42,
    )
    m100 = dict(
        experiment="91_full_100_wild_spec_audit_and_lean_defect_ground_truth_start_29Dec2026",
        freeze="canonical_254_new_cohort_full100",
        n_files=len(rows100),
        n_tasks=len({r["task"] for r in rows100}),
        n_ratings=sum(r["n_ratings"] for r in rows100),
        max_combined_bytes=max(r["combined_bytes"] for r in rows100),
        strata_counts={
            "unanimous_5": sum(1 for r in rows100 if r["stratum"] == "unanimous_5"),
            "high_4_to_4_99": sum(1 for r in rows100 if r["stratum"] == "high_4_to_4_99"),
            "low_le_3_99": sum(1 for r in rows100 if r["stratum"] == "low_le_3_99"),
        },
        source_hashes=sources,
        items=rows100,
    )
    (RES / "manifest42.json").write_text(json.dumps(m42, indent=2) + "\n")
    (RES / "manifest100.json").write_text(json.dumps(m100, indent=2) + "\n")
    print(f"Wrote manifest42.json ({len(rows42)} files, {m42['n_tasks']} tasks, {m42['n_ratings']} ratings, max {m42['max_combined_bytes']} bytes)")
    print(f"Wrote manifest100.json ({len(rows100)} files, {m100['n_tasks']} tasks, {m100['n_ratings']} ratings, strata={m100['strata_counts']})")


if __name__ == "__main__":
    main()

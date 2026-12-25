#!/usr/bin/env python3
"""Experiment 82 Stage A: Deterministic structural, axiom, & vacuity audit of ALL 100 real wild agent Lean artifacts."""
from __future__ import annotations

import csv
import json
import re
from pathlib import Path

E82 = Path(__file__).resolve().parents[1]
ROOT = E82.parents[1]
RES = E82 / "results"
MAIN_TASK = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
RATINGS_CSV = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/human_ratings_new_11-26-2026.csv"
MAP_CSV = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/support/item_mapping.csv"


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return s


def audit_lean_text(txt: str) -> dict:
    clean = strip_comments(txt)
    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    defs = re.findall(r"^\s*(?:def|abbrev|noncomputable\s+def)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    has_sorry = bool(re.search(r"\b(?:sorry|admit)\b", clean))
    has_axiom = bool(re.search(r"^\s*axiom\s+", clean, flags=re.M))
    has_native = bool(re.search(r"\b(?:native_decide|ofReduceBool)\b", clean))
    # Detect trivial/vacuous theorem statements like `: True :=` or `: ∀ ..., True`
    vacuous_true = len(re.findall(r"(?:theorem|lemma)\s+[A-Za-z0-9_']+[^{:]*:\s*(?:∀[^,]*,\s*)?True\b", clean))
    return dict(
        n_lines=len(txt.splitlines()),
        n_chars=len(txt),
        n_theorems=len(thms),
        n_defs=len(defs),
        has_sorry=has_sorry,
        has_axiom=has_axiom,
        has_native_decide=has_native,
        vacuous_true_thms=vacuous_true,
    )


def main():
    RES.mkdir(parents=True, exist_ok=True)
    # Inspect all 25 task folders x 4 agent_k.lean files
    task_dirs = sorted(d for d in MAIN_TASK.iterdir() if d.is_dir() and d.name.startswith("task_"))
    rows = []
    for td in task_dirs:
        ref_files = list((td / "gold_lean").glob("*.lean"))
        ref_audit = audit_lean_text(ref_files[0].read_text()) if ref_files else {}
        py_files = list((td / "python_source").glob("*.py"))
        for af in sorted((td / "agent_lean").glob("agent_*.lean")):
            aud = audit_lean_text(af.read_text())
            rows.append(dict(
                task=td.name, agent_file=af.name,
                rel_path=str(af.relative_to(ROOT)),
                ref_theorems=ref_audit.get("n_theorems", 0),
                py_file=str(py_files[0].relative_to(ROOT)) if py_files else "",
                **aud,
            ))
    (RES / "stageA_wild100_audit.json").write_text(json.dumps(rows, indent=2) + "\n")
    n_sorry = sum(r["has_sorry"] for r in rows)
    n_ax = sum(r["has_axiom"] for r in rows)
    n_nat = sum(r["has_native_decide"] for r in rows)
    n_zero_thm = sum(r["n_theorems"] == 0 for r in rows)
    n_vac = sum(r["vacuous_true_thms"] > 0 for r in rows)
    print(f"STAGEA_WILD100_OK: n={len(rows)} tasks={len(task_dirs)} sorry={n_sorry} axiom={n_ax} native_decide={n_nat} zero_thm={n_zero_thm} vacuous_true={n_vac}")


if __name__ == "__main__":
    main()

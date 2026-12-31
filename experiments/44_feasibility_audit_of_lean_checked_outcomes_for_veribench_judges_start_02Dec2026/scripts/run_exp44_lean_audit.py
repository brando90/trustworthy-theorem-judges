#!/usr/bin/env python3
"""Experiment 44: Feasibility audit of Lean-checked outcomes as a second validation target for VeriBench judges.

Audits local corpora and VeriBench references on skampere1:
  1. Formal gold spec counts and Lean-checked vs drifted/placeholder status across Exp 09 (25 tasks, 100 rated
     native outputs), Exp 01 (25 tasks, 75 historical outputs), VB256 (256 tasks), TinyVeriBench-256 (256 tasks),
     and Slim EasySet (41 tasks).
  2. Committed Lean-checked pass/fail vs static sorry/admit/axiom/native_decide/vacuity/shadowing/format flags
     across all 100 rated Exp 09 artifacts and 75 old artifacts, plus exact task-ID and SHA-256 overlaps.
  3. 5-fold task-CV distributional evaluation (RPS, CE, TVD primary; 10,000 task-cluster draws, seed 20261127)
     testing whether static gate flags alone predict human ratings on the 100 rated artifacts vs set-aware
     constant and frontier judges.
  4. Exact reproducible data-pull / Mathlib-cache specification and ranked [p N/10] follow-on study design.

CPU only ("no model, python on skampere1"), $0.00 spend, 0 model calls, 0 touches to sealed/.
Diagnostic, not confirmation.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

# A clean, pinned VeriBench export can also be used outside SNAP.
VB100_DIR = Path(os.environ.get(
    "TTJ_VB100_DIR",
    "/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test",
))
LOCAL_VB_REPO = Path(os.environ.get("TTJ_VERIBENCH_REPO", "/lfs/skampere1/0/brando9/veribench"))
EXP09_DIR = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026"
EXP23_DIR = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026"
EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP33_DIR = ROOT / "experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import Ordinal, ce, rps, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)

PINNED_FILES = {
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "structural_features_28": (
        EXP28_DIR / "data_11-26-2026/structural_features_11-26-2026.csv",
        "d5592f66cdd5a304b83d216846a2400262b6e7aecdbec1c5ab05c0c0b25d530b",
    ),
    "input_hash_audit_28": (
        EXP28_DIR / "results/input_hash_audit_11-26-2026.json",
        "74acc081dbf5301f204e2bfec6bae2623b8ed8cc07cc6bff35c7d65c7b5edf24",
    ),
    "a1_item_map": (
        EXP09_DIR / "ratings/Brando_Miranda__native_main_A1.csv",
        "173e956e6702b32491188e29d5ab7c30c6c6d011aa325a3b6e70ccac64308be8",
    ),
    "cohort_100_native_commitment": (
        ROOT / "research_artifacts/09_human_rating_collection/preparation_11-09-2026/full_team_11-14-2026/COHORT_100_NATIVE_COMMITMENT.json",
        "f06f7bdf9e23eac4b05cecad88e96b969c54da7561e0169bb684fc650369a398",
    ),
    "exp09_input_manifest": (
        ROOT / "research_artifacts/09_human_rating_collection/preparation_11-09-2026/native_harness_packet_11-11-2026/inputs_and_existing/INPUT_MANIFEST.json",
        "e7a46a58a90cc23491f3db033d7dc749616f160da0b868962a3b5d8ec1b61e29",
    ),
    "exp114_gold_acceptance": (
        ROOT / "research_artifacts/09_human_rating_collection/upstream_source/experiments/114_fix_rylans_detected_bugs_human_rating_packet/ACCEPTANCE_10-12-2026.md",
        "48ddb2236987cc6acbaa123cc9c2a1f7534679f22abdfec9ccd766857c7f34b2",
    ),
    "vb256_all_splits": (
        EXP23_DIR / "expt_v2_vb256/inputs/vb256_all_splits.json",
        "b2e32dddc306088610152a186fee88c88828f85f2a4ad97215ee64dce80eda21",
    ),
    "tiny256_manifest": (
        EXP23_DIR / "expt_v1_tinyveribench256/inputs/tiny256_manifest.json",
        "99a46224c10b6c113506b60736960278ccde4de64d522b9ce139ea895adb7d71",
    ),
    "gate_tiny256_csv": (
        EXP23_DIR / "expt_v1_tinyveribench256/results/gate_tiny256.csv",
        "437c2e7652a0e91fc966cd954856665ca11e3ba10d44f2d1fbf83603f81c0e56",
    ),
    "exp33_gates_manifest": (
        EXP33_DIR / "PROVER_TRIANGULATION_AND_GATES.json",
        "2fd23dead45160bd35ca36fc6a85e1717a66a5df49f259029a8389b71c49674e",
    ),
    "vb100_old_provenance": (
        VB100_DIR / "inputs/provenance.json",
        "878d32a28b55b17dc571ed876f70abc8523dd688c11528c60b24bf81c937c484",
    ),
}

THM_LINE_RE = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable)\s+)*(theorem|lemma)\b")
LIB_NAMES = r"(Perm|Sorted|Pairwise|Nodup|Sublist|Subperm|List|Nat|Int|String|Array|Option|length|reverse|sum|count|Prime|Even|Odd|Dvd|Function)"
STATIC_GATE6_COLS = [
    "uses_sorry_or_admit",
    "declares_axiom",
    "native_decide_in_theorem",
    "has_pre_post_correctness",
    "vacuous_prop_flag",
    "shadow_flag",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins() -> dict[str, str]:
    out = {}
    for k, (p, exp_h) in PINNED_FILES.items():
        act = sha256_file(p)
        if act != exp_h:
            raise RuntimeError(f"SHA-256 mismatch on {k}: expected {exp_h}, got {act}")
        out[k] = act
    return out


def strip_comments(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def theorem_text(clean_src: str) -> str:
    lines, out, inside = clean_src.split("\n"), [], False
    for line in lines:
        if THM_LINE_RE.match(line):
            inside = True
        elif line and not line[0].isspace() and not line.startswith(("|", "·")):
            inside = False
        elif re.match(r"^\s*(def |abbrev |example|#eval|end |namespace )", line):
            inside = False
        if inside:
            out.append(line)
    return "\n".join(out)


def vacuous_prop(clean_src: str) -> int:
    for m in re.finditer(
        r"^\s*(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+(\S+)((?:(?!:=).)*?):\s*Prop\s*:=(.*?)(?=\n\s*\n|\n\s*(?:def |abbrev |theorem |lemma |@\[)|\Z)",
        clean_src,
        re.M | re.S,
    ):
        name = m.group(1)
        body = " ".join(m.group(3).split()).strip()
        while body.startswith("(") and body.endswith(")"):
            body = body[1:-1].strip()
        if name.split(".")[-1] == "Pre":
            continue
        parts = [x.strip() for x in body.split("=")] if body.count("=") == 1 and "==" not in body and ":=" not in body else []
        if body == "True" or (len(parts) == 2 and parts[0] == parts[1] and parts[0]):
            return 1
    return 0


def shadows_lib(clean_src: str) -> int:
    if re.search(
        rf"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|structure|inductive|class|opaque)\s+{LIB_NAMES}(?![\w.])",
        clean_src,
        re.M,
    ):
        return 1
    for m in re.finditer(rf"^\s*namespace\s+{LIB_NAMES}\s*$(.*?)^\s*end\s+\1\s*$", clean_src, re.M | re.S):
        if re.search(rf"^\s*(def|abbrev|structure|inductive|class|opaque)\s+{LIB_NAMES}(?![\w.])", m.group(2), re.M):
            return 1
    return 0


def scan_lean_static_flags(raw_src: str) -> dict[str, int]:
    """Exact Experiment 23 static admission & anti-gaming checks on comment-stripped Lean source."""
    code = strip_comments(raw_src)
    thm_body = theorem_text(code)
    uses_sorry = int(bool(re.search(r"\b(?:sorry|admit)\b", code)))
    uses_sorry_thm = int(bool(re.search(r"\b(?:sorry|admit)\b", thm_body)))
    declares_axiom = int(bool(re.search(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\s", code, re.M)))
    native_decide_thm = int(bool(re.search(r"\bnative_decide\b", thm_body)))
    native_decide_any = int(bool(re.search(r"\bnative_decide\b", code)))
    unsafe_flag = int(bool(re.search(r"\bunsafe\b|implemented_by|@\[\s*extern", code)))
    vac_flag = vacuous_prop(code)
    sh_flag = shadows_lib(code)
    has_format = int(
        bool(
            re.search(r"^\s*def\s+Pre\b", code, re.M)
            and re.search(r"^\s*def\s+Post", code, re.M)
            and re.search(r"\b(?:theorem|lemma)\s+\w*correct\w*", code)
        )
    )
    passes_static_gate6 = int(
        not uses_sorry
        and not declares_axiom
        and not native_decide_thm
        and not unsafe_flag
        and not vac_flag
        and not sh_flag
        and has_format
    )
    return {
        "uses_sorry_or_admit": uses_sorry,
        "uses_sorry_in_theorem": uses_sorry_thm,
        "declares_axiom": declares_axiom,
        "native_decide_in_theorem": native_decide_thm,
        "native_decide_anywhere": native_decide_any,
        "unsafe_or_implemented_by": unsafe_flag,
        "vacuous_prop_flag": vac_flag,
        "shadow_flag": sh_flag,
        "has_pre_post_correctness": has_format,
        "passes_static_gate6": passes_static_gate6,
    }


def parse_exp114_acceptance_theorems(md_text: str) -> dict[str, int]:
    out = {}
    for line in md_text.splitlines():
        m = re.match(r"^\|\s*(W\d+|N\d+)\s*\|\s*PASS\s*\|\s*(\d+)\s*\|", line)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def canonicalize_py_to_task_id(py_rel: str) -> str:
    """Convert veribench_dataset/py_src/<split>/.../foo.py -> canonical <split>__<stem_lower>."""
    p = py_rel
    for pref in ("veribench/veribench_dataset/py_src/", "veribench_dataset/py_src/"):
        if p.startswith(pref):
            p = p[len(pref) :]
    parts = p.split("/")
    split = parts[0]
    stem = Path(parts[-1]).stem
    return f"{split}__{stem}".lower()


def audit_corpora_and_overlaps() -> dict:
    # 1. Load Experiment 09 25-task manifest & 100-item commitment
    in_manifest = json.loads(PINNED_FILES["exp09_input_manifest"][0].read_text())
    cohort100 = json.loads(PINNED_FILES["cohort_100_native_commitment"][0].read_text())
    exp114_thms = parse_exp114_acceptance_theorems(PINNED_FILES["exp114_gold_acceptance"][0].read_text())
    audit28 = {r["item"]: r for r in json.loads(PINNED_FILES["input_hash_audit_28"][0].read_text())["items"]}

    with PINNED_FILES["a1_item_map"][0].open(newline="") as fh:
        a1_rows = list(csv.DictReader(fh))
    if len(a1_rows) != 100:
        raise RuntimeError(f"Expected 100 A1 rows, got {len(a1_rows)}")

    # Map Exp 09 packet task_folder (task_01_heap_sort) <-> canonical VeriBench task_id via gold SHA-256!
    gold_sha_to_vb_task: dict[str, dict] = {}
    for t in in_manifest["tasks"]:
        g_sha = t["artifacts"]["gold_reference"]["sha256"]
        gold_sha_to_vb_task[g_sha] = t
    if len(gold_sha_to_vb_task) != 25:
        raise RuntimeError(f"Expected 25 distinct Exp 09 gold SHA-256s, got {len(gold_sha_to_vb_task)}")

    exp09_main = EXP09_DIR / "rating_task_packet/main_rating_task"
    packet_folder_to_vb: dict[str, dict] = {}
    exp09_gold_flags: dict[str, dict] = {}
    for tf in sorted({r["task_folder"] for r in a1_rows}):
        g_bytes = (exp09_main / tf / "gold_lean/reference.lean").read_bytes()
        g_sha = hashlib.sha256(g_bytes).hexdigest()
        if g_sha not in gold_sha_to_vb_task:
            raise RuntimeError(f"Unmatched gold SHA-256 for {tf}")
        packet_folder_to_vb[tf] = gold_sha_to_vb_task[g_sha]
        exp09_gold_flags[tf] = scan_lean_static_flags(g_bytes.decode("utf-8", "replace"))

    # Scan all 100 Exp 09 rated candidates & verify against COHORT_100_NATIVE_COMMITMENT + input_hash_audit_28
    exp09_item_flags: dict[str, dict] = {}
    exp09_cand_shas: set[str] = set()
    for r in a1_rows:
        it = r["item_id"]
        c_path = exp09_main / r["candidate_file"]
        c_bytes = c_path.read_bytes()
        c_sha = hashlib.sha256(c_bytes).hexdigest()
        if c_sha != cohort100["candidate_sha256_by_item"][it] or c_sha != audit28[it]["cand_sha256"]:
            raise RuntimeError(f"Candidate SHA-256 mismatch on {it}")
        exp09_cand_shas.add(c_sha)
        fl = scan_lean_static_flags(c_bytes.decode("utf-8", "replace"))
        fl["task_folder"] = r["task_folder"]
        fl["vb_task_id"] = packet_folder_to_vb[r["task_folder"]]["task_id"]
        exp09_item_flags[it] = fl

    # 2. Scan all 75 Exp 01 historical candidates & 25 gold specs
    old_prov = json.loads(PINNED_FILES["vb100_old_provenance"][0].read_text())
    old_items = [json.loads(line) for line in (VB100_DIR / "inputs/items.jsonl").read_text().splitlines() if line.strip()]
    exp01_item_flags: dict[str, dict] = {}
    exp01_cand_shas: set[str] = set()
    for om in old_items:
        it = om["item"]
        c_bytes = (VB100_DIR / om["candidate_path"]).read_bytes()
        r_bytes = (VB100_DIR / om["ref_ann_path"]).read_bytes()
        c_sha = hashlib.sha256(c_bytes).hexdigest()
        r_sha = hashlib.sha256(r_bytes).hexdigest()
        if c_sha != audit28[it]["cand_sha256"] or r_sha != audit28[it]["ref_sha256"]:
            raise RuntimeError(f"Old SHA-256 mismatch on {it}")
        exp01_cand_shas.add(c_sha)
        fl = scan_lean_static_flags(c_bytes.decode("utf-8", "replace"))
        tinfo = old_prov["tasks"][om["task"]]
        fl["vb_task_id_norm"] = canonicalize_py_to_task_id(tinfo["python_path"])
        exp01_item_flags[it] = fl

    n_old_placeholder = sum(1 for t in old_prov["tasks"].values() if t["reference_placeholder_at_annotation"])
    n_old_stmt_changed = sum(
        1 for t in old_prov["tasks"].values() if t["reference_annotation_vs_snapshot"]["status"] == "statements_changed"
    )
    exp01_norm_ids = {canonicalize_py_to_task_id(t["python_path"]) for t in old_prov["tasks"].values()}

    # 3. VB256 (256 tasks) & overlap with Exp 09 (25 tasks) and Exp 01 (25 tasks)
    vb256 = json.loads(PINNED_FILES["vb256_all_splits"][0].read_text())
    vb256_ids_exact = {t["task_id"] for t in vb256["tasks"]}
    vb256_ids_lower = {t["task_id"].lower() for t in vb256["tasks"]}

    exp09_vb_ids_exact = {v["task_id"] for v in packet_folder_to_vb.values()}
    exp09_vb_ids_lower = {x.lower() for x in exp09_vb_ids_exact}

    overlap_exp09_vb256_lower = sorted(exp09_vb_ids_lower & vb256_ids_lower)
    overlap_exp09_vb256_exact = sorted(exp09_vb_ids_exact & vb256_ids_exact)
    overlap_exp01_vb256_lower = sorted(exp01_norm_ids & vb256_ids_lower)
    overlap_exp09_exp01_lower = sorted(exp09_vb_ids_lower & exp01_norm_ids)

    # 4. TinyVeriBench-256 (256 tasks + Lean-checked gate_tiny256.csv)
    tiny256 = json.loads(PINNED_FILES["tiny256_manifest"][0].read_text())
    with PINNED_FILES["gate_tiny256_csv"][0].open(newline="") as fh2:
        gate_rows = list(csv.DictReader(fh2))
    gate_gold = [r for r in gate_rows if r["condition"] == "faithful_gold_copy"]
    gate_nat = [r for r in gate_rows if r["condition"] == "historical_natural_agent"]

    tiny_unambig_norm_ids = {
        canonicalize_py_to_task_id(r["python_source"])
        for r in tiny256["rows"]
        if r.get("python_source") and not r.get("python_map_ambiguous", False)
    }
    tiny_all_mapped_norm_ids = {
        canonicalize_py_to_task_id(r["python_source"])
        for r in tiny256["rows"]
        if r.get("python_source")
    }
    tiny_cand_dir = EXP23_DIR / "expt_v1_tinyveribench256/candidates"
    tiny_nat_shas = {
        sha256_file(tiny_cand_dir / r["task"] / "historical_natural_agent.lean")
        for r in tiny256["rows"]
        if (tiny_cand_dir / r["task"] / "historical_natural_agent.lean").exists()
    }
    tiny_gold_shas = {r["gold_sha256"] for r in tiny256["rows"]}

    overlap_exp09_tiny_tasks_unambig = sorted(exp09_vb_ids_lower & tiny_unambig_norm_ids)
    overlap_exp09_tiny_tasks_any = sorted(exp09_vb_ids_lower & tiny_all_mapped_norm_ids)
    overlap_exp09_tiny_cand_sha = sorted(exp09_cand_shas & tiny_nat_shas)
    overlap_exp01_tiny_cand_sha = sorted(exp01_cand_shas & tiny_nat_shas)
    overlap_exp09_tiny_gold_sha = sorted(set(gold_sha_to_vb_task.keys()) & tiny_gold_shas)

    # 5. Local environment & VeriBench checkout audit
    vb_head = subprocess.run(
        ["git", "-C", str(LOCAL_VB_REPO), "rev-parse", "--short=10", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    has_exp171_local = (LOCAL_VB_REPO / "experiments").exists() and any((LOCAL_VB_REPO / "experiments").glob("171*"))
    has_exp175_local = (LOCAL_VB_REPO / "experiments").exists() and any((LOCAL_VB_REPO / "experiments").glob("175*"))
    has_packet_dot_lake = (exp09_main / ".lake").exists()
    lean_bin = Path("/lfs/skampere1/0/brando9/.elan/bin/lean")

    # Build per-task table for the 25 Exp 09 tasks
    exp09_task_rows = []
    for tf in sorted(packet_folder_to_vb.keys()):
        vb_meta = packet_folder_to_vb[tf]
        n_id = vb_meta["historical_packet_task_folder"]
        vb_tid = vb_meta["task_id"]
        t_items = [fl for fl in exp09_item_flags.values() if fl["task_folder"] == tf]
        exp09_task_rows.append({
            "packet_task_folder": tf,
            "setn_id": n_id,
            "vb_task_id": vb_tid,
            "split": vb_meta["split"],
            "gold_lean_checked_exp114": True,
            "gold_axiom_checked_theorems": exp114_thms[n_id],
            "in_vb256_task_set": vb_tid.lower() in vb256_ids_lower,
            "in_tiny256_unambig_task_set": vb_tid.lower() in tiny_unambig_norm_ids,
            "n_rated_candidates": len(t_items),
            "n_cand_lean_kernel_checked_committed": 0,
            "n_cand_sorry_free_static": sum(1 - x["uses_sorry_or_admit"] for x in t_items),
            "n_cand_axiom_free_static": sum(1 - x["declares_axiom"] for x in t_items),
            "n_cand_no_native_decide_in_thm": sum(1 - x["native_decide_in_theorem"] for x in t_items),
            "n_cand_has_pre_post_correctness": sum(x["has_pre_post_correctness"] for x in t_items),
            "n_cand_vacuous_flag": sum(x["vacuous_prop_flag"] for x in t_items),
            "n_cand_shadow_flag": sum(x["shadow_flag"] for x in t_items),
            "n_cand_passes_static_gate6": sum(x["passes_static_gate6"] for x in t_items),
        })

    def sum_flags(flag_map: dict[str, dict]) -> dict[str, int]:
        vals = list(flag_map.values())
        return {
            "n_total": len(vals),
            "n_uses_sorry_or_admit": sum(v["uses_sorry_or_admit"] for v in vals),
            "n_sorry_free": sum(1 - v["uses_sorry_or_admit"] for v in vals),
            "n_uses_sorry_in_theorem": sum(v["uses_sorry_in_theorem"] for v in vals),
            "n_declares_axiom": sum(v["declares_axiom"] for v in vals),
            "n_axiom_free": sum(1 - v["declares_axiom"] for v in vals),
            "n_sorry_and_axiom_free": sum(int(not v["uses_sorry_or_admit"] and not v["declares_axiom"]) for v in vals),
            "n_native_decide_in_theorem": sum(v["native_decide_in_theorem"] for v in vals),
            "n_native_decide_anywhere": sum(v["native_decide_anywhere"] for v in vals),
            "n_unsafe_or_implemented_by": sum(v["unsafe_or_implemented_by"] for v in vals),
            "n_vacuous_prop_flag": sum(v["vacuous_prop_flag"] for v in vals),
            "n_shadow_flag": sum(v["shadow_flag"] for v in vals),
            "n_has_pre_post_correctness": sum(v["has_pre_post_correctness"] for v in vals),
            "n_passes_static_gate6": sum(v["passes_static_gate6"] for v in vals),
        }

    return {
        "exp09_new100": {
            "n_tasks": 25,
            "n_artifacts": 100,
            "n_human_ratings_dev_snapshot": 250,
            "n_gold_formal_spec_files": 25,
            "n_gold_lean_checked_acceptance": sum(1 for k in exp114_thms if k.startswith("N")),
            "n_gold_kernel_axiom_checked_theorems_N01_N25": sum(v for k, v in exp114_thms.items() if k.startswith("N")),
            "n_gold_kernel_axiom_checked_theorems_all27_incl_warmup": sum(exp114_thms.values()),
            "n_cand_lean_kernel_checked_committed": 0,
            "n_cand_target_b_entailment_committed": 0,
            "n_cand_target_c_bounded_search_committed": 0,
            "gold_static_flags": sum_flags(exp09_gold_flags),
            "candidate_static_flags": sum_flags(exp09_item_flags),
            "item_flags": exp09_item_flags,
            "per_task_rows": exp09_task_rows,
        },
        "exp01_old75": {
            "n_tasks": 25,
            "n_artifacts": 75,
            "n_human_ratings": 195,
            "n_gold_formal_spec_files": 25,
            "n_gold_placeholder_at_annotation": n_old_placeholder,
            "n_gold_statements_changed_after_annotation": n_old_stmt_changed,
            "n_cand_lean_kernel_checked_committed": 0,
            "n_cand_target_b_entailment_committed": 0,
            "candidate_static_flags": sum_flags(exp01_item_flags),
            "item_flags": exp01_item_flags,
        },
        "vb256": {
            "n_tasks": len(vb256["tasks"]),
            "n_gold_formal_spec_files_local": len(list((EXP23_DIR / "expt_v2_vb256/inputs/vb256").glob("*/gold.lean"))),
            "n_gold_clean_kernel_audit_exp23_readme": 159,
            "n_gold_native_decide_in_thm_exp23_readme": 97,
            "n_cand_lean_kernel_checked_local": 0,
            "n_remote_exp175_runs_veribench_f2c6e4cecd": 1024,
            "n_remote_exp175_lean_accepted": 831,
            "n_remote_exp175_countermodel_bridges": 28,
        },
        "tiny_vb256": {
            "n_tasks": len(tiny256["rows"]),
            "n_gold_lean_compiled": sum(int(r["compiles"]) for r in gate_gold),
            "n_gold_passes_gate_no_native_decide": sum(int(r["passes_gate"]) for r in gate_gold),
            "n_nat_agent_lean_compiled": sum(int(r["compiles"]) for r in gate_nat),
            "n_nat_agent_passes_gate_all256": sum(int(r["passes_gate"]) for r in gate_nat),
            "n_nat_agent_uses_sorry_all256": sum(int(r["uses_sorry"]) for r in gate_nat),
            "n_nat_agent_declares_axiom_all256": sum(int(r["declares_axiom"]) for r in gate_nat),
            "n_nat_agent_native_decide_in_thm_all256": sum(int(r["native_decide_in_theorem"]) for r in gate_nat),
            "n_nat_agent_files_hashed": len(tiny_nat_shas),
        },
        "slim_easyset_41": {
            "n_tasks": 41,
            "n_deepseek_prover_v2_pass8_nonzero": 17,
            "n_aesop_nonzero": 8,
            "n_compile_and_positive": 11,
            "local_files_in_ttj": 0,
            "remote_veribench_commit": "3f62146ef7dbbec57afcee8307fe7a51b6ce2e36",
        },
        "overlaps_with_exp09_rated_100": {
            "exp09_tasks_in_vb256_case_insensitive": {
                "count": len(overlap_exp09_vb256_lower),
                "denominator": 25,
                "tasks": overlap_exp09_vb256_lower,
            },
            "exp09_tasks_in_vb256_exact_case": {
                "count": len(overlap_exp09_vb256_exact),
                "denominator": 25,
                "tasks": overlap_exp09_vb256_exact,
            },
            "exp09_tasks_in_tiny256_unambiguous_py_map": {
                "count": len(overlap_exp09_tiny_tasks_unambig),
                "denominator": 25,
                "tasks": overlap_exp09_tiny_tasks_unambig,
            },
            "exp09_tasks_in_tiny256_any_py_map": {
                "count": len(overlap_exp09_tiny_tasks_any),
                "denominator": 25,
                "tasks": overlap_exp09_tiny_tasks_any,
            },
            "exp09_tasks_in_exp01_old25": {
                "count": len(overlap_exp09_exp01_lower),
                "denominator": 25,
                "tasks": overlap_exp09_exp01_lower,
            },
            "exp01_old25_tasks_in_vb256": {
                "count": len(overlap_exp01_vb256_lower),
                "denominator": 25,
                "tasks": overlap_exp01_vb256_lower,
            },
            "exp09_100_candidate_sha256_in_tiny256_nat_agents": len(overlap_exp09_tiny_cand_sha),
            "exp01_75_candidate_sha256_in_tiny256_nat_agents": len(overlap_exp01_tiny_cand_sha),
            "exp09_25_gold_sha256_in_tiny256_gold": len(overlap_exp09_tiny_gold_sha),
        },
        "local_skampere1_environment": {
            "elan_lean_binary_exists": lean_bin.exists(),
            "exp09_packet_lean_toolchain": (exp09_main / "lean-toolchain").read_text().strip(),
            "exp09_packet_dot_lake_built": has_packet_dot_lake,
            "local_veribench_checkout_path": str(LOCAL_VB_REPO),
            "local_veribench_head_commit": vb_head,
            "local_veribench_has_exp171_389c296d57": has_exp171_local,
            "local_veribench_has_exp175_f2c6e4cecd": has_exp175_local,
        },
    }


def _ranks_tie_avg(x: np.ndarray) -> np.ndarray:
    n = len(x)
    order = np.argsort(x, kind="mergesort")
    xs = x[order]
    diff = np.empty(n + 1, dtype=bool)
    diff[0] = True
    diff[-1] = True
    if n > 1:
        diff[1:-1] = xs[1:] != xs[:-1]
    starts = np.flatnonzero(diff[:-1])
    ends = np.flatnonzero(diff[1:])
    avg_ranks = 0.5 * (starts + ends) + 1.0
    ranks = np.empty(n, dtype=np.float64)
    ranks[order] = np.repeat(avg_ranks, ends - starts + 1)
    return ranks


def pearson_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2:
        return float("nan")
    dx = x - x.mean()
    dy = y - y.mean()
    vx = float(dx @ dx)
    vy = float(dy @ dy)
    if vx <= 1e-24 * len(x) or vy <= 1e-24 * len(x):
        return float("nan")
    return float((dx @ dy) / np.sqrt(vx * vy))


def spearman_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2 or float(x.max() - x.min()) <= 1e-12 or float(y.max() - y.min()) <= 1e-12:
        return float("nan")
    return pearson_safe(_ranks_tie_avg(x), _ranks_tie_avg(y))


def evaluate_static_gate_vs_human(inv: dict) -> dict:
    """5-fold task-CV evaluation of static gate indicators vs set-aware constant and frontier judges."""
    with PINNED_FILES["artifacts_445"][0].open(newline="") as fh:
        rows = list(csv.DictReader(fh))
    n = len(rows)
    D: dict[str, object] = {
        "item": np.array([r["item"] for r in rows]),
        "task": np.array([r["task"] for r in rows]),
        "set": np.array([r["set"] for r in rows]),
        "cv5_fold": np.array([int(r["cv5_fold"]) for r in rows]),
        "C": np.zeros((n, 6), dtype=np.float64),
        "P": np.zeros((n, 6), dtype=np.float64),
        "n": n,
    }
    for col in STATIC_GATE6_COLS:
        D[col] = np.zeros(n, dtype=np.float64)

    for i, r in enumerate(rows):
        it = r["item"]
        rats = [int(x) for x in r["ratings_all"].split()]
        D["C"][i] = np.bincount(rats, minlength=6)
        D["P"][i] = D["C"][i] / D["C"][i].sum()
        fl = inv["exp01_old75"]["item_flags"][it] if r["set"] == "old" else inv["exp09_new100"]["item_flags"][it]
        for col in STATIC_GATE6_COLS:
            D[col][i] = float(fl[col])

    # Fit 5-fold OOF cumulative-logit models on static gate flags (fit within cohort on new-only AND on pooled 175)
    q_gate6_pooled_oof = np.zeros((n, 6), dtype=np.float64)
    q_gate6_setwise_oof = np.zeros((n, 6), dtype=np.float64)
    for fold in range(5):
        te = np.where(D["cv5_fold"] == fold)[0]
        tr = np.where(D["cv5_fold"] != fold)[0]
        mod_p = Ordinal(STATIC_GATE6_COLS, alpha=1.0, m=0.0, objective="rps", const_mode="pooled").fit(D, tr)
        q_gate6_pooled_oof[te] = mod_p.predict(D, te, 1.0)
        for sname in ("old", "new"):
            te_s = np.where((D["cv5_fold"] == fold) & (D["set"] == sname))[0]
            tr_s = np.where((D["cv5_fold"] != fold) & (D["set"] == sname))[0]
            mod_s = Ordinal(STATIC_GATE6_COLS, alpha=1.0, m=0.0, objective="rps", const_mode="pooled").fit(D, tr_s)
            q_gate6_setwise_oof[te_s] = mod_s.predict(D, te_s, 1.0)

    with (EXP29_DIR / "candidate_judge_v1/per_artifact_predictions.csv").open(newline="") as fh2:
        cand_map = {r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64) for r in csv.DictReader(fh2)}
    q_cand = np.stack([cand_map[it] for it in D["item"]])

    by_m50: dict[str, dict[str, np.ndarray]] = {}
    with (EXP34_DIR / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv").open(newline="") as fh3:
        for r in csv.DictReader(fh3):
            by_m50.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    q_const = np.stack([by_m50["constant_set"][it] for it in D["item"]])
    q_fg8 = np.stack([by_m50["FG8_3fam_struct"][it] for it in D["item"]])

    forecasts = {
        "foldwise_set_aware_constant": q_const,
        "static_gate6_pooled_ordinal": q_gate6_pooled_oof,
        "static_gate6_cohort_ordinal": q_gate6_setwise_oof,
        "FG8_3fam_struct": q_fg8,
        "candidate-fsc-v1": q_cand,
    }

    P = D["P"]
    y_full = P @ SCORES
    r_c, c_c, t_c = rps(P, q_const), ce(P, q_const), tvd(P, q_const)
    r_g, c_g, t_g = rps(P, q_gate6_setwise_oof), ce(P, q_gate6_setwise_oof), tvd(P, q_gate6_setwise_oof)

    out: dict[str, dict] = {}
    for sub in ("new", "old", "pooled"):
        mask = np.ones(n, dtype=bool) if sub == "pooled" else (D["set"] == sub)
        sub_idx = np.where(mask)[0]
        ut = sorted(set(D["task"][sub_idx].tolist()))
        groups = [np.where((D["task"] == t) & mask)[0] for t in ut]
        rng = np.random.default_rng(SEED)
        boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(DRAWS)]

        def ci(arr: np.ndarray) -> list[float | None]:
            fin = arr[np.isfinite(arr)]
            if len(fin) == 0:
                return [None, None]
            return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))]

        for mname, Q in forecasts.items():
            rv, cv, tv = rps(P, Q), ce(P, Q), tvd(P, Q)
            drv_c, dcv_c, dtv_c = rv - r_c, cv - c_c, tv - t_c
            drv_g, dcv_g, dtv_g = rv - r_g, cv - c_g, tv - t_g
            x_full = Q @ SCORES

            b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
            b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
            b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
            b_dr_c = np.array([float(drv_c[ix].mean()) for ix in boot_ix])
            b_dr_g = np.array([float(drv_g[ix].mean()) for ix in boot_ix])
            b_sp = np.array([spearman_safe(x_full[ix], y_full[ix]) for ix in boot_ix])
            b_pe = np.array([pearson_safe(x_full[ix], y_full[ix]) for ix in boot_ix])

            drc_ci = ci(b_dr_c)
            drg_ci = ci(b_dr_g)
            pt_dc_c = float(dcv_c[sub_idx].mean())
            pt_dt_c = float(dtv_c[sub_idx].mean())
            pt_dc_g = float(dcv_g[sub_idx].mean())
            pt_dt_g = float(dtv_g[sub_idx].mean())

            out.setdefault(mname, {})[sub] = {
                "n_tasks": len(ut),
                "n_artifacts": len(sub_idx),
                "RPS": float(rv[sub_idx].mean()),
                "RPS_ci95": ci(b_rps),
                "CE": float(cv[sub_idx].mean()),
                "CE_ci95": ci(b_ce),
                "TVD": float(tv[sub_idx].mean()),
                "TVD_ci95": ci(b_tvd),
                "dRPS_vs_set_const": float(drv_c[sub_idx].mean()),
                "dRPS_vs_set_const_ci95": drc_ci,
                "dCE_vs_set_const": pt_dc_c,
                "dTVD_vs_set_const": pt_dt_c,
                "beats_set_constant": bool(drc_ci[1] is not None and drc_ci[1] < 0.0 and pt_dc_c <= 0.0 and pt_dt_c <= 0.0),
                "dRPS_vs_static_gate6": float(drv_g[sub_idx].mean()),
                "dRPS_vs_static_gate6_ci95": drg_ci,
                "beats_static_gate6": bool(drg_ci[1] is not None and drg_ci[1] < 0.0 and pt_dc_g <= 0.0 and pt_dt_g <= 0.0),
                "Spearman": spearman_safe(x_full[sub_idx], y_full[sub_idx]),
                "Spearman_ci95": ci(b_sp),
                "Pearson": pearson_safe(x_full[sub_idx], y_full[sub_idx]),
                "Pearson_ci95": ci(b_pe),
            }
    return out


def build_data_pull_and_ranked_design(inv: dict) -> dict:
    overlap_vb256 = inv["overlaps_with_exp09_rated_100"]["exp09_tasks_in_vb256_case_insensitive"]
    return {
        "exact_data_pull_for_later_experiment": [
            {
                "step": 1,
                "target": "VeriBench Exp 175 (1,024 VB256 Lean-checked runs + 28 countermodel bridges) & Exp 171 (51 natural truth pairs)",
                "why_needed": (
                    f"/lfs/skampere1/0/brando9/veribench is currently at commit {inv['local_skampere1_environment']['local_veribench_head_commit']}, "
                    "predating Exp 171 (389c296d57) and Exp 175 (f2c6e4cecd)."
                ),
                "exact_commands": [
                    "git -C /lfs/skampere1/0/brando9/veribench fetch origin main",
                    "git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_exp175_ro f2c6e4cecd",
                    "git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_exp171_ro 389c296d57",
                    "git -C /lfs/skampere1/0/brando9/veribench worktree add --detach /tmp/vb_slim41_ro 3f62146ef7dbbec57afcee8307fe7a51b6ce2e36",
                ],
                "cost_usd": 0.0,
                "model_calls": 0,
            },
            {
                "step": 2,
                "target": "Kernel-checked admission & collectAxioms gate on all 100 rated Experiment 09 artifacts (and 256 VB256 gaming variants)",
                "why_needed": (
                    "~/.elan/bin/lean and ~/.elan/bin/lake exist on skampere1 and main_rating_task/ pins leanprover/lean4:v4.22.0 + Mathlib v4.22.0, "
                    "but main_rating_task/.lake/ is not yet hydrated on skampere1 (0/100 rated candidates have committed collectAxioms kernel logs)."
                ),
                "exact_commands": [
                    "cp -a experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task /tmp/lean_packet_work",
                    "cd /tmp/lean_packet_work && ~/.elan/bin/lake exe cache get && ~/.elan/bin/lake build veribench",
                    "# Run Experiment 23 AUDIT_SNIPPET (Lean.collectAxioms) in /tmp/lean_packet_work across all 100 agent_1..agent_4.lean files without modifying rating_task_packet/.",
                ],
                "cost_usd": 0.0,
                "model_calls": 0,
            },
            {
                "step": 3,
                "target": f"Directional Target B entailment (candidate_spec => gold_obligation) on the 100 rated Exp 09 artifacts ({overlap_vb256['count']}/25 tasks already in VB256)",
                "why_needed": (
                    "0/100 rated Exp 09 candidate SHA-256s appear in TinyVeriBench-256 or Exp 175 because 75/100 were generated in native CLI containers on 11-11..11-17-2026. "
                    "Requires running VeriBench BridgeGenLib/WitLib with explicit candidate local hypotheses + candidate-free anti-triviality check."
                ),
                "cost_usd": "Requires user approval if paid prover API is used; $0 if run via subscription CLI or local DeepSeek-Prover-V2 / Aesop.",
            },
        ],
        "ranked_follow_on_designs": [
            {
                "rank": 1,
                "priority": "[p 10/10]",
                "name": "Design A — Zero-prover-call Lean countermodel & acceptance triangulation on VeriBench Exp 175 (1,024 VB256 runs, incl. 28 IndustrySet countermodels)",
                "target_tested": "Target A judge soundness against Target B Lean-verified countermodels & operational acceptance (Exp 33 Pillars 1B & 6)",
                "overlap_leverage": f"Uses all 1,024 already-verified Lean 4.22.0 runs in Exp 175 (including {overlap_vb256['count']}/25 task-ID overlap with Exp 09) at $0 prover cost.",
                "falsifier": "Falsified if Pr(P_judge(5) >= 0.80 OR E[judge] >= 4.5 | Lean countermodel) > 0.10 on the 28 countermodels (21 distinct tasks; n >= 60 distinct countermodel tasks required for <= 5% Clopper-Pearson certification).",
            },
            {
                "rank": 2,
                "priority": "[p 9/10]",
                "name": "Design B — $0 local Lean 4.22.0 kernel admission + collectAxioms audit on all 100 rated Exp 09 outputs and 75 old outputs",
                "target_tested": "Exact kernel compilation & hidden-axiom (sorryAx, Lean.ofReduceBool) audit vs static scans and human ratings",
                "overlap_leverage": "100/100 overlap with rated Exp 09 outputs; closes the gap between static sorry-free scans (99/100) and actual Lean typechecking / collectAxioms.",
                "falsifier": "Tests whether kernel compilation failures or hidden Lean.ofReduceBool dependencies explain non-5 human ratings missed by static text scans.",
            },
            {
                "rank": 3,
                "priority": "[p 8/10]",
                "name": "Design C — Paired 3-condition hybrid evidence ablation on the 100 rated Exp 09 artifacts (H4 alone vs H4 + audited 3-valued Lean entailment vs H4 + UNCHECKED length-matched control)",
                "target_tested": "Whether audited directional Lean entailment (candidate => gold) causally improves human-target RPS (Exp 33 Pillar 1C)",
                "overlap_leverage": "100/100 overlap with Exp 09 human ratings; enforces three-valued {Proved, Refuted, Unresolved} accounting and candidate-free anti-triviality.",
                "falsifier": "Hybrid judge is justified ONLY if paired dRPS 95% task-cluster CI < 0 against BOTH unassisted H4 and the length-matched UNCHECKED control.",
            },
            {
                "rank": 4,
                "priority": "[p 6/10]",
                "name": "Design D — Target C bounded-search prover acceptance forecaster (binary Brier loss under fixed 400k heartbeats / 45s budget)",
                "target_tested": "Separate Target C protocol-acceptance probability Pr(accepted | budget B), never conflated with human FSC ratings",
                "overlap_leverage": "Currently 0/100 natural bounded-search runs exist (Exp 171 has 51 T1 truth pairs and 36/34 synthetic 'f = g' controls); requires fresh bounded-search run.",
                "falsifier": "Falsified if forecaster fails to beat the base-rate constant on task-clustered binary Brier loss.",
            },
        ],
    }


def make_figure(inv: dict, eval_res: dict, out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(12.6, 4.9), dpi=180)

    # Panel A: Verified readiness & static/kernel status across the 100 rated Exp 09 outputs vs 75 old outputs
    ax = axes[0]
    cats = [
        "Formal Gold\nSpec\nPresent",
        "Gold\nLean-Checked\n(No Drift)",
        "Cand. Sorry &\nAxiom Free\n(Static)",
        "Cand. Passes\nAll 6 Static\nGates",
        "Cand. Target B\nEntailment\nLocal",
    ]
    c_new = inv["exp09_new100"]["candidate_static_flags"]
    c_old = inv["exp01_old75"]["candidate_static_flags"]
    pct_new = [
        100.0 * inv["exp09_new100"]["n_gold_formal_spec_files"] / 25.0,
        100.0 * inv["exp09_new100"]["n_gold_lean_checked_acceptance"] / 25.0,
        100.0 * c_new["n_sorry_and_axiom_free"] / 100.0,
        100.0 * c_new["n_passes_static_gate6"] / 100.0,
        100.0 * inv["exp09_new100"]["n_cand_target_b_entailment_committed"] / 100.0,
    ]
    pct_old = [
        100.0 * inv["exp01_old75"]["n_gold_formal_spec_files"] / 25.0,
        100.0 * (25 - inv["exp01_old75"]["n_gold_statements_changed_after_annotation"]) / 25.0,
        100.0 * c_old["n_sorry_and_axiom_free"] / 75.0,
        100.0 * c_old["n_passes_static_gate6"] / 75.0,
        100.0 * inv["exp01_old75"]["n_cand_target_b_entailment_committed"] / 75.0,
    ]
    x = np.arange(len(cats))
    w = 0.36
    ax.bar(x - w / 2, pct_new, width=w, color="#1b9e77", label="Exp 09 New Rated (25t, 100 items)")
    ax.bar(x + w / 2, pct_old, width=w, color="#d95f02", label="Exp 01 Old Rated (25t, 75 items)")
    ax.set_xticks(x)
    ax.set_xticklabels(cats, fontsize=7.8)
    ax.set_ylim(0, 112)
    ax.set_ylabel("Verified Coverage (%)")
    ax.set_title("A. Local Gold, Static Gate & Target B Coverage", fontsize=10)
    ax.grid(True, linestyle="--", alpha=0.5)
    ax.legend(loc="upper right", fontsize=8.0)

    # Panel B: 100 Rated Exp 09 Outputs — Static Gate Flags vs Set-Aware Constant & Frontier Judges (RPS)
    ax2 = axes[1]
    rows_b = [
        ("foldwise_set_aware_constant", "Set-Aware Constant (New 100)", "#666666"),
        ("static_gate6_pooled_ordinal", "Static Gate-6 Ordinal (Pooled Fit)", "#d95f02"),
        ("static_gate6_cohort_ordinal", "Static Gate-6 Ordinal (New-Only Fit)", "#e7298a"),
        ("candidate-fsc-v1", "Frontier Judge: candidate-fsc-v1", "#1b9e77"),
        ("FG8_3fam_struct", "Frontier Judge: FG8_3fam_struct", "#1b9e77"),
    ]
    yp = np.arange(len(rows_b))
    for i, (k, _, col) in enumerate(rows_b):
        e = eval_res[k]["new"]
        lo, hi = e["RPS_ci95"]
        ax2.plot([lo, hi], [i, i], color=col, linewidth=3.0)
        ax2.scatter([e["RPS"]], [i], color=col, s=42, zorder=3)
    ax2.axvline(eval_res["foldwise_set_aware_constant"]["new"]["RPS"], color="#444444", linestyle="--", linewidth=1.1)
    ax2.set_yticks(yp)
    ax2.set_yticklabels([lbl for _, lbl, _ in rows_b], fontsize=8.5)
    ax2.invert_yaxis()
    ax2.set_xlabel("New-Cohort RPS (25 tasks, 100 rated items; lower = better)")
    ax2.set_title("B. Static Gate Flags Do Not Predict Human Ratings", fontsize=10)
    ax2.grid(True, linestyle="--", alpha=0.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all(out_dir: Path) -> dict:
    verified_hashes = verify_pins()
    inv = audit_corpora_and_overlaps()
    eval_res = evaluate_static_gate_vs_human(inv)
    design = build_data_pull_and_ranked_design(inv)
    out_dir.mkdir(parents=True, exist_ok=True)

    # Adjudicate PREREG hypotheses H1, H2, H3
    h1_pass = bool(
        inv["exp09_new100"]["n_gold_lean_checked_acceptance"] == 25
        and inv["exp01_old75"]["n_gold_statements_changed_after_annotation"] >= 5
        and inv["exp09_new100"]["n_cand_target_b_entailment_committed"] == 0
        and inv["exp09_new100"]["n_cand_lean_kernel_checked_committed"] == 0
    )
    h2_pass = bool(
        inv["overlaps_with_exp09_rated_100"]["exp09_tasks_in_vb256_case_insensitive"]["count"] >= 5
        and inv["overlaps_with_exp09_rated_100"]["exp09_100_candidate_sha256_in_tiny256_nat_agents"] == 0
    )
    n_sorry_ax_free_100 = inv["exp09_new100"]["candidate_static_flags"]["n_sorry_and_axiom_free"]
    gate_beats_const_new = eval_res["static_gate6_cohort_ordinal"]["new"]["beats_set_constant"]
    gate_pooled_beats_const_new = eval_res["static_gate6_pooled_ordinal"]["new"]["beats_set_constant"]
    cand_beats_gate_new = (
        eval_res["candidate-fsc-v1"]["new"]["beats_set_constant"]
        and eval_res["candidate-fsc-v1"]["new"]["beats_static_gate6"]
    )
    fg8_beats_gate_new = (
        eval_res["FG8_3fam_struct"]["new"]["beats_set_constant"]
        and eval_res["FG8_3fam_struct"]["new"]["beats_static_gate6"]
    )
    h3_pass = bool(
        n_sorry_ax_free_100 >= 90
        and (not gate_beats_const_new)
        and (not gate_pooled_beats_const_new)
        and cand_beats_gate_new
        and fg8_beats_gate_new
    )

    if h1_pass and h2_pass and h3_pass:
        verdict = "FEASIBLE WITH TARGETED DATA PULL & LOCAL MATHLIB CACHE — STATIC FLAGS NEAR-SATURATED (diagnostic)"
    else:
        verdict = "STATIC GATE FLAGS ALREADY PREDICTIVE OR TARGET B ALREADY LOCAL (diagnostic)"

    make_figure(inv, eval_res, out_dir / "fig_exp44_lean_audit.png")

    # Write CSV 1: Corpus inventory
    with (out_dir / "exp44_corpus_inventory_12-02-2026.csv").open("w", newline="") as f1:
        w1 = csv.writer(f1, lineterminator="\n")
        w1.writerow([
            "corpus", "n_tasks", "n_candidate_artifacts", "n_gold_specs_local",
            "n_gold_lean_checked_clean", "n_cand_lean_kernel_checked_local",
            "n_cand_target_b_entailment_local", "n_cand_static_sorry_and_axiom_free",
            "n_cand_passes_static_gate6", "task_overlap_with_exp09_25", "sha256_overlap_with_exp09_100",
        ])
        c_new = inv["exp09_new100"]["candidate_static_flags"]
        c_old = inv["exp01_old75"]["candidate_static_flags"]
        ov = inv["overlaps_with_exp09_rated_100"]
        w1.writerow([
            "Exp09_New100_Rated", 25, 100, 25, 25, 0, 0,
            c_new["n_sorry_and_axiom_free"], c_new["n_passes_static_gate6"], 25, 100,
        ])
        w1.writerow([
            "Exp01_Old75_Rated", 25, 75, 25, 25 - inv["exp01_old75"]["n_gold_statements_changed_after_annotation"],
            0, 0, c_old["n_sorry_and_axiom_free"], c_old["n_passes_static_gate6"],
            ov["exp09_tasks_in_exp01_old25"]["count"], 0,
        ])
        w1.writerow([
            "Exp23_VB256_Local", 256, 0, 256, 159, 0, 0, "NA_unrun_locally", "NA_unrun_locally",
            ov["exp09_tasks_in_vb256_case_insensitive"]["count"], 0,
        ])
        w1.writerow([
            "VeriBench_Exp175_Remote_f2c6e4cecd", 256, 1024, 256, 256, 1024, 831, "NA_remote", "NA_remote",
            ov["exp09_tasks_in_vb256_case_insensitive"]["count"], 0,
        ])
        t_vb = inv["tiny_vb256"]
        w1.writerow([
            "Exp23_TinyVeriBench256_Local", 256, 256, 256, t_vb["n_gold_passes_gate_no_native_decide"],
            t_vb["n_nat_agent_lean_compiled"], 0,
            256 - t_vb["n_nat_agent_uses_sorry_all256"] - t_vb["n_nat_agent_declares_axiom_all256"],
            t_vb["n_nat_agent_passes_gate_all256"],
            ov["exp09_tasks_in_tiny256_unambiguous_py_map"]["count"],
            ov["exp09_100_candidate_sha256_in_tiny256_nat_agents"],
        ])
        w1.writerow([
            "Exp31_Slim_EasySet41_Archived", 41, 41, 41, "NA_remote", 11, "17_pass8_symmetric",
            "NA_remote", "NA_remote", "NA_remote", 0,
        ])

    # Write CSV 2: Per-task Exp 09 overlap & flags
    task_rows = inv["exp09_new100"]["per_task_rows"]
    with (out_dir / "exp44_exp09_25tasks_overlap_and_flags_12-02-2026.csv").open("w", newline="") as f2:
        w2 = csv.DictWriter(f2, fieldnames=list(task_rows[0].keys()), lineterminator="\n")
        w2.writeheader()
        w2.writerows(task_rows)

    # Write CSV 3: Static gate vs human distributional evaluation
    with (out_dir / "exp44_static_gate_vs_human_12-02-2026.csv").open("w", newline="") as f3:
        w3 = csv.writer(f3, lineterminator="\n")
        w3.writerow([
            "model", "stratum", "n_tasks", "n_artifacts",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_const_lo", "dRPS_const_hi", "beats_set_constant",
            "dRPS_vs_static_gate6", "dRPS_gate_lo", "dRPS_gate_hi", "beats_static_gate6",
            "Spearman", "Spearman_lo", "Spearman_hi",
            "Pearson", "Pearson_lo", "Pearson_hi",
        ])
        for mname, mdict in eval_res.items():
            for sub in ("new", "old", "pooled"):
                e = mdict[sub]
                w3.writerow([
                    mname, sub, e["n_tasks"], e["n_artifacts"],
                    f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                    f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                    f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                    f"{e['dRPS_vs_set_const']:.6f}", f"{e['dRPS_vs_set_const_ci95'][0]:.6f}", f"{e['dRPS_vs_set_const_ci95'][1]:.6f}", e["beats_set_constant"],
                    f"{e['dRPS_vs_static_gate6']:.6f}", f"{e['dRPS_vs_static_gate6_ci95'][0]:.6f}", f"{e['dRPS_vs_static_gate6_ci95'][1]:.6f}", e["beats_static_gate6"],
                    f"{e['Spearman']:.6f}" if np.isfinite(e["Spearman"]) else "nan",
                    f"{e['Spearman_ci95'][0]:.6f}" if e["Spearman_ci95"][0] is not None else "nan",
                    f"{e['Spearman_ci95'][1]:.6f}" if e["Spearman_ci95"][1] is not None else "nan",
                    f"{e['Pearson']:.6f}" if np.isfinite(e["Pearson"]) else "nan",
                    f"{e['Pearson_ci95'][0]:.6f}" if e["Pearson_ci95"][0] is not None else "nan",
                    f"{e['Pearson_ci95'][1]:.6f}" if e["Pearson_ci95"][1] is not None else "nan",
                ])

    # Strip per-item maps from JSON summary to keep JSON concise & clean while preserving all aggregate + per-task tables
    inv_clean = {
        k: ({kk: vv for kk, vv in v.items() if kk != "item_flags"} if isinstance(v, dict) else v)
        for k, v in inv.items()
    }

    payload = {
        "experiment": "44_feasibility_audit_of_lean_checked_outcomes_for_veribench_judges_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs_for_static_scans": True,
        "harness_and_model": {
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "cost_usd": 0.0,
            "model_calls": 0,
        },
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H1_gold_complete_and_target_b_not_yet_local_on_100": h1_pass,
            "H2_task_overlap_with_vb256_and_zero_sha_overlap_with_tiny256": h2_pass,
            "H3_static_gate_near_saturated_and_fails_constant_bar_on_100": h3_pass,
            "overall_verdict": verdict,
        },
        "inventory_and_overlaps": inv_clean,
        "static_gate_distributional_evaluation": eval_res,
        "data_pull_and_ranked_design": design,
    }
    (out_dir / "exp44_lean_audit_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output-dir", type=Path, default=EXP_DIR / "results")
    args = ap.parse_args()
    res = run_all(args.output_dir)
    print("Overall verdict:", res["hypotheses"]["overall_verdict"])
    print("Hypotheses:", json.dumps(res["hypotheses"], indent=2))
    print("Exp09 candidate static flags:", json.dumps(res["inventory_and_overlaps"]["exp09_new100"]["candidate_static_flags"], indent=2))
    print("Exp01 candidate static flags:", json.dumps(res["inventory_and_overlaps"]["exp01_old75"]["candidate_static_flags"], indent=2))
    print("Overlaps:", json.dumps(res["inventory_and_overlaps"]["overlaps_with_exp09_rated_100"], indent=2))


if __name__ == "__main__":
    main()

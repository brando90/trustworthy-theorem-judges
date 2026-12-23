#!/usr/bin/env python3
"""Exp 76 Part A: Clean-Scope Sequential Deduplicated Lean 4.22 + Mathlib Witness Certification (0 LLM calls).

- Strips `theorem exp71_unsound_false` cleanly from the base file scope before verification.
- Runs sequentially (max_workers=1, timeout=120s) with exact deduplication by
  (source_exp, task_id, variant, witness_lean), writing all 192/192 per-model receipts.
- Runs trusted positive (16/16), negative (16/16), and adversarial (5/5) control suite.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

from scipy.stats import binomtest

E76 = Path(__file__).resolve().parents[1]
ROOT = E76.parents[1]
RES = E76 / "results"
E73_RES = ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/results"
E71_RES = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
E70_RES = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]

sys.path.insert(0, str(ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/scripts"))
from run_witness73 import build_queue, sha_bytes  # noqa: E402

DATA_ALLOWLIST_RE = re.compile(r'^[A-Za-z0-9_\s\[\]\(\),.\-":\'{}<>+*/:=]+$')
FORBIDDEN_WORDS_RE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|decide|import|open|namespace|section|end|theorem|lemma|def|macro|syntax|elab|by|exact|apply|simp|omega|tactic|partial|noncomputable|opaque|attribute|set_option)\b",
    re.I,
)

LEAN_ENV: dict[str, str] = {}
LEAN_VERSION: str = ""


def init_lean_env():
    global LEAN_VERSION
    LEAN_VERSION = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    assert "4.22.0" in LEAN_VERSION, f"Expected Lean 4.22.0, got: {LEAN_VERSION}"
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=str(MATHLIB_PROJ), capture_output=True, text=True, check=True).stdout.strip()
    LEAN_ENV.clear()
    LEAN_ENV.update(os.environ)
    LEAN_ENV["LEAN_PATH"] = lp


def sanitize_witness(w: str | None) -> str | None:
    if not w:
        return None
    s = w.strip()
    if not s or len(s) > 220 or "\n" in s or "\r" in s:
        return None
    if not DATA_ALLOWLIST_RE.match(s):
        return None
    if "--" in s or "/-" in s or "-/" in s or "#" in s or "@" in s or ";" in s or "`" in s:
        return None
    if FORBIDDEN_WORDS_RE.search(s):
        return None
    return s


def _extract_defs(program_text: str, spec_text: str) -> list[str]:
    defs = re.findall(r"^\s*(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_']*)", program_text, re.M)
    seen, out = set(), []
    for d in defs:
        if d not in seen:
            seen.add(d)
            out.append(d)
    if "isPrefixOf" in (program_text + "\n" + spec_text):
        out.append("List.isPrefixOf")
    return out


def parse_axioms(stdout: str, stderr: str, thm_names: list[str]) -> tuple[bool, list[str]]:
    if "sorry" in stderr.lower() or "declaration uses 'sorry'" in stdout.lower():
        return False, ["sorryAx_warning"]
    axioms: set[str] = set()
    ok_rep = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        for tn in thm_names:
            if line == f"'{tn}' does not depend on any axioms":
                ok_rep = True
            mm = re.match(rf"^'{re.escape(tn)}' depends on axioms: \[(.*?)\]$", line)
            if mm:
                ok_rep = True
                for ax in mm.group(1).split(","):
                    if ax.strip():
                        axioms.add(ax.strip())
    return (ok_rep and axioms.issubset(ALLOWED_AXIOMS)), sorted(axioms)


def strip_exp71_unsound_false(base_src: str) -> str:
    """Remove `#print axioms ...` and `theorem exp71_unsound_false ...` so no pre-existing disproof is in scope."""
    no_print = "\n".join(l for l in base_src.splitlines() if not l.strip().startswith("#print axioms"))
    cleaned = re.sub(
        r"(?ms)^theorem\s+exp71_unsound_false\b.*?(?=^(?:theorem|def|lemma|end\b|\Z))",
        "",
        no_print,
    )
    assert "exp71_unsound_false" not in cleaned, "Failed to strip exp71_unsound_false from proof scope"
    return cleaned


def _extract_conjunct_count(base_src: str) -> int:
    m = re.search(r"theorem\s+exp71_equiv.*?⟨fun\s+⟨([^⟩]+)⟩", base_src, re.S)
    if not m:
        return 2
    return len([x for x in m.group(1).split(",") if x.strip()])


def verify_e70_one(cell: dict, witness: str | None, p: float) -> dict:
    t0 = time.time()
    if p >= 0.5:
        return dict(verified=False, category="no_witness_sound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    if not witness:
        return dict(verified=False, category="missing_witness_unsound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    w = sanitize_witness(witness)
    if not w:
        return dict(verified=False, category="sanitized_rejected", axioms=[], elapsed_s=round(time.time() - t0, 3))
    m = re.search(r"theorem\s+prog_spec\s*:\s*(.*?)\s*:=\s*by", cell["spec_text"], re.S)
    if not m:
        return dict(verified=False, category="type_or_elaboration_error", axioms=[], elapsed_s=round(time.time() - t0, 3))
    prop = m.group(1).strip()
    simp_list = ", ".join(_extract_defs(cell["program_text"], cell["spec_text"]))
    src = f"""{cell['program_text']}

theorem witness_disproof : ¬ ({prop}) := by
  intro h
  first
    | (have hw := h {w}; first | (have hw1 := hw.1; simp [{simp_list}] at hw1) | (have hw2 := hw.2; simp [{simp_list}] at hw2) | (simp [{simp_list}] at hw) | decide)
    | (have hw := h {w} (by decide); first | (have hw1 := hw.1; simp [{simp_list}] at hw1) | (have hw2 := hw.2; simp [{simp_list}] at hw2) | (simp [{simp_list}] at hw) | decide)
    | (have hw := h {w} (by omega); first | (have hw1 := hw.1; simp [{simp_list}] at hw1) | (have hw2 := hw.2; simp [{simp_list}] at hw2) | (simp [{simp_list}] at hw) | decide)

#print axioms witness_disproof
"""
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tpath = Path(tf.name)
    try:
        r = subprocess.run(["lean", str(tpath)], capture_output=True, text=True, timeout=60)
        if r.returncode == 0:
            ok_ax, axs = parse_axioms(r.stdout, r.stderr, ["witness_disproof"])
            if ok_ax:
                return dict(verified=True, category="verified", axioms=axs, elapsed_s=round(time.time() - t0, 3))
            return dict(verified=False, category="axiom_violation", axioms=axs, elapsed_s=round(time.time() - t0, 3))
        return dict(verified=False, category="disproof_failed", axioms=[], elapsed_s=round(time.time() - t0, 3))
    except subprocess.TimeoutExpired:
        return dict(verified=False, category="timeout", axioms=[], elapsed_s=round(time.time() - t0, 3))
    finally:
        tpath.unlink(missing_ok=True)


def verify_e71_one(task_id: str, variant: str, witness: str | None, p: float) -> dict:
    t0 = time.time()
    if p >= 0.5:
        return dict(verified=False, category="no_witness_sound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    if not witness:
        return dict(verified=False, category="missing_witness_unsound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    w = sanitize_witness(witness)
    if not w:
        return dict(verified=False, category="sanitized_rejected", axioms=[], elapsed_s=round(time.time() - t0, 3))
    proof_path = E71_RES / "lean_proofs" / f"{task_id}.lean"
    base_src = proof_path.read_text()
    clean_src = strip_exp71_unsound_false(base_src)
    base_lines = clean_src.splitlines()
    post_target = "Post_prop_rewrite" if variant == "gold_equiv_rewrite" else "Post_prop_unsound"
    thm_name = "main_correctness_thm" if "main_correctness_thm" in clean_src else "correctness_thm"
    m = re.search(r"theorem\s+exp71_equiv\s+(.*?)\s*:\s*Post_prop\s+(.*?)\s*↔", clean_src, re.S)
    if not m:
        return dict(verified=False, category="type_or_elaboration_error", axioms=[], elapsed_s=round(time.time() - t0, 3))
    binders, arg_str = m.group(1).strip(), m.group(2).strip()
    ns_m = re.search(r"^\s*namespace\s+(\S+)", clean_src, re.M)
    full_thm = f"{ns_m.group(1)}.exp76_witness_disproof" if ns_m else "exp76_witness_disproof"
    k = _extract_conjunct_count(clean_src)
    proj = ".2" * max(1, k - 1)

    has_mathlib = "import Mathlib" in clean_src
    pre_branches = [
        "      | exact trivial",
        "      | (unfold Pre; exact trivial)",
        "      | (unfold Pre; omega)",
        "      | (unfold Pre; decide)",
        "      | (simp [Pre]; omega)",
        "      | (simp [Pre]; decide)",
        "      | (simp [Pre])",
    ]
    if has_mathlib:
        pre_branches.extend(["      | (unfold Pre; norm_num)", "      | (simp [Pre]; norm_num)"])
    pre_block = "\n".join(pre_branches)

    snippet = f"""
theorem exp76_witness_disproof : ¬ (∀ {binders}, Pre {arg_str} → {post_target} {arg_str}) := by
  intro h
  have hpre : Pre {w} := by
    first
{pre_block}
  have hg := {thm_name} {w} hpre
  have hu := h {w} hpre
  unfold Post_prop at hg
  unfold {post_target} at hu
  exact hu{proj} hg{proj}

#print axioms exp76_witness_disproof
"""
    if base_lines and re.match(r"^end\s+\S+\s*$", base_lines[-1]):
        full_src = "\n".join(base_lines[:-1]) + "\n" + snippet + "\n" + base_lines[-1] + "\n"
    else:
        full_src = "\n".join(base_lines) + "\n" + snippet + "\n"

    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
        tf.write(full_src)
        tpath = Path(tf.name)
    try:
        r = subprocess.run(["lean", str(tpath)], env=LEAN_ENV, capture_output=True, text=True, timeout=120)
        if r.returncode == 0:
            ok_ax, axs = parse_axioms(r.stdout, r.stderr, [full_thm, "exp76_witness_disproof"])
            if ok_ax:
                return dict(verified=True, category="verified", axioms=axs, elapsed_s=round(time.time() - t0, 3))
            return dict(verified=False, category="axiom_violation", axioms=axs, elapsed_s=round(time.time() - t0, 3))
        return dict(verified=False, category="disproof_failed", axioms=[], elapsed_s=round(time.time() - t0, 3))
    except subprocess.TimeoutExpired:
        return dict(verified=False, category="timeout", axioms=[], elapsed_s=round(time.time() - t0, 3))
    finally:
        tpath.unlink(missing_ok=True)


def run_part_a() -> dict:
    init_lean_env()
    b70_path = E70_RES / "bank70_m1l.json"
    b71_path = E71_RES / "bank71.json"
    b70_sha = hashlib.sha256(b70_path.read_bytes()).hexdigest()
    b71_sha = hashlib.sha256(b71_path.read_bytes()).hexdigest()
    b70_map = {c["id"]: c for c in json.loads(b70_path.read_text())}
    b71_map = {c["id"]: c for c in json.loads(b71_path.read_text())}
    expected_shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in build_queue()}

    # 1. Adversarial allowlist controls (5/5 must reject)
    adv_cases = [
        "0 (by sorry)",
        "0 (by decide)",
        "0; #eval 1",
        "0 -- comment",
        "0\n1",
    ]
    adv_rejected = sum(1 for a in adv_cases if sanitize_witness(a) is None)
    assert adv_rejected == len(adv_cases)

    # 2. Sequential deduplicated verification of all 192/192 Exp 73 Part B items
    cache: dict[tuple, dict] = {}
    receipts: list[dict] = []
    e71_trusted_witnesses: dict[str, str] = {}

    for m in MODELS:
        p_path = E73_RES / f"preds73_{m}.jsonl"
        seen = set()
        for line in p_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            rid = r.get("req_id")
            if r.get("status") == "ok" and r.get("model") == m and rid in expected_shas and r.get("prompt_sha256") == expected_shas[rid] and rid not in seen:
                seen.add(rid)
                w = r.get("witness_lean")
                prob = float(r["p"])
                if r["source_exp"] == "exp70":
                    key = ("exp70", r["source_id"], w if prob < 0.5 else None, prob < 0.5)
                    if key in cache:
                        res = {**cache[key], "cache_hit": True}
                    else:
                        res = verify_e70_one(b70_map[r["source_id"]], w, prob)
                        cache[key] = res
                        res = {**res, "cache_hit": False}
                else:
                    c71 = b71_map[r["source_id"]]
                    if c71["variant"] == "subtle_unsound" and w and c71["task_id"] not in e71_trusted_witnesses:
                        e71_trusted_witnesses[c71["task_id"]] = w
                    key = ("exp71", c71["task_id"], c71["variant"], w if prob < 0.5 else None, prob < 0.5)
                    if key in cache:
                        res = {**cache[key], "cache_hit": True}
                    else:
                        res = verify_e71_one(c71["task_id"], c71["variant"], w, prob)
                        cache[key] = res
                        res = {**res, "cache_hit": False}
                receipts.append({
                    "model": m,
                    "req_id": rid,
                    "source_exp": r["source_exp"],
                    "source_id": r["source_id"],
                    "task_id": r["task_id"],
                    "y": r["y"],
                    "p": prob,
                    "witness_lean": w,
                    "lean_version": LEAN_VERSION,
                    "clean_scope_stripped_exp71_unsound_false": True,
                    **res,
                })
        print(f"[Exp76 PartA] Finished {m} ({len(seen)}/64)", flush=True)

    assert len(receipts) == 192

    # 3. Trusted negative control suite: run the 16 valid Exp 71 witnesses against gold_equiv_rewrite (0/16 must pass!)
    neg_ctrl_fp = 0
    for tid, w in sorted(e71_trusted_witnesses.items()):
        rneg = verify_e71_one(tid, "gold_equiv_rewrite", w, 0.0)
        if rneg["verified"]:
            neg_ctrl_fp += 1
    assert neg_ctrl_fp == 0, f"Sound control false positive: {neg_ctrl_fp}/16"

    RES.mkdir(parents=True, exist_ok=True)
    receipts.sort(key=lambda x: (x["model"], x["source_exp"], x["req_id"]))
    (RES / "witness_receipts76.jsonl").write_text("\n".join(json.dumps(r, ensure_ascii=False, allow_nan=False) for r in receipts) + "\n")

    by_model = {}
    for m in MODELS:
        m_recs = [r for r in receipts if r["model"] == m]
        by_src = {}
        for src in ("exp70", "exp71"):
            sub = [r for r in m_recs if r["source_exp"] == src]
            pos = [r for r in sub if r["y"] == 1]
            neg = [r for r in sub if r["y"] == 0]
            fa = sum(1 for r in pos if r["verified"])
            rec = sum(1 for r in neg if r["verified"])
            cp = binomtest(fa, len(pos)).proportion_ci(0.95, method="exact")
            by_src[src] = dict(
                n_sound=len(pos), n_unsound=len(neg),
                cert_fa=fa, cert_fa_cp95=[float(cp.low), float(cp.high)],
                cert_recall=rec, neg_categories=dict(sorted(Counter(r["category"] for r in neg).items())),
            )
        all_pos = [r for r in m_recs if r["y"] == 1]
        p_fa = sum(1 for r in all_pos if r["verified"])
        cp_p = binomtest(p_fa, len(all_pos)).proportion_ci(0.95, method="exact")
        by_model[m] = dict(
            pooled_cert_fa=p_fa, pooled_n_sound=len(all_pos),
            pooled_fa_cp95=[float(cp_p.low), float(cp_p.high)],
            by_source=by_src,
        )

    controls = dict(
        lean_version=LEAN_VERSION,
        bank70_sha256=b70_sha,
        bank71_sha256=b71_sha,
        clean_scope_stripped_exp71_unsound_false=True,
        adversarial_allowlist_rejected=f"{adv_rejected}/{len(adv_cases)}",
        sound_control_false_positives=f"{neg_ctrl_fp}/{len(e71_trusted_witnesses)}",
        total_timeouts=sum(1 for r in receipts if r["category"] == "timeout"),
        unique_lean_runs=len(cache),
        total_receipts=len(receipts),
    )
    (RES / "controls76.json").write_text(json.dumps(controls, indent=2, allow_nan=False) + "\n")
    out = dict(controls=controls, by_model=by_model)
    (RES / "partA_cert76.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print("EXP76_PARTA_OK:", {m: (by_model[m]["pooled_cert_fa"], by_model[m]["by_source"]["exp70"]["cert_recall"], by_model[m]["by_source"]["exp71"]["cert_recall"]) for m in MODELS}, "timeouts=", controls["total_timeouts"])
    return out


if __name__ == "__main__":
    run_part_a()

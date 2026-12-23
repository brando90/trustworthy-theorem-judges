#!/usr/bin/env python3
"""Exp 74 Part A: Single-Invocation Tactic-Assisted Lean 4.22 + Mathlib Witness Re-Verifier (0 LLM calls)."""
from __future__ import annotations

import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

E74 = Path(__file__).resolve().parents[1]
ROOT = E74.parents[1]
RES = E74 / "results"
E73_RES = ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/results"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(ROOT / "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/scripts"))
from run_witness73 import build_queue, sha_bytes  # noqa: E402

DATA_ALLOWLIST_RE = re.compile(r'^[A-Za-z0-9_\s\[\]\(\),.\-":\'{}<>+*/:=]+$')
FORBIDDEN_WORDS_RE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|decide|import|open|namespace|section|end|theorem|lemma|def|macro|syntax|elab|by|exact|apply|simp|omega|tactic|partial|noncomputable|opaque|attribute|set_option)\b",
    re.I,
)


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

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]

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


def _extract_error_lines(stdout: str, stderr: str) -> list[tuple[int | None, str]]:
    out = []
    for line in (stderr + "\n" + stdout).splitlines():
        if ": error:" in line or "error:" in line.lower():
            m = re.search(r":(\d+):\d+:\s*error:\s*(.*)", line)
            if m:
                out.append((int(m.group(1)), m.group(2).strip()))
            else:
                out.append((None, line.strip()))
    return out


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
        r = subprocess.run(["lean", str(tpath)], capture_output=True, text=True, timeout=30)
        if r.returncode == 0:
            ok_ax, axs = parse_axioms(r.stdout, r.stderr, ["witness_disproof"])
            if ok_ax:
                return dict(verified=True, category="verified", axioms=axs, elapsed_s=round(time.time() - t0, 3))
            return dict(verified=False, category="axiom_violation", axioms=axs, elapsed_s=round(time.time() - t0, 3))
        errs = _extract_error_lines(r.stdout, r.stderr)
        err_txt = " ".join(e for _, e in errs).lower()
        cat = "type_or_elaboration_error" if any(k in err_txt for k in ("type mismatch", "unknown identifier", "expected", "application type")) else "disproof_failed"
        return dict(verified=False, category=cat, axioms=[], elapsed_s=round(time.time() - t0, 3), err_head=(errs[0][1] if errs else "")[:240])
    except subprocess.TimeoutExpired:
        return dict(verified=False, category="timeout", axioms=[], elapsed_s=round(time.time() - t0, 3))
    finally:
        tpath.unlink(missing_ok=True)


def _extract_conjunct_count(base_src: str) -> int:
    m = re.search(r"theorem\s+exp71_equiv.*?⟨fun\s+⟨([^⟩]+)⟩", base_src, re.S)
    if not m:
        return 2
    return len([x for x in m.group(1).split(",") if x.strip()])


def verify_e71_one(task_id: str, variant: str, witness: str | None, p: float) -> dict:
    t0 = time.time()
    if p >= 0.5:
        return dict(verified=False, category="no_witness_sound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    if not witness:
        return dict(verified=False, category="missing_witness_unsound_pred", axioms=[], elapsed_s=round(time.time() - t0, 3))
    w = sanitize_witness(witness)
    if not w:
        return dict(verified=False, category="sanitized_rejected", axioms=[], elapsed_s=round(time.time() - t0, 3))
    proof_path = ROOT / f"experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/lean_proofs/{task_id}.lean"
    if not proof_path.exists():
        return dict(verified=False, category="type_or_elaboration_error", axioms=[], elapsed_s=round(time.time() - t0, 3))
    base_src = proof_path.read_text()
    base_lines = [l for l in base_src.splitlines() if not l.strip().startswith("#print axioms")]
    post_target = "Post_prop_rewrite" if variant == "gold_equiv_rewrite" else "Post_prop_unsound"
    thm_name = "main_correctness_thm" if "main_correctness_thm" in base_src else "correctness_thm"
    m = re.search(r"theorem\s+exp71_equiv\s+(.*?)\s*:\s*Post_prop\s+(.*?)\s*↔", base_src, re.S)
    if not m:
        return dict(verified=False, category="type_or_elaboration_error", axioms=[], elapsed_s=round(time.time() - t0, 3))
    binders, arg_str = m.group(1).strip(), m.group(2).strip()
    ns_m = re.search(r"^\s*namespace\s+(\S+)", base_src, re.M)
    full_thm = f"{ns_m.group(1)}.exp74_witness_disproof" if ns_m else "exp74_witness_disproof"
    k = _extract_conjunct_count(base_src)
    proj = ".2" * max(1, k - 1)

    has_mathlib = "import Mathlib" in base_src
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
        pre_branches.extend([
            "      | (unfold Pre; norm_num)",
            "      | (simp [Pre]; norm_num)",
        ])
    pre_block = "\n".join(pre_branches)

    snippet = f"""
theorem exp74_witness_disproof : ¬ (∀ {binders}, Pre {arg_str} → {post_target} {arg_str}) := by
  intro h
  have hpre : Pre {w} := by
    first
{pre_block}
  have hg := {thm_name} {w} hpre
  have hu := h {w} hpre
  unfold Post_prop at hg
  unfold {post_target} at hu
  exact hu{proj} hg{proj}

#print axioms exp74_witness_disproof
"""
    if base_lines and re.match(r"^end\s+\S+\s*$", base_lines[-1]):
        prefix_lines = base_lines[:-1]
        full_src = "\n".join(prefix_lines) + "\n" + snippet + "\n" + base_lines[-1] + "\n"
    else:
        prefix_lines = base_lines
        full_src = "\n".join(prefix_lines) + "\n" + snippet + "\n"

    # Compute exact 1-indexed line span of `have hpre` block for accurate error classification
    hpre_start = len(prefix_lines) + 4
    hpre_end = hpre_start + 1 + len(pre_branches)

    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
        tf.write(full_src)
        tpath = Path(tf.name)
    try:
        r = subprocess.run(["lean", str(tpath)], env=LEAN_ENV, capture_output=True, text=True, timeout=60)
        if r.returncode == 0:
            ok_ax, axs = parse_axioms(r.stdout, r.stderr, [full_thm, "exp74_witness_disproof"])
            if ok_ax:
                return dict(verified=True, category="verified", axioms=axs, elapsed_s=round(time.time() - t0, 3))
            return dict(verified=False, category="axiom_violation", axioms=axs, elapsed_s=round(time.time() - t0, 3))
        errs = _extract_error_lines(r.stdout, r.stderr)
        err_txt = " ".join(e for _, e in errs).lower()
        if any(k in err_txt for k in ("type mismatch", "application type", "unknown identifier", "expected", "failed to synthesize", "function expected")):
            cat = "type_or_elaboration_error"
        elif any(ln is not None and hpre_start <= ln <= hpre_end for ln, _ in errs) or "⊢ pre " in (r.stdout + r.stderr).lower():
            cat = "precondition_failed"
        else:
            cat = "disproof_failed"
        err_head = (errs[0][1] if errs else (r.stderr or r.stdout).strip())[:240]
        return dict(verified=False, category=cat, axioms=[], elapsed_s=round(time.time() - t0, 3), err_head=err_head)
    except subprocess.TimeoutExpired:
        return dict(verified=False, category="timeout", axioms=[], elapsed_s=round(time.time() - t0, 3))
    finally:
        tpath.unlink(missing_ok=True)


def run_reverification() -> list[dict]:
    init_lean_env()
    b70_map = {c["id"]: c for c in json.loads((ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results/bank70_m1l.json").read_text())}
    b71_map = {c["id"]: c for c in json.loads((ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json").read_text())}
    expected_shas = {r["req_id"]: sha_bytes(r["prompt"].encode()) for r in build_queue()}

    work = []
    for m in MODELS:
        p = E73_RES / f"preds73_{m}.jsonl"
        seen = set()
        for line in p.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            rid = r.get("req_id")
            if r.get("status") == "ok" and r.get("model") == m and rid in expected_shas and r.get("prompt_sha256") == expected_shas[rid] and rid not in seen:
                seen.add(rid)
                work.append((m, r))

    def handle(item):
        m, r = item
        if r["source_exp"] == "exp70":
            res = verify_e70_one(b70_map[r["source_id"]], r.get("witness_lean"), float(r["p"]))
        else:
            c71 = b71_map[r["source_id"]]
            res = verify_e71_one(c71["task_id"], c71["variant"], r.get("witness_lean"), float(r["p"]))
        return {
            "model": m,
            "req_id": r["req_id"],
            "source_exp": r["source_exp"],
            "source_id": r["source_id"],
            "task_id": r["task_id"],
            "y": r["y"],
            "p": float(r["p"]),
            "witness_lean": r.get("witness_lean"),
            "lean_version": LEAN_VERSION,
            **res,
        }

    RES.mkdir(parents=True, exist_ok=True)
    receipts = []
    with cf.ThreadPoolExecutor(max_workers=2) as ex:
        for i, rec in enumerate(ex.map(handle, work), 1):
            receipts.append(rec)
            if i % 32 == 0 or i == len(work):
                v_cnt = sum(1 for x in receipts if x["verified"])
                print(f"[Exp74 PartA] {i}/{len(work)} checked (verified_so_far={v_cnt})", flush=True)

    receipts.sort(key=lambda x: (x["model"], x["source_exp"], x["req_id"]))
    out_path = RES / "witness_receipts74.jsonl"
    out_path.write_text("\n".join(json.dumps(r, ensure_ascii=False, allow_nan=False) for r in receipts) + "\n")
    print(f"WROTE {out_path} ({len(receipts)} receipts)")
    return receipts


if __name__ == "__main__":
    run_reverification()

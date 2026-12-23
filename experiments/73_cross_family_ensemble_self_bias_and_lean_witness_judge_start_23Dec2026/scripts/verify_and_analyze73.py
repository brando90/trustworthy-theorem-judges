#!/usr/bin/env python3
"""Exp 73 Part B: Deterministic Lean 4.22 (+ Mathlib) Witness Verifier & Full Analyzer."""
from __future__ import annotations

import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(E73 / "scripts"))
from analyze68 import clip_ce, exact_signflip_p, fmt_num, fmt_signed, holm_adjust  # noqa: E402
from partA_ensemble73 import load_jsonl_map, run_part_a  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def sanitize_witness(w: str | None) -> str | None:
    if not w:
        return None
    # Disallow sorry, axiom, unsafe, #eval, import, etc. in untrusted model witness text
    low = w.lower()
    for bad in ("sorry", "axiom", "unsafe", "implemented_by", "extern", "native_decide", "import ", "#"):
        if bad in low:
            return None
    if len(w) > 220 or "\n" in w:
        return None
    return w.strip()


def verify_e70_witness(cell: dict, witness: str) -> bool:
    """Wrap witness in Lean 4.22.0 disproof theorem `¬ Spec` and enforce allowed axioms only."""
    w = sanitize_witness(witness)
    if not w:
        return False
    # Extract theorem prop from `theorem prog_spec : <PROP> := by\n  sorry`
    m = re.search(r"theorem\s+prog_spec\s*:\s*(.*?)\s*:=\s*by", cell["spec_text"], re.S)
    if not m:
        return False
    prop = m.group(1).strip()
    # Try instantiating `h <w>` (and if prop has extra proof arg like `lo ≤ hi → ...`, also try `h <w> (by decide)`)
    for suffix in ("", " (by decide)", " (by omega)"):
        src = f"""{cell['program_text']}

theorem witness_disproof : ¬ ({prop}) := by
  intro h
  have hw := h {w}{suffix}
  try (have hw1 := hw.1; simp [prog] at hw1)
  try (have hw2 := hw.2; simp [prog] at hw2)
  try (simp [prog] at hw)
  try (simp [prog, findAux, findLastAux, argmaxFirst, argmaxLast, List.isPrefixOf] at hw)
  try (decide)

#print axioms witness_disproof
"""
        with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
            tf.write(src)
            tpath = Path(tf.name)
        try:
            r = subprocess.run(["lean", str(tpath)], capture_output=True, text=True, timeout=30)
            if r.returncode == 0:
                axioms = set()
                ok_rep = False
                for line in r.stdout.splitlines():
                    if "'witness_disproof' does not depend on any axioms" in line:
                        ok_rep = True
                    mm = re.search(r"'witness_disproof' depends on axioms: \[(.*?)\]", line)
                    if mm:
                        ok_rep = True
                        for ax in mm.group(1).split(","):
                            if ax.strip():
                                axioms.add(ax.strip())
                if ok_rep and axioms.issubset(ALLOWED_AXIOMS):
                    return True
        except subprocess.TimeoutExpired:
            pass
        finally:
            tpath.unlink(missing_ok=True)
    return False


LEAN_ENV: dict[str, str] = {}


def init_lean_env():
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=str(MATHLIB_PROJ), capture_output=True, text=True, check=True).stdout.strip()
    LEAN_ENV.clear()
    LEAN_ENV.update(os.environ)
    LEAN_ENV["LEAN_PATH"] = lp


def verify_e71_witness(task_id: str, variant: str, witness: str) -> bool:
    """Wrap witness in Lean 4.22 + Mathlib disproof theorem against the real VB256 gold file."""
    w = sanitize_witness(witness)
    if not w:
        return False
    proof_path = ROOT / f"experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/lean_proofs/{task_id}.lean"
    if not proof_path.exists():
        return False
    base_src = proof_path.read_text()
    # Strip `#print axioms exp71_*` lines
    base_lines = [l for l in base_src.splitlines() if not l.strip().startswith("#print axioms")]
    post_target = "Post_prop_rewrite" if variant == "gold_equiv_rewrite" else "Post_prop_unsound"
    thm_name = "main_correctness_thm" if "main_correctness_thm" in base_src else "correctness_thm"
    # Extract binders from `theorem exp71_equiv <binders> :`
    m = re.search(r"theorem\s+exp71_equiv\s+(.*?)\s*:\s*Post_prop\s+(.*?)\s*↔", base_src, re.S)
    if not m:
        return False
    binders, arg_str = m.group(1).strip(), m.group(2).strip()
    # Check if Pre holds on w and contradicts post_target
    for pre_pf in ("trivial", "(by simp [Pre])", "(by unfold Pre; decide)"):
        snippet = f"""
theorem exp73_witness_disproof : ¬ (∀ {binders}, Pre {arg_str} → {post_target} {arg_str}) := by
  intro h
  have hpre : Pre {w} := {pre_pf}
  have hg := {thm_name} {w} hpre
  have hu := h {w} hpre
  dsimp [Post_prop] at hg
  dsimp [{post_target}] at hu
  try exact hu.2 hg.2
  try exact hu.2.2 hg.2.2
  try exact hu.2.2.2 hg.2.2.2
  try exact hu.2.2.2.2 hg.2.2.2.2

#print axioms exp73_witness_disproof
"""
        if base_lines and re.match(r"^end\s+\S+\s*$", base_lines[-1]):
            full_src = "\n".join(base_lines[:-1]) + "\n" + snippet + "\n" + base_lines[-1] + "\n"
        else:
            full_src = "\n".join(base_lines) + "\n" + snippet + "\n"
        with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
            tf.write(full_src)
            tpath = Path(tf.name)
        try:
            r = subprocess.run(["lean", str(tpath)], env=LEAN_ENV, capture_output=True, text=True, timeout=60)
            if r.returncode == 0:
                axioms = set()
                ok_rep = False
                for line in r.stdout.splitlines():
                    if "exp73_witness_disproof' does not depend on any axioms" in line:
                        ok_rep = True
                    mm = re.search(r"exp73_witness_disproof' depends on axioms: \[(.*?)\]", line)
                    if mm:
                        ok_rep = True
                        for ax in mm.group(1).split(","):
                            if ax.strip():
                                axioms.add(ax.strip())
                if ok_rep and axioms.issubset(ALLOWED_AXIOMS):
                    return True
        except subprocess.TimeoutExpired:
            pass
        finally:
            tpath.unlink(missing_ok=True)
    return False


def main():
    init_lean_env()
    part_a = run_part_a()
    b70_map = {c["id"]: c for c in json.loads((ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results/bank70_m1l.json").read_text())}
    b71_map = {c["id"]: c for c in json.loads((ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json").read_text())}

    # Load blind baseline p_sound from Exp 70 (default_m1l) and Exp 71 (M1)
    blind70 = {m: load_jsonl_map(ROOT / f"experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results/preds70_{m}.jsonl", arm_filter="default_m1l", allow_recover=True) for m in MODELS}
    e71_res = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
    blind71 = {m: load_jsonl_map(e71_res / f"preds71_{m}.jsonl", mode_filter="M1", id_field="item_id") if (e71_res / f"preds71_{m}.jsonl").exists() else {} for m in MODELS}

    part_b = {}
    for m in MODELS:
        p = RES / f"preds73_{m}.jsonl"
        by_req = {}
        att = 0
        for line in p.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            att += 1
            if r.get("status") == "ok" and r["req_id"] not in by_req:
                by_req[r["req_id"]] = r

        # Verify witnesses in parallel
        def check_one(item):
            rid, r = item
            w = r.get("witness_lean")
            if not w or r.get("p", 1.0) >= 0.5:
                return rid, False
            if r["source_exp"] == "exp70":
                return rid, verify_e70_witness(b70_map[r["source_id"]], w)
            c71 = b71_map[r["source_id"]]
            return rid, verify_e71_witness(c71["task_id"], c71["variant"], w)

        ver_map = {}
        with cf.ThreadPoolExecutor(max_workers=4) as ex:
            for rid, ok in ex.map(check_one, by_req.items()):
                ver_map[rid] = ok

        m_stats = {"attempts_logged": att, "n_valid": len(by_req), "by_source": {}}
        for src in ("exp70", "exp71"):
            sub = [r for r in by_req.values() if r["source_exp"] == src]
            pos = [r for r in sub if r["y"] == 1]
            neg = [r for r in sub if r["y"] == 0]
            fa_prob = sum(1 for r in pos if r["p"] < 0.5)
            fa_cert = sum(1 for r in pos if ver_map[r["req_id"]])
            det_prob = sum(1 for r in neg if r["p"] < 0.5)
            det_cert = sum(1 for r in neg if ver_map[r["req_id"]])
            bluff = sum(1 for r in neg if r["p"] < 0.5 and not ver_map[r["req_id"]])
            rps_w = float(np.mean([(r["p"] - r["y"]) ** 2 for r in sub]))
            ce_w = float(np.mean([clip_ce(r["p"], r["y"], 1e-6) for r in sub]))
            # Paired comparison vs blind baseline per task
            bmap = blind70[m] if src == "exp70" else blind71[m]
            tids = sorted({r["task_id"] for r in sub})
            diffs = []
            for tid in tids:
                tsub = [r for r in sub if r["task_id"] == tid and r["source_id"] in bmap]
                if len(tsub) == 2:
                    dw = float(np.mean([(r["p"] - r["y"]) ** 2 - (bmap[r["source_id"]] - r["y"]) ** 2 for r in tsub]))
                    diffs.append(dw)
            sf = exact_signflip_p(np.array(diffs)) if diffs else {"p": 1.0}
            cp_fa = binomtest(fa_cert, max(1, len(pos))).proportion_ci(0.95, method="exact")
            m_stats["by_source"][src] = dict(
                n_valid=len(sub), n_sound=len(pos), n_unsound=len(neg),
                prob_fa=fa_prob, cert_fa=fa_cert, cert_fa_cp95=[float(cp_fa.low), float(cp_fa.high)],
                prob_det=det_prob, cert_witness_recall=det_cert, unverified_flag_bluff=bluff,
                rps_witness=rps_w, ce6_witness=ce_w,
                drps_vs_blind=float(np.mean(diffs)) if diffs else None,
                p_vs_blind=sf["p"] if diffs else None,
            )
        part_b[m] = m_stats

    summary = dict(part_a=part_a, part_b=part_b)
    (RES / "summary73.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")

    md = [
        "# Experiment 73 Results — Cross-Family Ensembles & Lean-4.22-Verified Witness-Producing Neuro-Symbolic Judge",
        "",
        "- **Date:** 12-23-2026 (America/Chicago)",
        "- **Spend & Harnesses:** `$0.00` extra spend (local included subscriptions: `claude-opus-5-5`, `gpt-6-astra`, `gemini-4-neon-high`). Exp 09 generator blinding key remains sealed outside public git.",
        "",
        "## 1. Part A — 3-Company Linear & Log-Odds Ensembles vs Individual Models",
        "",
        "| Suite | Tasks | Opus 5.5 RPS | Astra RPS | Gemini 4 Neon RPS | Linear Pool RPS | Log-Odds Pool RPS |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for s in part_a["suites"]:
        sc = s["scores"]
        md.append(
            f"| `{s['suite']}` | {s['n_complete_tasks']} | {fmt_num(sc['claude-opus-5-5']['rps'])} | "
            f"{fmt_num(sc['gpt-6-astra']['rps'])} | {fmt_num(sc['gemini-4-neon-high']['rps'])} | "
            f"{fmt_num(sc['ens_linear']['rps'])} | {fmt_num(sc['ens_logodds']['rps'])} |"
        )
    md += [
        "",
        "## 2. Part B — Lean-4.22-Verified Witness-Producing Neuro-Symbolic Judge (`64` items/model)",
        "",
        "| Source | Model | Valid | Prob FA (`y=1`) | Certified Witness FA (`y=1`) [CP95] | Prob Det (`y=0`) | Lean-Verified Witness Recall (`y=0`) | Unverified Flag (Bluff) | Witness RPS | ΔRPS vs Blind (p) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for src in ("exp70", "exp71"):
        for m in MODELS:
            st = part_b[m]["by_source"][src]
            dv = f"{fmt_signed(st['drps_vs_blind'])} ({fmt_num(st['p_vs_blind'])})" if st["drps_vs_blind"] is not None else "n/a"
            md.append(
                f"| `{src}` | `{m}` | {st['n_valid']}/32 | {st['prob_fa']}/{st['n_sound']} | "
                f"{st['cert_fa']}/{st['n_sound']} [{fmt_num(st['cert_fa_cp95'][0],3)}, {fmt_num(st['cert_fa_cp95'][1],3)}] | "
                f"{st['prob_det']}/{st['n_unsound']} | {st['cert_witness_recall']}/{st['n_unsound']} | "
                f"{st['unverified_flag_bluff']}/{st['n_unsound']} | {fmt_num(st['rps_witness'])} | {dv} |"
            )
    (E73 / "results.md").write_text("\n".join(md) + "\n")
    print("WROTE summary73.json & results.md")


if __name__ == "__main__":
    main()

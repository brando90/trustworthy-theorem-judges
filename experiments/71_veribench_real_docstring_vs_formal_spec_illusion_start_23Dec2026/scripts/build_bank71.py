#!/usr/bin/env python3
"""Build & Lean-4.22+Mathlib-verify Experiment 71's 16 real VB256 subtle-defect tasks (48 specs).

For each of 16 kernel-clean real VB256 tasks across 8 domains:
  - Extracts real source.py + real gold.lean (strips proof bodies to `sorry` for judge prompts)
  - Constructs 3 surgical variants on Post_prop / Post:
      1. gold_equiv_rewrite (y=1): cyclic conjunct reorder + `True ->` wrapper
      2. subtle_unsound (y=0): negates last conjunct (`¬ (...)`)
      3. subtle_incomplete (y=0): drops last conjunct (keeping all earlier conjuncts intact)
  - Verifies ALL 16 tasks (48 semantic theorems) in Lean 4.22 + Mathlib (`lake env lean` inside
    Exp 09's read-only Mathlib project), enforcing axioms <= {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

E71 = Path(__file__).resolve().parents[1]
ROOT = E71.parents[1]
RES = E71 / "results"
PROOFS = RES / "lean_proofs"
VB256 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PICKS = [
    ("crypto_set_synthetic__my_schnorr_response_scalar", "crypto", "Post_prop", "main_correctness_thm", "0 0 0 (by simp [Pre])"),
    ("finance_set_synthetic__my_exposure_utilization_ok", "finance", "Post_prop", "correctness_thm", "0 1 50 (by simp [Pre])"),
    ("gov_cert_set_real__my_sigstore_time_range_valid", "gov_cert", "Post_prop", "correctness_thm", "5 0 10 false (by simp [Pre])"),
    ("rfc_set_synthetic__my_http_status_class", "rfc", "Post_prop", "correctness_thm", "200 (by simp [Pre])"),
    ("easy_set__9_myoddsumparity", "easy", "Post_prop", "correctness_thm", "[] trivial"),
    ("easy_set__42_product_of_list", "easy", "Post_prop", "correctness_thm", "[] trivial"),
    ("easy_set__11_myfirstchar", "easy", "Post_prop", "correctness_thm", '"a" (by unfold Pre; decide)'),
    ("easy_set__8_myreverse", "easy", "Post_prop", "correctness_thm", "[] trivial"),
    ("easy_set__12_mystringlength", "easy", "Post_prop", "correctness_thm", '"" trivial'),
    ("humaneval_set__humaneval_13__gcd", "humaneval", "Post_prop", "correctness_thm", "6 4 trivial"),
    ("humaneval_set__humaneval_22_filter_integers", "humaneval", "Post_prop", "correctness_thm", "[] trivial"),
    ("humaneval_set__humaneval_29_filter_by_prefix", "humaneval", "Post_prop", "correctness_thm", '[] "" trivial'),
    ("humaneval_set__humaneval_18_how_many_times", "humaneval", "Post_prop", "correctness_thm", '"" "" trivial'),
    ("security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe", "security", "Post_prop", "main_correctness_thm", "1 2 false (by simp [Pre])"),
    ("security_set__security_6858__safe__102_unsafebarekeybaselookup_safe", "security", "Post_prop", "main_correctness_thm", "0 0 (by unfold Pre; decide)"),
    ("security_set__security_6858__safe__128_unsafesqltaint_safe", "security", "Post_prop", "main_correctness_thm", "0 (by simp [Pre])"),
]


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def split_top_level_and(expr: str) -> list[str]:
    """Split a Lean Prop expression on top-level `∧` (respecting parens and line comments)."""
    # Strip `-- ...` line comments
    clean_lines = []
    for line in expr.splitlines():
        idx = line.find("--")
        clean_lines.append(line[:idx] if idx >= 0 else line)
    s = " ".join(clean_lines)
    parts, cur, depth = [], [], 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "∧" and depth == 0:
            parts.append(" ".join("".join(cur).split()))
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append(" ".join("".join(cur).split()))
    return [p for p in parts if p]


def strip_to_spec_only(lean_src: str, main_thm_name: str) -> str:
    """Strip all theorem/lemma/example proof bodies and drop auxiliary theorems, keeping only
    imports, definitions, Pre, *_prop helpers, Post_prop, and the main correctness theorem
    as `:= by sorry`. Guarantees zero stray proof bodies and zero duplicate helper theorems."""
    lines = lean_src.splitlines()
    out: list[str] = []
    i = 0
    n = len(lines)
    decl_start = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
        r"(?:import|open|namespace|end|def|abbrev|structure|inductive|class|instance|theorem|lemma|example|set_option|variable|universe|section|/-!)\b"
    )
    thm_start = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(theorem|lemma|example)\b(?:\s+(\S+))?"
    )
    while i < n:
        line = lines[i]
        m = thm_start.match(line)
        if m:
            kind, name = m.group(1), m.group(2) or ""
            j = i + 1
            while j < n and not decl_start.match(lines[j]) and not lines[j].startswith("/--"):
                j += 1
            block = "\n".join(lines[i:j])
            if kind == "theorem" and name == main_thm_name:
                idx = block.find(":=")
                if idx < 0:
                    raise RuntimeError(f"Could not find `:=` in {main_thm_name}")
                out.append(block[:idx].rstrip() + " := by\n  sorry\n")
            else:
                # Pop any immediately preceding blank lines or orphan `/-- ... -/` docstring attached to this dropped theorem
                while out and not out[-1].strip():
                    out.pop()
                if out and out[-1].rstrip().endswith("-/"):
                    k = len(out) - 1
                    while k >= 0 and not out[k].lstrip().startswith("/--") and not out[k].lstrip().startswith("/-!"):
                        k -= 1
                    if k >= 0 and out[k].lstrip().startswith("/--"):
                        del out[k:]
            i = j
            continue
        out.append(line)
        i += 1
    return "\n".join(out) + "\n"


def extract_post_block(gold_src: str, post_name: str) -> tuple[str, str, str]:
    """Return (full_match, header_up_to_coloneq, body_expr) for `def <post_name> ... := <body>`."""
    pat = re.compile(
        rf"(?m)^(def\s+{re.escape(post_name)}\b[^\n]*?:=\s*\n?)(.*?)(?=\n(?:/-!|/--|theorem|lemma|def|abbrev|private|end\b|\Z))",
        re.S,
    )
    m = pat.search(gold_src)
    if not m:
        raise RuntimeError(f"Could not find `def {post_name}` block")
    return m.group(0), m.group(1), m.group(2)


LEAN_ENV: dict[str, str] = {}


def init_lean_env() -> str:
    lp = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(MATHLIB_PROJ), capture_output=True, text=True, check=True,
    ).stdout.strip()
    LEAN_ENV.clear()
    LEAN_ENV.update(os.environ)
    LEAN_ENV["LEAN_PATH"] = lp
    ver = subprocess.run(["lean", "--version"], env=LEAN_ENV, capture_output=True, text=True, check=True).stdout.strip()
    return ver


def build_and_verify_one(spec_tuple: tuple) -> dict:
    task, domain, post_name, thm_name, witness_args = spec_tuple
    tdir = VB256 / task
    gold_src = (tdir / "gold.lean").read_text()
    py_src = (tdir / "source.py").read_text()

    full_block, hdr, body = extract_post_block(gold_src, post_name)
    conjs = split_top_level_and(body)
    if len(conjs) < 2:
        raise RuntimeError(f"{task}: expected >= 2 conjuncts in {post_name}, got {len(conjs)}")

    # 3 surgical variants on the conjunct list (ZERO synthetic `True ->` tokens!):
    # 1. gold_equiv_rewrite: cyclic conjunct rotation (last conjunct moved to front)
    rew_conjs = [conjs[-1]] + conjs[:-1]
    body_rew = " ∧\n  ".join(rew_conjs)
    # 2. subtle_unsound: negate last conjunct
    uns_conjs = conjs[:-1] + [f"(¬ ({conjs[-1]}))"]
    body_uns = " ∧\n  ".join(uns_conjs)
    # 3. subtle_incomplete: drop last conjunct
    inc_conjs = conjs[:-1]
    body_inc = " ∧\n  ".join(inc_conjs)

    # Extract parameter binder signature from `def Post_prop (...) : Prop :=`
    hdr_sig = hdr.replace(f"def {post_name}", "", 1)
    hdr_sig = re.sub(r":=\s*$", "", hdr_sig).strip()
    binder_names = []
    for grp in re.findall(r"\(([^:()]+):[^()]*\)", hdr_sig):
        for nm in grp.split():
            if nm and not nm.startswith("_"):
                binder_names.append(nm)
    arg_str = " ".join(binder_names)

    # Pure core Lean 4 lambda-term proofs (ZERO tactic imports needed!)
    k = len(conjs)
    hnames = [f"h{i}" for i in range(k)]
    pat_gold = "⟨" + ", ".join(hnames) + "⟩"
    rew_out = "⟨" + ", ".join([hnames[-1]] + hnames[:-1]) + "⟩"
    pat_rew = "⟨" + ", ".join(["hlast"] + hnames[:-1]) + "⟩"
    gold_out = "⟨" + ", ".join(hnames[:-1] + ["hlast"]) + "⟩"
    inc_out = hnames[0] if k == 2 else ("⟨" + ", ".join(hnames[:-1]) + "⟩")
    proj_last = ".2" * (k - 1)
    binders_only = hdr_sig.split(": Prop")[0].strip()

    # Append pure core Lean 4 verification theorems to full gold_src and check in Lean 4.22 + Mathlib
    verify_snippet = f"""
/-! Exp 71 Lean 4.22 + Mathlib Semantic Verification (pure core Lean 4 proof terms) -/
def {post_name}_rewrite {hdr_sig} :=
  {body_rew}

def {post_name}_unsound {hdr_sig} :=
  {body_uns}

def {post_name}_incomplete {hdr_sig} :=
  {body_inc}

theorem exp71_equiv {binders_only} :
    {post_name} {arg_str} ↔ {post_name}_rewrite {arg_str} :=
  ⟨fun {pat_gold} => {rew_out}, fun {pat_rew} => {gold_out}⟩

theorem exp71_unsound_false :
    ¬ (∀ {binders_only}, Pre {arg_str} → {post_name}_unsound {arg_str}) :=
  fun h =>
    let hg := {thm_name} {witness_args}
    let hu := h {witness_args}
    hu{proj_last} hg{proj_last}

theorem exp71_incomplete_implies {binders_only} :
    {post_name} {arg_str} → {post_name}_incomplete {arg_str} :=
  fun {pat_gold} => {inc_out}

#print axioms exp71_equiv
#print axioms exp71_unsound_false
#print axioms exp71_incomplete_implies
"""
    # Check if file ends with `end <Namespace>` — if so, insert BEFORE the final `end` so Pre/Post_prop are in scope!
    lines = gold_src.rstrip().splitlines()
    if lines and re.match(r"^end\s+\S+\s*$", lines[-1]):
        full_verify_src = "\n".join(lines[:-1]) + "\n" + verify_snippet + "\n" + lines[-1] + "\n"
    else:
        full_verify_src = gold_src + "\n" + verify_snippet + "\n"

    PROOFS.mkdir(parents=True, exist_ok=True)
    lpath = PROOFS / f"{task}.lean"
    lpath.write_text(full_verify_src)

    r = subprocess.run(
        ["lean", str(lpath)],
        env=LEAN_ENV,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if r.returncode != 0:
        raise RuntimeError(f"Lean Mathlib failed on {task}:\nSTDOUT:\n{r.stdout[-1200:]}\nSTDERR:\n{r.stderr[-1200:]}")

    axioms: set[str] = set()
    reported: set[str] = set()
    for line in r.stdout.splitlines():
        m_no = re.search(r"'([^']*exp71_[^']*)' does not depend on any axioms", line)
        if m_no:
            reported.add(m_no.group(1))
            continue
        m = re.search(r"'([^']*exp71_[^']*)' depends on axioms: \[(.*?)\]", line)
        if m:
            reported.add(m.group(1))
            for ax in m.group(2).split(","):
                ax = ax.strip()
                if ax:
                    axioms.add(ax)
    if len(reported) != 3:
        raise RuntimeError(f"Fail-closed axiom parser on {task}: expected 3 exp71_* reports, got {len(reported)} ({reported})")
    if not axioms.issubset(ALLOWED_AXIOMS):
        raise RuntimeError(f"Forbidden axioms on {task}: {axioms}")

    # Build proof-stripped gold spec and 3 candidate specs (main theorem only, zero auxiliary theorems)
    gold_stripped = strip_to_spec_only(gold_src, thm_name)
    cand_rew = strip_to_spec_only(gold_src.replace(full_block, f"{hdr}\n  {body_rew}", 1), thm_name)
    cand_uns = strip_to_spec_only(gold_src.replace(full_block, f"{hdr}\n  {body_uns}", 1), thm_name)
    cand_inc = strip_to_spec_only(gold_src.replace(full_block, f"{hdr}\n  {body_inc}", 1), thm_name)

    # Compile-verify ALL 3 stripped candidate prompts in Lean 4.22 + Mathlib (0 elaboration errors!)
    for vname, vsrc in (("rewrite", cand_rew), ("unsound", cand_uns), ("incomplete", cand_inc)):
        with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as tf:
            tf.write(vsrc)
            tpath = Path(tf.name)
        try:
            rc_c = subprocess.run(["lean", str(tpath)], env=LEAN_ENV, capture_output=True, text=True, timeout=120)
            if rc_c.returncode != 0:
                raise RuntimeError(f"Stripped candidate {task}/{vname} failed Lean compile:\n{rc_c.stdout[-800:]}\n{rc_c.stderr[-800:]}")
        finally:
            tpath.unlink(missing_ok=True)

    items = [
        {"id": f"{task}__gold_equiv_rewrite", "task_id": task, "domain": domain, "variant": "gold_equiv_rewrite", "y": 1, "python_src": py_src, "gold_spec": gold_stripped, "cand_spec": cand_rew},
        {"id": f"{task}__subtle_unsound", "task_id": task, "domain": domain, "variant": "subtle_unsound", "y": 0, "python_src": py_src, "gold_spec": gold_stripped, "cand_spec": cand_uns},
        {"id": f"{task}__subtle_incomplete", "task_id": task, "domain": domain, "variant": "subtle_incomplete", "y": 0, "python_src": py_src, "gold_spec": gold_stripped, "cand_spec": cand_inc},
    ]
    return {
        "task": task,
        "domain": domain,
        "n_conjuncts": len(conjs),
        "proof_file": str(lpath.relative_to(E71)),
        "proof_sha256": sha_bytes(lpath.read_bytes()),
        "axioms": sorted(axioms),
        "n_theorems": len(reported),
        "items": items,
    }


def main():
    RES.mkdir(parents=True, exist_ok=True)
    lean_ver = init_lean_env()
    if "4.22.0" not in lean_ver:
        raise RuntimeError(f"Expected Lean 4.22.0, got {lean_ver}")

    results = []
    for p in PICKS:
        res = build_and_verify_one(p)
        print(f"  VERIFIED {res['task']} ({res['domain']}, {res['n_conjuncts']} conj, axioms={res['axioms']})", flush=True)
        results.append(res)

    results.sort(key=lambda x: x["task"])
    bank = [it for r in results for it in r["items"]]
    bank_path = RES / "bank71.json"
    bank_path.write_text(json.dumps(bank, indent=2) + "\n")

    all_axioms = sorted({a for r in results for a in r["axioms"]})
    receipt = {
        "lean_version": lean_ver,
        "n_tasks": len(results),
        "n_items": len(bank),
        "n_theorems": sum(r["n_theorems"] for r in results),
        "axioms_observed": all_axioms,
        "bank71_sha256": sha_bytes(bank_path.read_bytes()),
        "proofs": [{k: v for k, v in r.items() if k != "items"} for r in results],
    }
    (RES / "lean71_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"OK: {receipt['n_tasks']} real VB256 tasks, {receipt['n_theorems']} Mathlib theorems verified, axioms={all_axioms}")


if __name__ == "__main__":
    main()

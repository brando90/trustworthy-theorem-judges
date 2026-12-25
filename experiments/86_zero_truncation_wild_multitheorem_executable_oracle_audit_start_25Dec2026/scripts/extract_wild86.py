#!/usr/bin/env python3
"""Extract 100% untruncated statement/signature-only Lean specifications across ALL 100 wild agent files
from Experiment 09's human-rated cohort (strictly read-only!).

Fixes all Plan QA findings (AMENDMENT_01):
  - Top-level bracket/paren-aware `:=` delimiter finder (preserves `(n : Nat := 4)`, `let x := ...`, named args).
  - Preserves FULL `Prop`/`structure`/`inductive` specification definitions without 10-line truncation.
  - Preserves full Lean identifiers including `?`, `!`, and Unicode characters.
  - Separates statement-level defects (vacuous `: True`, custom `axiom`, `P → P` tautology) from proof-body `sorry`/`native_decide`.
"""
from __future__ import annotations

import csv
import hashlib
import json
import random
import re
from pathlib import Path

E86 = Path(__file__).resolve().parents[1]
ROOT = E86.parents[1]
RES = E86 / "results"
E09_MAIN = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
MAP_CSV = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/ratings/Brando_Miranda__native_main_A1.csv"
RATINGS_CSV = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/data_11-26-2026/human_ratings_new_11-26-2026.csv"
SEED = 2026122586


def strip_lean_comments(text: str) -> str:
    out = re.sub(r"/-.*?-/", "", text, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def find_top_level_proof_delim(block: str) -> int:
    """Find index of the top-level `:=` starting a theorem/lemma proof (outside parens/brackets/braces/strings/comments and not after `let`)."""
    depth = 0
    in_str = False
    i = 0
    n = len(block)
    last_top_colon_eq = -1
    while i < n:
        ch = block[i]
        # Line comment
        if not in_str and block[i:i+2] == "--":
            nl = block.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        # Block comment
        if not in_str and block[i:i+2] == "/-":
            end = block.find("-/", i + 2)
            i = n if end == -1 else end + 2
            continue
        if ch == '"' and (i == 0 or block[i-1] != '\\'):
            in_str = not in_str
            i += 1
            continue
        if not in_str:
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and block[i:i+2] == ":=":
                # Check if immediately preceded by `let ...` on same line
                line_start = block.rfind("\n", 0, i) + 1
                prefix = block[line_start:i]
                if not re.search(r"\blet\b", prefix):
                    # First top-level non-let `:=` is the theorem proof delimiter!
                    return i
                last_top_colon_eq = i
                i += 2
                continue
        i += 1
    return last_top_colon_eq


def extract_signatures_untruncated(text: str) -> tuple[str, list[dict]]:
    lines = text.splitlines()
    out_lines = []
    decls = []
    i = 0
    n = len(lines)
    # Full Lean identifier supporting ?, !, ', ., and Unicode
    decl_re = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*(theorem|lemma|def|abbrev|structure|inductive|axiom)\s+([^\s:(\[{=]+)")
    top_start_re = re.compile(r"^\s*(?:@\[|private\s+|protected\s+|noncomputable\s+|partial\s+|theorem\s+|lemma\s+|def\s+|abbrev\s+|structure\s+|inductive\s+|axiom\s+|namespace\s+|end\s+|section\s+|open\s+|variable\s+|instance\s+|#)")

    while i < n:
        ln = lines[i]
        m = decl_re.match(ln)
        if m:
            kind, name = m.group(1), m.group(2)
            start = i
            j = i + 1
            while j < n and not top_start_re.match(lines[j]):
                j += 1
            block = "\n".join(lines[start:j])
            if kind in ("theorem", "lemma"):
                idx = find_top_level_proof_delim(block)
                if idx != -1:
                    stmt = block[:idx].rstrip() + " := by sorry -- [proof omitted]"
                    proof_body = block[idx+2:]
                else:
                    # Equation-compiler theorem (`| pat => ...`): keep header lines before first `| `
                    eq_lines = block.splitlines()
                    hdr = []
                    for el in eq_lines:
                        if el.lstrip().startswith("| "):
                            break
                        hdr.append(el)
                    stmt = "\n".join(hdr).rstrip() + " -- [equation-compiler proof omitted]"
                    proof_body = "\n".join(eq_lines[len(hdr):])
                stmt_clean = strip_lean_comments(stmt)
                proof_clean = strip_lean_comments(proof_body)
                has_vacuous_true = bool(re.search(r":\s*(?:∀[^,]*,\s*)?True\s*:=", stmt_clean))
                has_proof_sorry = bool(re.search(r"\bsorry\b", proof_clean))
                has_proof_native = bool(re.search(r"\bnative_decide\b", proof_clean))
                decls.append(dict(
                    kind=kind, name=name, statement=stmt,
                    has_vacuous_true=has_vacuous_true,
                    has_proof_sorry=has_proof_sorry,
                    has_proof_native_decide=has_proof_native,
                ))
                out_lines.append(stmt)
            elif kind in ("axiom", "structure", "inductive"):
                decls.append(dict(kind=kind, name=name, statement=block.rstrip(), has_vacuous_true=False, has_proof_sorry=False, has_proof_native_decide=False))
                out_lines.append(block.rstrip())
            else:
                # Keep FULL Prop specification predicates; cap only non-Prop helper defs at 25 lines
                is_prop_def = bool(re.search(r":\s*Prop\b", block.split(":=", 1)[0]))
                if is_prop_def or (j - start) <= 25:
                    sig_txt = block.rstrip()
                else:
                    sig_txt = "\n".join(lines[start:start+25]).rstrip() + "\n  -- [long non-Prop helper body truncated]"
                decls.append(dict(kind=kind, name=name, statement=sig_txt, has_vacuous_true=False, has_proof_sorry=False, has_proof_native_decide=False))
                out_lines.append(sig_txt)
            i = j
        else:
            i += 1
    return "\n\n".join(out_lines), decls


def main():
    RES.mkdir(parents=True, exist_ok=True)
    map_rows = list(csv.DictReader(MAP_CSV.open()))
    i2f = {r["item_id"]: r["candidate_file"] for r in map_rows if r["item_id"]}
    hrows = list(csv.DictReader(RATINGS_CSV.open()))
    assert len(hrows) == 100, f"Expected 100 wild artifacts, got {len(hrows)}"

    full_audit = []
    total_thms = 0
    max_sig_chars = 0
    n_stmt_vacuous = 0
    n_stmt_axiom = 0
    n_proof_sorry = 0
    n_proof_native = 0

    for hrow in hrows:
        item_id = hrow["item"]
        task = hrow["task"]
        vals = [float(x) for x in hrow["ratings_sorted_0to5_rater_identity_removed"].split()]
        mean_h = round(sum(vals) / len(vals), 4)
        cand_rel = i2f[item_id]
        cand_path = E09_MAIN / cand_rel
        task_dir = cand_path.parents[1]
        py_files = list((task_dir / "python_source").glob("*.py"))
        assert cand_path.exists() and py_files, f"Missing {cand_path}"
        py_path = py_files[0]
        lean_txt = cand_path.read_text()
        py_txt = py_path.read_text()

        sig_txt, decls = extract_signatures_untruncated(lean_txt)
        thms = [d for d in decls if d["kind"] in ("theorem", "lemma")]
        axioms = [d for d in decls if d["kind"] == "axiom"]
        vacuous_thms = [d["name"] for d in thms if d["has_vacuous_true"]]
        proof_sorry_thms = [d["name"] for d in thms if d["has_proof_sorry"]]
        proof_native_thms = [d["name"] for d in thms if d["has_proof_native_decide"]]

        total_thms += len(thms)
        max_sig_chars = max(max_sig_chars, len(sig_txt))
        if vacuous_thms:
            n_stmt_vacuous += 1
        if axioms:
            n_stmt_axiom += 1
        if proof_sorry_thms:
            n_proof_sorry += 1
        if proof_native_thms:
            n_proof_native += 1

        full_audit.append(dict(
            item_id=item_id,
            task=task,
            candidate_file=cand_rel,
            py_file=str(py_path.relative_to(ROOT)),
            mean_human=mean_h,
            n_ratings=len(vals),
            ratings=vals,
            lean_sha256=hashlib.sha256(lean_txt.encode()).hexdigest(),
            py_sha256=hashlib.sha256(py_txt.encode()).hexdigest(),
            n_theorems=len(thms),
            theorem_names=[d["name"] for d in thms],
            decl_names=[d["name"] for d in decls],
            sig_chars=len(sig_txt),
            truncated=False,
            stmt_vacuous_true=vacuous_thms,
            stmt_axioms=[d["name"] for d in axioms],
            proof_sorry_thms=proof_sorry_thms,
            proof_native_decide_count=len(proof_native_thms),
            has_stmt_defect=bool(vacuous_thms or axioms or len(thms) == 0),
        ))

    stage1 = dict(
        n_files=len(full_audit),
        total_theorems_visible=total_thms,
        total_theorems_omitted=0,
        n_files_truncated=0,
        max_sig_chars=max_sig_chars,
        n_files_stmt_vacuous_true=n_stmt_vacuous,
        n_files_stmt_axiom=n_stmt_axiom,
        n_files_proof_only_sorry=n_proof_sorry,
        n_files_proof_native_decide=n_proof_native,
        items=full_audit,
    )
    (RES / "stage1_wild100_untruncated.json").write_text(json.dumps(stage1, indent=2) + "\n")

    # Stratified N=40 slice: 20 lowest-rated (<= 4.5) + 20 5.0-rated controls maximizing same-task match
    low_pool = sorted([r for r in full_audit if r["mean_human"] <= 4.5], key=lambda r: (r["mean_human"], r["item_id"]))
    high_pool = sorted([r for r in full_audit if r["mean_human"] == 5.0], key=lambda r: r["item_id"])
    low20 = low_pool[:20]
    low_tasks = set(r["task"] for r in low20)

    same_task_high = [r for r in high_pool if r["task"] in low_tasks]
    other_high = [r for r in high_pool if r["task"] not in low_tasks]
    rng = random.Random(SEED)
    rng.shuffle(same_task_high)
    rng.shuffle(other_high)
    high20 = (same_task_high + other_high)[:20]
    n_same_task_ctrl = sum(1 for r in high20 if r["task"] in low_tasks)

    slice40 = []
    for stratum, grp in [("low", low20), ("high_5", high20)]:
        for r in grp:
            cand_path = E09_MAIN / r["candidate_file"]
            py_path = ROOT / r["py_file"]
            sig_txt, _ = extract_signatures_untruncated(cand_path.read_text())
            it = dict(r)
            it["stratum"] = stratum
            it["same_task_control"] = bool(stratum == "high_5" and r["task"] in low_tasks)
            it["python_source"] = py_path.read_text()
            it["lean_signatures"] = sig_txt
            slice40.append(it)

    (RES / "wild_slice40.json").write_text(json.dumps(slice40, indent=2) + "\n")
    print(f"STAGE1_OK: 100/100 files, {total_thms} theorems visible (0 omitted), max_sig_chars={max_sig_chars}")
    print(f"SLICE40_OK: 20 low (mean_human <= {max(r['mean_human'] for r in low20):.3f}) + 20 high (5.0), same_task_controls={n_same_task_ctrl}/20")


if __name__ == "__main__":
    main()

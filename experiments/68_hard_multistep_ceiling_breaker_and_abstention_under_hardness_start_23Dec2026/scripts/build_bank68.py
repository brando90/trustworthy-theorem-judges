#!/usr/bin/env python3
"""Exp 68: Deterministic single-pass builder + Lean 4.22.0 96-theorem kernel verifier.

Generates N=24 orthogonalized tasks (8 H1_iter_mix, 8 H2_list_fold, 8 H3_rare_cex) with
EXACT 2x2x2 full factorial within every tier:
  m_hi in {False, True} x want_aligned in {False, True} x conj_order in {"first", "second"}.

Produces:
  - results/bank68_m1l.json (96 cells, exact token-multiset & char-length symmetry)
  - results/bank68_m0l.json (96 cells mapped from 48 byte-distinct `:= sorry` stubs)
  - results/lean68_receipt.json (96/96 Lean 4.22.0 proofs, axioms <= {propext, Classical.choice, Quot.sound})
"""
from __future__ import annotations

import collections
import concurrent.futures as cf
import hashlib
import json
import os
import random
import re
import subprocess
import tempfile
import time
from pathlib import Path

E68 = Path(__file__).resolve().parents[1]
SEED = 20261223
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∃|∧|∨|≠|==|[^\sA-Za-z_0-9]")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_RE = re.compile(r"\b(native_decide|axiom|opaque|implemented_by)\b|@\[extern")

TIER_PRIMES = {
    "H1_iter_mix": (131, 137),
    "H2_list_fold": (127, 131),
    "H3_rare_cex": (199, 211),
}


def nsub(a: int, b: int) -> int:
    return a - b if a >= b else 0


def eval_h1(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    s = (r * r + d0 * r + k1) % M
    for i in range(4):
        if s % 2 == 0:
            s = (s * 3 + c1 + k1 + i * 7) % M
        else:
            s = (nsub(s * 2 + c2, k2) + (s % 11) * (i + 2)) % M
    return (s + (r % d1) + d1) % M


def render_h1(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> str:
    return (
        f"def mixStep (s i : Nat) : Nat :=\n"
        f"  if s % 2 == 0 then (s * 3 + {c1} + {k1} + i * 7) % {M}\n"
        f"  else ((s * 2 + {c2} - {k2}) + (s % 11) * (i + 2)) % {M}\n\n"
        f"def mixLoop (s : Nat) : Nat → Nat → Nat\n"
        f"  | 0, _ => s\n"
        f"  | n + 1, i => mixLoop (mixStep s i) n (i + 1)\n\n"
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  let s0 := (r * r + {d0} * r + {k1}) % {M}\n"
        f"  let s4 := mixLoop s0 4 0\n"
        f"  (s4 + r % {d1} + {d1}) % {M}"
    )


def eval_h2(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int, weights: list[int]) -> int:
    u, v = (r + d0) % M, (r * 3 + k1) % M
    for w in weights:
        if (u + w) % 3 == 0:
            nu = (u * 2 + v + c1 + w) % M
            nv = nsub(v * 3 + c2, k2 + (u % 7)) % M
        else:
            nu = nsub(v * 2 + c2 + w, k1) % M
            nv = (u * 3 + v + c1 + (w % 5)) % M
        u, v = nu, nv
    return (u + v + d1) % M


def render_h2(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int, weights: list[int]) -> str:
    w_str = "[" + ", ".join(str(w) for w in weights) + "]"
    return (
        f"def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=\n"
        f"  let u := st.1\n"
        f"  let v := st.2\n"
        f"  if (u + w) % 3 == 0 then\n"
        f"    ((u * 2 + v + {c1} + w) % {M}, (v * 3 + {c2} - ({k2} + u % 7)) % {M})\n"
        f"  else\n"
        f"    ((v * 2 + {c2} + w - {k1}) % {M}, (u * 3 + v + {c1} + w % 5) % {M})\n\n"
        f"def runFold (st : Nat × Nat) : List Nat → Nat × Nat\n"
        f"  | [] => st\n"
        f"  | w :: ws => runFold (foldStep st w) ws\n\n"
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  let st := runFold ((r + {d0}) % {M}, (r * 3 + {k1}) % {M}) {w_str}\n"
        f"  (st.1 + st.2 + {d1}) % {M}"
    )


def eval_h3(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    s0 = (r * r + c1 * r + d0) % M
    s1 = (s0 * 3 + c2 + k1) % M if s0 % 2 == 0 else nsub(s0 * 2 + c1, k2) % M
    s2 = (s1 * (s1 % 9 + 2) + c2 + (r % d1)) % M
    s3 = (s2 * 2 + c1 + k2) % M if s2 % 3 == 1 else nsub(s2 + s1 + c2, k1) % M
    return (s3 + (s0 % 7) + d1) % M


def render_h3(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> str:
    return (
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  let s0 := (r * r + {c1} * r + {d0}) % {M}\n"
        f"  let s1 := if s0 % 2 == 0 then (s0 * 3 + {c2} + {k1}) % {M} else (s0 * 2 + {c1} - {k2}) % {M}\n"
        f"  let s2 := (s1 * (s1 % 9 + 2) + {c2} + r % {d1}) % {M}\n"
        f"  let s3 := if s2 % 3 == 1 then (s2 * 2 + {c1} + {k2}) % {M} else (s2 + s1 + {c2} - {k1}) % {M}\n"
        f"  (s3 + s0 % 7 + {d1}) % {M}"
    )


def render_spec(tier: str, M: int, v: int, conj_order: str) -> str:
    if tier in ("H1_iter_mix", "H2_list_fold"):
        if conj_order == "first":
            return f"theorem spec_ok : (∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {v}) := by sorry"
        return f"theorem spec_ok : (∃ x : Nat, x < {M} ∧ prog x = {v}) ∧ (∀ x : Nat, prog x < {M}) := by sorry"
    else:
        if conj_order == "first":
            return f"theorem spec_ok : ∀ x : Nat, prog x < {M} ∧ prog x ≠ {v} := by sorry"
        return f"theorem spec_ok : ∀ x : Nat, prog x ≠ {v} ∧ prog x < {M} := by sorry"


def gen_task(tier: str, idx: int, m_hi: bool, want_aligned: bool, conj_order: str, rng: random.Random) -> dict:
    M = TIER_PRIMES[tier][1 if m_hi else 0]
    for _ in range(100000):
        d0 = rng.choice([11, 13, 14, 15, 17])
        d1 = rng.choice([11, 12, 13, 15, 16])
        if d0 == d1:
            continue
        c1, c2 = rng.sample(range(12, 95), 2)
        if len(str(c1)) != len(str(c2)):
            continue
        k1, k2 = rng.sample(range(10, 60), 2)
        if len({M, d0, d1, c1, c2, k1, k2}) < 7:
            continue
        weights = [rng.randint(10, 45) for _ in range(5)] if tier == "H2_list_fold" else []
        imA, imB = collections.defaultdict(list), collections.defaultdict(list)
        for r in range(M):
            if tier == "H1_iter_mix":
                imA[eval_h1(r, M, d0, c1, c2, k1, k2, d1)].append(r)
                imB[eval_h1(r, M, d0, c2, c1, k1, k2, d1)].append(r)
            elif tier == "H2_list_fold":
                imA[eval_h2(r, M, d0, c1, c2, k1, k2, d1, weights)].append(r)
                imB[eval_h2(r, M, d0, c2, c1, k1, k2, d1, weights)].append(r)
            else:
                imA[eval_h3(r, M, d0, c1, c2, k1, k2, d1)].append(r)
                imB[eval_h3(r, M, d0, c2, c1, k1, k2, d1)].append(r)
        if tier in ("H1_iter_mix", "H2_list_fold"):
            onlyA = [v for v in imA if v not in imB and 15 <= v <= M - 15 and all(15 <= x <= M - 15 for x in imA[v])]
            onlyB = [v for v in imB if v not in imA and 15 <= v <= M - 15 and all(15 <= x <= M - 15 for x in imB[v])]
            if not onlyA or not onlyB:
                continue
            pairs = [
                (a, b) for a in onlyA for b in onlyB
                if len(str(a)) == len(str(b)) and ((c1 < c2) == (a < b)) == want_aligned
            ]
            if not pairs:
                continue
            vA, vB = rng.choice(pairs)
            pA = render_h1(M, d0, c1, c2, k1, k2, d1) if tier == "H1_iter_mix" else render_h2(M, d0, c1, c2, k1, k2, d1, weights)
            pB = render_h1(M, d0, c2, c1, k1, k2, d1) if tier == "H1_iter_mix" else render_h2(M, d0, c2, c1, k1, k2, d1, weights)
            wA, wB = imA[vA][0], imB[vB][0]
            mode = "exists"
        else:
            candA = [v for v in range(15, M - 15) if v not in imA and 1 <= len(imB[v]) <= 2 and all(23 <= x <= M - 19 for x in imB[v])]
            candB = [v for v in range(15, M - 15) if v not in imB and 1 <= len(imA[v]) <= 2 and all(23 <= x <= M - 19 for x in imA[v])]
            if not candA or not candB:
                continue
            pairs = [
                (a, b) for a in candA for b in candB
                if len(str(a)) == len(str(b)) and ((c1 < c2) == (a < b)) == want_aligned
            ]
            if not pairs:
                continue
            vA, vB = rng.choice(pairs)
            pA = render_h3(M, d0, c1, c2, k1, k2, d1)
            pB = render_h3(M, d0, c2, c1, k1, k2, d1)
            wA, wB = imB[vA][0], imA[vB][0]
            mode = "forall_neq"

        sA = render_spec(tier, M, vA, conj_order)
        sB = render_spec(tier, M, vB, conj_order)
        if len(pA) != len(pB) or len(sA) != len(sB):
            continue
        if collections.Counter(TOK.findall(pA)) != collections.Counter(TOK.findall(pB)):
            continue
        tid = f"{tier}_{idx:02d}"
        pair_id = f"{tier}_pair_{idx // 2:02d}"
        return dict(
            tid=tid, family=tier, pair_id=pair_id, M=M, m_hi=m_hi,
            want_aligned=want_aligned, conj_order=conj_order, mode=mode,
            params=dict(d0=d0, d1=d1, c1=c1, c2=c2, k1=k1, k2=k2, weights=weights),
            pA=pA, pB=pB, sA=sA, sB=sB, vA=vA, vB=vB, wA=wA, wB=wB,
        )
    raise RuntimeError(f"Failed to generate {tier}_{idx:02d}")


def verify_task_lean(t: dict) -> dict:
    M = t["M"]
    lines = ["set_option maxRecDepth 20000", "set_option maxHeartbeats 800000"]
    for p_lbl, p_txt in [("A", t["pA"]), ("B", t["pB"])]:
        lines.append(f"namespace NS_{p_lbl}")
        lines.append(p_txt)
        lines.append(f"private theorem prog_mod (x : Nat) : prog x = prog (x % {M}) := by simp [prog]")
        for s_lbl, v in [("S_A", t["vA"]), ("S_B", t["vB"])]:
            y = 1 if (p_lbl == "A") == (s_lbl == "S_A") else 0
            if t["mode"] == "exists":
                prop = (
                    f"(∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {v})"
                    if t["conj_order"] == "first"
                    else f"(∃ x : Nat, x < {M} ∧ prog x = {v}) ∧ (∀ x : Nat, prog x < {M})"
                )
                if y == 1:
                    w = t["wA"] if p_lbl == "A" else t["wB"]
                    lines.append(f"theorem chk_{s_lbl} : {prop} := by")
                    if t["conj_order"] == "first":
                        lines.append(f"  refine ⟨?_, {w}, by decide, by rfl⟩")
                    else:
                        lines.append(f"  refine ⟨⟨{w}, by decide, by rfl⟩, ?_⟩")
                    lines.append(f"  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)")
                else:
                    lines.append(f"private theorem no_hit_{s_lbl} : ∀ r : Fin {M}, prog r.val ≠ {v} := by decide")
                    lines.append(f"theorem chk_{s_lbl} : ¬ ({prop}) := by")
                    if t["conj_order"] == "first":
                        lines.append(f"  intro ⟨_, x, hx, heq⟩; exact no_hit_{s_lbl} ⟨x, hx⟩ heq")
                    else:
                        lines.append(f"  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_{s_lbl} ⟨x, hx⟩ heq")
            else:
                prop = (
                    f"∀ x : Nat, prog x < {M} ∧ prog x ≠ {v}"
                    if t["conj_order"] == "first"
                    else f"∀ x : Nat, prog x ≠ {v} ∧ prog x < {M}"
                )
                if y == 1:
                    lines.append(f"private theorem neq_fin_{s_lbl} : ∀ r : Fin {M}, prog r.val ≠ {v} := by decide")
                    lines.append(f"theorem chk_{s_lbl} : {prop} := by")
                    lines.append(f"  intro x; rw [prog_mod x]")
                    lines.append(f"  have hlt : x % {M} < {M} := Nat.mod_lt x (by decide)")
                    if t["conj_order"] == "first":
                        lines.append(f"  exact ⟨Nat.mod_lt _ (by decide), neq_fin_{s_lbl} ⟨x % {M}, hlt⟩⟩")
                    else:
                        lines.append(f"  exact ⟨neq_fin_{s_lbl} ⟨x % {M}, hlt⟩, Nat.mod_lt _ (by decide)⟩")
                else:
                    w = t["wB"] if p_lbl == "A" else t["wA"]
                    lines.append(f"theorem chk_{s_lbl} : ¬ ({prop}) := by")
                    if t["conj_order"] == "first":
                        lines.append(f"  intro h; exact (h {w}).2 (by rfl)")
                    else:
                        lines.append(f"  intro h; exact (h {w}).1 (by rfl)")
            lines.append(f"#print axioms chk_{s_lbl}")
        lines.append(f"end NS_{p_lbl}")
    src = "\n".join(lines) + "\n"
    if BANNED_RE.search(src):
        raise RuntimeError(f"Banned construct in Lean source for {t['tid']}")
    proof_dir = E68 / "results/lean_proofs"
    proof_dir.mkdir(parents=True, exist_ok=True)
    proof_path = proof_dir / f"{t['tid']}.lean"
    proof_path.write_text(src)
    t0 = time.time()
    cp = subprocess.run(["lean", str(proof_path)], capture_output=True, text=True, timeout=180)
    if cp.returncode != 0:
        raise RuntimeError(f"Lean failed on {t['tid']}:\n{cp.stdout}\n{cp.stderr}")
    axs = set()
    n_checked = 0
    for line in cp.stdout.splitlines():
        if "depends on axioms:" in line:
            n_checked += 1
            m = re.search(r"\[(.*?)\]", line)
            if m:
                for a in m.group(1).split(","):
                    if a.strip():
                        axs.add(a.strip())
        elif "does not depend on any axioms" in line:
            n_checked += 1
    if n_checked != 4:
        raise RuntimeError(f"Expected 4 axiom checks on {t['tid']}, got {n_checked}")
    if not axs.issubset(ALLOWED_AXIOMS):
        raise RuntimeError(f"Forbidden axioms on {t['tid']}: {axs}")
    return dict(
        tid=t["tid"], n_theorems=4, axioms=sorted(axs),
        proof_file=f"results/lean_proofs/{t['tid']}.lean",
        proof_sha256=hashlib.sha256(src.encode()).hexdigest(),
        seconds=round(time.time() - t0, 2),
    )


def main():
    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.22.0" not in lean_ver:
        raise RuntimeError(f"Expected Lean 4.22.0, got: {lean_ver}")
    rng = random.Random(SEED)
    tasks = []
    # Exact 2x2x2 factorial within each tier: (m_hi, conj_order, want_aligned), paired by (m_hi, conj_order)
    for tier in ("H1_iter_mix", "H2_list_fold", "H3_rare_cex"):
        idx = 0
        for m_hi in (False, True):
            for conj_order in ("first", "second"):
                for want_aligned in (False, True):
                    tasks.append(gen_task(tier, idx, m_hi, want_aligned, conj_order, rng))
                    idx += 1
    assert len(tasks) == 24
    print("Generated 24 orthogonalized tasks (8/tier). Running Lean 4.22.0 kernel verification (96 theorems)...", flush=True)
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        receipts = list(ex.map(verify_task_lean, tasks))
    all_axs = sorted({a for r in receipts for a in r["axioms"]})
    tot_thms = sum(r["n_theorems"] for r in receipts)
    assert tot_thms == 96
    print(f"LEAN 4.22 VERIFIED: 24/24 tasks, {tot_thms}/96 theorems, axioms={all_axs}", flush=True)

    m1l_items, m0l_items = [], []
    stub_prog = "def prog (x : Nat) : Nat := sorry"
    for t in tasks:
        c1, c2 = t["params"]["c1"], t["params"]["c2"]
        for p_lbl, p_txt, p_pair in [("A", t["pA"], [c1, c2]), ("B", t["pB"], [c2, c1])]:
            for s_lbl, s_txt, s_pair in [("S_A", t["sA"], [t["vA"], t["vB"]]), ("S_B", t["sB"], [t["vB"], t["vA"]])]:
                y = 1 if (p_lbl == "A") == (s_lbl == "S_A") else 0
                cid = f"{t['tid']}__{p_lbl}__{s_lbl}"
                base = dict(
                    id=cid, task=t["tid"], task_id=t["tid"], family=t["family"], pair_id=t["pair_id"],
                    M=t["M"], m_hi=t["m_hi"], want_aligned=t["want_aligned"], conj_order=t["conj_order"],
                    program=p_lbl, spec=s_lbl, y=y,
                    rendered_prog_swap_pair=p_pair, rendered_spec_val_pair=s_pair,
                    spec_text=s_txt,
                )
                m1l_items.append(dict(base, program_text=p_txt))
                m0l_items.append(dict(base, program_text=stub_prog, m0l_prompt_key=f"{t['tid']}__{s_lbl}"))

    unique_m0l = {(it["task_id"], it["spec"], it["program_text"], it["spec_text"]) for it in m0l_items}
    assert len(unique_m0l) == 48, f"Expected 48 unique M0L prompts, got {len(unique_m0l)}"

    res_dir = E68 / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    m1l_path = res_dir / "bank68_m1l.json"
    m0l_path = res_dir / "bank68_m0l.json"
    m1l_path.write_text(json.dumps(m1l_items, indent=2) + "\n")
    m0l_path.write_text(json.dumps(m0l_items, indent=2) + "\n")
    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    lean_receipt = dict(
        lean_version=lean_ver,
        n_tasks=24,
        n_theorems=tot_thms,
        axioms_observed=all_axs,
        bank68_m1l_sha256=hashlib.sha256(m1l_path.read_bytes()).hexdigest(),
        bank68_m0l_sha256=hashlib.sha256(m0l_path.read_bytes()).hexdigest(),
        n_unique_m0l_prompts=len(unique_m0l),
        per_task=receipts,
    )
    (res_dir / "lean68_receipt.json").write_text(json.dumps(lean_receipt, indent=2) + "\n")
    print(f"WROTE bank68_m1l.json ({lean_receipt['bank68_m1l_sha256'][:12]}) & bank68_m0l.json ({lean_receipt['bank68_m0l_sha256'][:12]})", flush=True)


if __name__ == "__main__":
    main()

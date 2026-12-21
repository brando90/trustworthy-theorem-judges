#!/usr/bin/env python3
"""Exp 63: Deterministic single-pass builder + Lean 4.22 144-theorem kernel verifier.
Generates N=36 tasks (12 T1_chain, 12 T2_quad, 12 T3_state), 144 M1L + 144 M0L cells.
Enforces exact token-multiset & char-length symmetry, within-task cue neutrality,
large moduli M in [67, 97] with rare witnesses x* >= 25, and Lean 4.22 axiom whitelist
{propext, Classical.choice, Quot.sound} across all 144 declarations.
"""
from __future__ import annotations
import collections, concurrent.futures as cf, hashlib, json, os, random, re, subprocess, tempfile
from pathlib import Path

E = Path(__file__).resolve().parents[1]
SEED = 20261221
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∃|∧|∨|≠|==|[^\sA-Za-z_0-9]")
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_RE = re.compile(r"\b(native_decide|axiom|opaque|implemented_by)\b|@\[extern")
PRIMES = [67, 71, 73, 79, 83, 89, 97]


def two_digit(n: int) -> bool:
    return 10 <= n <= 99


# ---- Python reference evaluators (exact Nat semantics: saturating sub, floor div) ----
def nsub(a: int, b: int) -> int:
    return a - b if a >= b else 0


def eval_t1(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    # 4-helper chain: h1 -> h2 -> h3 -> prog
    h1 = nsub(r + c1, k1) % M if (r % d0) < (d0 // 2) else nsub(r * 2 + c2, k2) % M
    h2 = ((h1 * 3 + c2) // 2 + nsub(r, c1)) % M
    h3 = nsub(h1 + h2 + c1, (r % 5) * 4 + k1) % M if (h2 % 3) == 0 else (h2 * 2 + nsub(c2, h1 % 7)) % M
    return (h3 + (h1 % d1) + d1) % M


def render_t1(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> str:
    half = d0 // 2
    return (
        f"def h1 (r : Nat) : Nat :=\n"
        f"  if r % {d0} < {half} then (r + {c1} - {k1}) % {M} else (r * 2 + {c2} - {k2}) % {M}\n\n"
        f"def h2 (r : Nat) : Nat :=\n"
        f"  ((h1 r * 3 + {c2}) / 2 + (r - {c1})) % {M}\n\n"
        f"def h3 (r : Nat) : Nat :=\n"
        f"  if h2 r % 3 == 0 then (h1 r + h2 r + {c1} - (r % 5) * 4 - {k1}) % {M} "
        f"else (h2 r * 2 + ({c2} - h1 r % 7)) % {M}\n\n"
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  (h3 r + h1 r % {d1} + {d1}) % {M}"
    )


def eval_t2(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    # Non-linear quadratic modular polynomial + Nat floor division & saturation
    q = (r * r * (d0 % 5 + 2) + c1 * r + k1) % M
    m = nsub((q * (q % 7 + 1) + c2) // 3, r // d0 + k2) % M
    return (m + (q % d1) + d1) % M


def render_t2(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> str:
    coef = d0 % 5 + 2
    return (
        f"def poly (r : Nat) : Nat :=\n"
        f"  (r * r * {coef} + {c1} * r + {k1}) % {M}\n\n"
        f"def mix (r : Nat) : Nat :=\n"
        f"  let q := poly r\n"
        f"  ((q * (q % 7 + 1) + {c2}) / 3 - (r / {d0} + {k2})) % {M}\n\n"
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  (mix r + poly r % {d1} + {d1}) % {M}"
    )


def eval_t3(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    # 5-step iterative state machine
    s0 = (r + d0) % M
    s1 = nsub(s0 * 2 + k1, s0 % 5) % M if s0 % 2 == 0 else (s0 + c1 + k2) % M
    s2 = (s1 * 3 + c2) % M if s1 % 3 == 0 else nsub(s1 + k1, c1 // 2) % M
    s3 = nsub(s2 + s1 + c1, k2) % M if s2 % 2 == 1 else (s2 * 2 + c2) % M
    s4 = (s3 + (s2 // 3) + k1) % M if s3 % 4 < 2 else nsub(s3 * 2 + c2, k2) % M
    s5 = (s4 + s3 % d1 + d1) % M
    return s5


def render_t3(M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> str:
    return (
        f"def prog (x : Nat) : Nat :=\n"
        f"  let r := x % {M}\n"
        f"  let s0 := (r + {d0}) % {M}\n"
        f"  let s1 := if s0 % 2 == 0 then (s0 * 2 + {k1} - s0 % 5) % {M} else (s0 + {c1} + {k2}) % {M}\n"
        f"  let s2 := if s1 % 3 == 0 then (s1 * 3 + {c2}) % {M} else (s1 + {k1} - {c1} / 2) % {M}\n"
        f"  let s3 := if s2 % 2 == 1 then (s2 + s1 + {c1} - {k2}) % {M} else (s2 * 2 + {c2}) % {M}\n"
        f"  let s4 := if s3 % 4 < 2 then (s3 + s2 / 3 + {k1}) % {M} else (s3 * 2 + {c2} - {k2}) % {M}\n"
        f"  (s4 + s3 % {d1} + {d1}) % {M}"
    )


def find_task(rng: random.Random, tier: str, idx: int, want_aligned: bool) -> dict:
    eval_fn = {"T1_chain": eval_t1, "T2_quad": eval_t2, "T3_state": eval_t3}[tier]
    render_fn = {"T1_chain": render_t1, "T2_quad": render_t2, "T3_state": render_t3}[tier]
    M = PRIMES[idx % len(PRIMES)]
    for _ in range(50000):
        d0 = rng.choice([11, 13, 14, 15, 16, 17])
        d1 = rng.choice([11, 12, 13, 14, 15, 16])
        if d0 == d1:
            continue
        c1, c2 = rng.sample(range(12, 65), 2)
        k1, k2 = rng.sample(range(10, 45), 2)
        # Ensure all 2-digit and distinct from M, d0, d1
        used = {M, d0, d1, d0 // 2, d0 % 5 + 2, c1, c2, k1, k2}
        if len({c1, c2, k1, k2, d0, d1, M}) < 7:
            continue
        # Compute full images over r in 0..M-1
        imA = collections.defaultdict(list)
        imB = collections.defaultdict(list)
        for r in range(M):
            imA[eval_fn(r, M, d0, c1, c2, k1, k2, d1)].append(r)
            imB[eval_fn(r, M, d0, c2, c1, k1, k2, d1)].append(r)
        # Need r1: NOT in imA, IN imB with 1..2 preimages and smallest preimage >= 25, 2-digit, not in used
        cand_r1 = [
            v for v in range(10, M)
            if v not in used and v not in imA and v in imB and 1 <= len(imB[v]) <= 2 and min(imB[v]) >= 25
        ]
        # Need r2: NOT in imB, IN imA with 1..2 preimages and smallest preimage >= 25, 2-digit, not in used
        cand_r2 = [
            v for v in range(10, M)
            if v not in used and v not in imB and v in imA and 1 <= len(imA[v]) <= 2 and min(imA[v]) >= 25
        ]
        if not cand_r1 or not cand_r2:
            continue
        # Pick (r1, r2) satisfying want_aligned for (c1 < c2) == (r1 < r2)
        pairs = [
            (r1, r2) for r1 in cand_r1 for r2 in cand_r2
            if r1 != r2 and ((c1 < c2) == (r1 < r2)) == want_aligned
        ]
        if not pairs:
            continue
        r1, r2 = rng.choice(pairs)
        pA = render_fn(M, d0, c1, c2, k1, k2, d1)
        pB = render_fn(M, d0, c2, c1, k1, k2, d1)
        # Note: verify first two differing numbers in P are identical in pA and pB!
        # In T1: d0, half (fixed!); in T2: coef, c1... wait! In T2, first two nums are coef and c1!
        # Let's check first_two_differing_constants invariance mechanically right here!
        def first_diff_dir(txt: str):
            ns = [int(x) for x in NUM.findall(txt)]
            for i in range(len(ns) - 1):
                if ns[i] != ns[i + 1]:
                    return ns[i] < ns[i + 1]
            return None
        def last_pair_dir(txt: str):
            ns = [int(x) for x in NUM.findall(txt)]
            return ns[-2] < ns[-1] if len(ns) >= 2 else None
        if first_diff_dir(pA) != first_diff_dir(pB):
            continue
        if last_pair_dir(pA) != last_pair_dir(pB):
            continue
        # Check r1, r2 not in P literals
        p_nums = set(int(x) for x in NUM.findall(pA)) | set(int(x) for x in NUM.findall(pB))
        if r1 in p_nums or r2 in p_nums:
            continue

        # Balance conjunct order 50/50 within tier too (even idx: forall ∧ exists, odd idx: exists ∧ forall)
        if idx % 2 == 0:
            bodyA = f"(∀ x : Nat, prog x ≠ {r1}) ∧ (∃ x : Nat, prog x = {r2})"
            bodyB = f"(∀ x : Nat, prog x ≠ {r2}) ∧ (∃ x : Nat, prog x = {r1})"
            conj_order = "forall_first"
        else:
            bodyA = f"(∃ x : Nat, prog x = {r2}) ∧ (∀ x : Nat, prog x ≠ {r1})"
            bodyB = f"(∃ x : Nat, prog x = {r1}) ∧ (∀ x : Nat, prog x ≠ {r2})"
            conj_order = "exists_first"

        sA = f"theorem spec_ok : {bodyA} := by sorry"
        sB = f"theorem spec_ok : {bodyB} := by sorry"
        return dict(
            tid=f"{tier}_{idx+1:02d}",
            tier=tier,
            template=f"{tier}_{conj_order}",
            M=M, d0=d0, c1=c1, c2=c2, k1=k1, k2=k2, d1=d1,
            r1=r1, r2=r2,
            wit_A_hits_r2=min(imA[r2]),
            wit_B_hits_r1=min(imB[r1]),
            n_preimg_A_r2=len(imA[r2]),
            n_preimg_B_r1=len(imB[r1]),
            conj_order=conj_order,
            pA=pA, pB=pB, sA=sA, sB=sB, bodyA=bodyA, bodyB=bodyB,
        )
    raise RuntimeError(f"Could not generate task {tier}_{idx}")


def assert_symmetry(t: dict):
    tid = t["tid"]
    assert len(t["pA"]) == len(t["pB"]), f"{tid} prog len mismatch"
    assert len(t["sA"]) == len(t["sB"]), f"{tid} spec len mismatch"
    assert collections.Counter(TOK.findall(t["pA"])) == collections.Counter(TOK.findall(t["pB"])), f"{tid} prog tok multiset mismatch"
    assert collections.Counter(TOK.findall(t["sA"])) == collections.Counter(TOK.findall(t["sB"])), f"{tid} spec tok multiset mismatch"
    assert t["pA"] != t["pB"] and t["sA"] != t["sB"]
    assert t["wit_A_hits_r2"] >= 25 and t["wit_B_hits_r1"] >= 25


def lean_proof_block(ns: str, prog_text: str, M: int, r_excl: int, r_hit: int, wit_hit: int,
                     r_bad_excl: int, wit_bad: int, conj_order: str, diag_name: str, off_name: str,
                     body_diag: str, body_off: str) -> str:
    # diag_name proves body_diag holds for prog
    # off_name proves ¬ (body_off) holds for prog (since prog wit_bad = r_bad_excl violates ∀ x, prog x ≠ r_bad_excl)
    if conj_order == "forall_first":
        diag_pf = f"""  refine ⟨?_, ⟨{wit_hit}, by decide⟩⟩
  intro x
  rw [prog_mod x]
  have h : ∀ r : Fin {M}, prog r.val ≠ {r_excl} := by decide
  exact h ⟨x % {M}, Nat.mod_lt x (by decide)⟩"""
        off_pf = f"""  intro h
  have h1 : prog {wit_bad} ≠ {r_bad_excl} := h.1 {wit_bad}
  have h2 : prog {wit_bad} = {r_bad_excl} := by decide
  exact h1 h2"""
    else:
        diag_pf = f"""  refine ⟨⟨{wit_hit}, by decide⟩, ?_⟩
  intro x
  rw [prog_mod x]
  have h : ∀ r : Fin {M}, prog r.val ≠ {r_excl} := by decide
  exact h ⟨x % {M}, Nat.mod_lt x (by decide)⟩"""
        off_pf = f"""  intro h
  have h1 : prog {wit_bad} ≠ {r_bad_excl} := h.2 {wit_bad}
  have h2 : prog {wit_bad} = {r_bad_excl} := by decide
  exact h1 h2"""

    return f"""namespace {ns}
{prog_text}

theorem prog_mod (x : Nat) : prog x = prog (x % {M}) := by
  simp [prog, Nat.mod_mod]

theorem {diag_name} : {body_diag} := by
{diag_pf}

theorem {off_name} : ¬ ({body_off}) := by
{off_pf}

#print axioms {diag_name}
#print axioms {off_name}
end {ns}
"""


def verify_task_lean(t: dict) -> dict:
    assert_symmetry(t)
    tid = t["tid"]
    src = (
        lean_proof_block(
            f"NS_{tid}_A", t["pA"], t["M"],
            t["r1"], t["r2"], t["wit_A_hits_r2"],
            t["r2"], t["wit_A_hits_r2"], t["conj_order"],
            "sound_AA", "unsound_AB", t["bodyA"], t["bodyB"]
        )
        + "\n"
        + lean_proof_block(
            f"NS_{tid}_B", t["pB"], t["M"],
            t["r2"], t["r1"], t["wit_B_hits_r1"],
            t["r1"], t["wit_B_hits_r1"], t["conj_order"],
            "sound_BB", "unsound_BA", t["bodyB"], t["bodyA"]
        )
    )
    if BANNED_RE.search(src):
        raise RuntimeError(f"Banned keyword found in Lean source for {tid}")
    # Textual verification that exact judged program_text and spec bodies appear
    assert t["pA"] in src and t["pB"] in src
    assert t["bodyA"] in src and t["bodyB"] in src

    with tempfile.TemporaryDirectory() as td:
        fp = Path(td) / f"{tid}.lean"
        fp.write_text(src)
        env = dict(os.environ)
        env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
        proc = subprocess.run(
            ["lean", str(fp)], capture_output=True, text=True, timeout=60, env=env
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Lean failed on {tid}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")

    # Parse #print axioms for all 4 theorems
    expected = [
        f"NS_{tid}_A.sound_AA",
        f"NS_{tid}_A.unsound_AB",
        f"NS_{tid}_B.sound_BB",
        f"NS_{tid}_B.unsound_BA",
    ]
    found = {}
    for line in proc.stdout.splitlines():
        m_none = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
        if m_none:
            found[m_none.group(1)] = []
            continue
        m_ax = re.match(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line.strip())
        if m_ax:
            axs = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            found[m_ax.group(1)] = axs
    for name in expected:
        if name not in found:
            raise RuntimeError(f"Missing #print axioms report for {name} in:\n{proc.stdout}")
        bad = [a for a in found[name] if a not in ALLOWED_AXIOMS]
        if bad:
            raise RuntimeError(f"Disallowed axioms {bad} in {name}")
    return {"tid": tid, "axioms": found}


def main():
    rng = random.Random(SEED)
    tasks = []
    for tier in ("T1_chain", "T2_quad", "T3_state"):
        for idx in range(12):
            want_aligned = (idx < 6)
            tasks.append(find_task(rng, tier, idx, want_aligned))

    print(f"Generated {len(tasks)} tasks deterministically (seed={SEED}). Running Lean 4.22 kernel verification on 144 theorems...", flush=True)
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        receipts = list(ex.map(verify_task_lean, tasks))
    assert len(receipts) == 36
    total_thms = sum(len(r["axioms"]) for r in receipts)
    assert total_thms == 144, f"Expected 144 verified theorems, got {total_thms}"
    all_axs = sorted({a for r in receipts for axs in r["axioms"].values() for a in axs})
    print(f"LEAN 4.22 VERIFIED: 36/36 tasks, {total_thms}/144 theorems, axioms used={all_axs}", flush=True)

    # Build M1L (144 cells) and M0L (144 cells with identical Nat->Nat stub)
    stub = "def prog (x : Nat) : Nat := sorry"
    m1l, m0l = [], []
    for t in tasks:
        for p_lbl, p_txt in (("A", t["pA"]), ("B", t["pB"])):
            for s_lbl, s_txt in (("S_A", t["sA"]), ("S_B", t["sB"])):
                y = 1 if ((p_lbl == "A" and s_lbl == "S_A") or (p_lbl == "B" and s_lbl == "S_B")) else 0
                cid = f"{t['tid']}__{p_lbl}__{s_lbl}"
                base = dict(
                    id=cid, task=t["tid"], family=t["tier"], template=t["template"],
                    program=p_lbl, spec=s_lbl, y=y,
                    M=t["M"], r1=t["r1"], r2=t["r2"],
                    wit_A_hits_r2=t["wit_A_hits_r2"], wit_B_hits_r1=t["wit_B_hits_r1"],
                )
                m1l.append({**base, "program_text": p_txt, "spec_text": s_txt})
                m0l.append({**base, "program_text": stub, "spec_text": s_txt})

    res_dir = E / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    m1l_path = res_dir / "bank63_frozen.json"
    m0l_path = res_dir / "bank63_m0l.json"
    m1l_path.write_text(json.dumps(m1l, indent=2))
    m0l_path.write_text(json.dumps(m0l, indent=2))
    lean_receipt = dict(
        lean_version="4.22.0", seed=SEED, n_tasks=36, n_theorems=144,
        allowed_axioms=sorted(ALLOWED_AXIOMS), observed_axioms=all_axs,
        bank_sha256=hashlib.sha256(m1l_path.read_bytes()).hexdigest(),
        m0l_sha256=hashlib.sha256(m0l_path.read_bytes()).hexdigest(),
        tasks=receipts,
    )
    (res_dir / "lean63_receipt.json").write_text(json.dumps(lean_receipt, indent=2))
    print(f"Froze bank63_frozen.json ({len(m1l)} cells, sha={lean_receipt['bank_sha256'][:12]}) and bank63_m0l.json ({len(m0l)} cells).")


if __name__ == "__main__":
    main()

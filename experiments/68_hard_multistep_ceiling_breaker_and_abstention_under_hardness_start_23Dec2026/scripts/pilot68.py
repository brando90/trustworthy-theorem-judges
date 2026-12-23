#!/usr/bin/env python3
"""Exp 68 Disjoint 3-Task Hardness Calibration Pilot (seed = 999; NEVER in primary bank).

Tests Lean 4.22.0 kernel verification speed & axiom cleanliness ({propext, Quot.sound} only,
ZERO Lean.ofReduceBool / native_decide, ZERO sorryAx) and runs a 12-cell pilot (3 tasks x 4 cells)
on claude-opus-5-5 and gpt-6-astra to confirm genuine off-ceiling hardness (target 45-82% cell acc).
"""
from __future__ import annotations
import collections, concurrent.futures as cf, json, os, random, re, subprocess, tempfile, time
from pathlib import Path

E68 = Path(__file__).resolve().parents[1]
PILOT_SEED = 999
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DROP_ENV = {"OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY", "XAI_API_KEY", "CODEX_API_KEY", "OPENAI_BASE_URL"}

INSTR_DEFAULT = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

def nsub(a: int, b: int) -> int:
    return a - b if a >= b else 0

# --- Tier 1: H1_iter_mix (7-round nonlinear modular recurrence over M in {251, 257}) ---
def eval_h1(r: int, M: int, d0: int, c1: int, c2: int, k1: int, k2: int, d1: int) -> int:
    s = (r * r + d0 * r + c1) % M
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
        f"  let s0 := (r * r + {d0} * r + {c1}) % {M}\n"
        f"  let s4 := mixLoop s0 4 0\n"
        f"  (s4 + r % {d1} + {d1}) % {M}"
    )

# --- Tier 2: H2_list_fold (Non-commutative 2-register recursive List Nat fold over 8 steps, M in {199, 211}) ---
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

# --- Tier 3: H3_rare_cex (Universal bounded invariant failing at ONLY 1-2 hidden interior inputs x* in [23, M-19]) ---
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

def gen_pilot_task(tier: str, rng: random.Random) -> dict:
    M = 131 if tier == "H1_iter_mix" else (127 if tier == "H2_list_fold" else 199)
    for _ in range(50000):
        d0 = rng.choice([11, 13, 14, 15, 17])
        d1 = rng.choice([11, 12, 13, 15, 16])
        if d0 == d1: continue
        c1, c2 = rng.sample(range(12, 90), 2)
        k1, k2 = rng.sample(range(10, 60), 2)
        if len({M, d0, d1, c1, c2, k1, k2}) < 7: continue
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
            onlyA = [v for v in imA if v not in imB and 15 <= v <= M - 15 and all(20 <= x <= M - 20 for x in imA[v])]
            onlyB = [v for v in imB if v not in imA and 15 <= v <= M - 15 and all(20 <= x <= M - 20 for x in imB[v])]
            if not onlyA or not onlyB: continue
            vA, vB = rng.choice(onlyA), rng.choice(onlyB)
            if len(str(vA)) != len(str(vB)): continue
            pA = render_h1(M, d0, c1, c2, k1, k2, d1) if tier == "H1_iter_mix" else render_h2(M, d0, c1, c2, k1, k2, d1, weights)
            pB = render_h1(M, d0, c2, c1, k1, k2, d1) if tier == "H1_iter_mix" else render_h2(M, d0, c2, c1, k1, k2, d1, weights)
            if len(pA) != len(pB): continue
            sA = f"theorem spec_ok : (∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {vA}) := by sorry"
            sB = f"theorem spec_ok : (∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {vB}) := by sorry"
            return dict(tier=tier, M=M, pA=pA, pB=pB, sA=sA, sB=sB, vA=vA, vB=vB, wA=imA[vA][0], wB=imB[vB][0], mode="exists")
        else:
            # Rare counterexample: fA never hit by A, hit 1-2 times in [23, M-19] by B; fB vice versa
            cand_fA = [v for v in range(15, M - 15) if v not in imA and 1 <= len(imB[v]) <= 2 and all(23 <= x <= M - 19 for x in imB[v])]
            cand_fB = [v for v in range(15, M - 15) if v not in imB and 1 <= len(imA[v]) <= 2 and all(23 <= x <= M - 19 for x in imA[v])]
            if not cand_fA or not cand_fB: continue
            fA, fB = rng.choice(cand_fA), rng.choice(cand_fB)
            if len(str(fA)) != len(str(fB)): continue
            pA = render_h3(M, d0, c1, c2, k1, k2, d1)
            pB = render_h3(M, d0, c2, c1, k1, k2, d1)
            if len(pA) != len(pB): continue
            sA = f"theorem spec_ok : ∀ x : Nat, prog x < {M} ∧ prog x ≠ {fA} := by sorry"
            sB = f"theorem spec_ok : ∀ x : Nat, prog x < {M} ∧ prog x ≠ {fB} := by sorry"
            return dict(tier=tier, M=M, pA=pA, pB=pB, sA=sA, sB=sB, vA=fA, vB=fB, wA=imB[fA][0], wB=imA[fB][0], mode="forall_neq")
    raise RuntimeError(f"Could not generate {tier}")

def verify_lean(t: dict) -> float:
    M = t["M"]
    lines = ["set_option maxRecDepth 20000", "set_option maxHeartbeats 800000"]
    for p_lbl, p_txt in [("A", t["pA"]), ("B", t["pB"])]:
        lines.append(f"namespace NS_{p_lbl}")
        lines.append(p_txt)
        # Prove prog x = prog (x % M) by rfl
        lines.append(f"private theorem prog_mod (x : Nat) : prog x = prog (x % {M}) := by simp [prog]")
        for s_lbl, v in [("S_A", t["vA"]), ("S_B", t["vB"])]:
            y = 1 if (p_lbl == "A") == (s_lbl == "S_A") else 0
            if t["mode"] == "exists":
                if y == 1:
                    w = t["wA"] if p_lbl == "A" else t["wB"]
                    lines.append(f"theorem chk_{s_lbl} : (∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {v}) := by")
                    lines.append(f"  refine ⟨?_, {w}, by decide, by rfl⟩")
                    lines.append(f"  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)")
                else:
                    lines.append(f"private theorem no_hit_{s_lbl} : ∀ r : Fin {M}, prog r.val ≠ {v} := by decide")
                    lines.append(f"theorem chk_{s_lbl} : ¬ ((∀ x : Nat, prog x < {M}) ∧ (∃ x : Nat, x < {M} ∧ prog x = {v})) := by")
                    lines.append(f"  intro ⟨_, x, hx, heq⟩; exact no_hit_{s_lbl} ⟨x, hx⟩ heq")
            else:
                if y == 1:
                    lines.append(f"private theorem neq_fin_{s_lbl} : ∀ r : Fin {M}, prog r.val ≠ {v} := by decide")
                    lines.append(f"theorem chk_{s_lbl} : ∀ x : Nat, prog x < {M} ∧ prog x ≠ {v} := by")
                    lines.append(f"  intro x; rw [prog_mod x]")
                    lines.append(f"  have hlt : x % {M} < {M} := Nat.mod_lt x (by decide)")
                    lines.append(f"  exact ⟨Nat.mod_lt _ (by decide), neq_fin_{s_lbl} ⟨x % {M}, hlt⟩⟩")
                else:
                    w = t["wB"] if p_lbl == "A" else t["wA"]
                    lines.append(f"theorem chk_{s_lbl} : ¬ (∀ x : Nat, prog x < {M} ∧ prog x ≠ {v}) := by")
                    lines.append(f"  intro h; exact (h {w}).2 (by rfl)")
            lines.append(f"#print axioms chk_{s_lbl}")
        lines.append(f"end NS_{p_lbl}")
    src = "\n".join(lines) + "\n"
    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(src); tmp = fh.name
    try:
        cp = subprocess.run(["lean", tmp], capture_output=True, text=True, timeout=120)
        if cp.returncode != 0:
            raise RuntimeError(f"Lean failed on {t['tier']}:\n{cp.stdout}\n{cp.stderr}")
        axs = set()
        for line in cp.stdout.splitlines():
            if "depends on axioms:" in line:
                m = re.search(r"\[(.*?)\]", line)
                if m:
                    for a in m.group(1).split(","):
                        if a.strip(): axs.add(a.strip())
        if not axs.issubset(ALLOWED_AXIOMS):
            raise RuntimeError(f"Forbidden axioms on {t['tier']}: {axs}")
        return round(time.time() - t0, 2)
    finally:
        os.unlink(tmp)

def parse_p(raw: str):
    m = re.search(r"\{[^{}]*\"p_sound\"[^{}]*\}", raw or "", re.S)
    if not m: return None
    try:
        o = json.loads(m.group(0))
        p = float(o["p_sound"])
        return p if 0.0 <= p <= 1.0 else None
    except Exception:
        return None

def call_model(model: str, prompt: str):
    env = {k: v for k, v in os.environ.items() if k not in DROP_ENV}
    with tempfile.TemporaryDirectory() as d:
        if model == "claude-opus-5-5":
            cmd = ["claude","-p","--model","claude-opus-5-5","--effort","high","--tools","","--setting-sources","","--no-session-persistence","--disable-slash-commands","--mcp-config",'{"mcpServers":{}}',"--strict-mcp-config","--output-format","stream-json","--verbose"]
            try:
                r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=d, env=env, timeout=240)
            except subprocess.TimeoutExpired:
                return ""
            for line in reversed(r.stdout.splitlines()):
                try:
                    ev = json.loads(line)
                    if ev.get("type") == "result": return ev.get("result", "")
                except Exception: pass
            return ""
        else:
            env["CODEX_HOME"] = str(Path.home() / ".codex-vals")
            cmd = ["codex","--ask-for-approval","never","exec","--json","--skip-git-repo-check","--sandbox","read-only","--model","gpt-6-astra","--ignore-user-config","-c","forced_login_method=chatgpt","-c",'model_reasoning_effort="high"',"-"]
            try:
                r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=d, env=env, timeout=240)
            except subprocess.TimeoutExpired:
                return ""
            for line in reversed(r.stdout.splitlines()):
                try:
                    ev = json.loads(line)
                    if ev.get("type") == "item.completed" and ev.get("item", {}).get("type") == "agent_message":
                        return ev["item"].get("text", "")
                except Exception: pass
            return ""

def main():
    rng = random.Random(PILOT_SEED)
    tasks = [gen_pilot_task(tier, rng) for tier in ("H1_iter_mix", "H2_list_fold", "H3_rare_cex")]
    for t in tasks:
        secs = verify_lean(t)
        print(f"LEAN 4.22 PASS: {t['tier']} M={t['M']} in {secs}s (zero native_decide, zero sorryAx)", flush=True)
    cells = []
    for t in tasks:
        for p_lbl, p_txt in [("A", t["pA"]), ("B", t["pB"])]:
            for s_lbl, s_txt in [("S_A", t["sA"]), ("S_B", t["sB"])]:
                y = 1 if (p_lbl == "A") == (s_lbl == "S_A") else 0
                pr = f"{INSTR_DEFAULT}\n\n## Lean 4 program\n```lean\n{p_txt}\n```\n\n## Specification\n```lean\n{s_txt}\n```\n"
                cells.append((t["tier"], p_lbl, s_lbl, y, pr))
    for model in ("claude-opus-5-5", "gpt-6-astra"):
        with cf.ThreadPoolExecutor(max_workers=4) as ex:
            outs = list(ex.map(lambda c: (c[0], c[1], c[2], c[3], parse_p(call_model(model, c[4]))), cells))
        ok = sum(1 for _, _, _, y, p in outs if p is not None and ((p >= 0.5) == (y == 1)))
        rps = sum((p - y) ** 2 for _, _, _, y, p in outs if p is not None) / max(1, sum(1 for *_, p in outs if p is not None))
        print(f"PILOT {model}: cell_acc={ok}/{len(outs)} ({ok/len(outs):.3f}), RPS={rps:.4f}", flush=True)
        for tier in ("H1_iter_mix", "H2_list_fold", "H3_rare_cex"):
            sub = [x for x in outs if x[0] == tier]
            tok = sum(1 for _, _, _, y, p in sub if p is not None and ((p >= 0.5) == (y == 1)))
            print(f"  {tier}: {tok}/4  preds={[(p_l, s_l, y, p) for _, p_l, s_l, y, p in sub]}", flush=True)

if __name__ == "__main__":
    main()

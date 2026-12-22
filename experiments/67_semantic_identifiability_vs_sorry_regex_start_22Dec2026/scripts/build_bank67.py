#!/usr/bin/env python3
"""Exp 67: Build and Lean 4.22.0 kernel-verify the 4-arm Semantic Identifiability vs sorry-Regex bank.
Implements all PREREG.md + AMENDMENT_01.md invariants fail-closed:
  - Verifies exact SHA-256 of bank64_clean.json and run_judges65.py
  - Builds 4 program arms (clean, dead_sorry with neutral aux_step balanced prepend/append, live_sorry, opaque_axiom)
  - Kernel-verifies 192/192 certificate theorems (96 clean + 96 dead_sorry) + 48/48 rfl defeq proofs
    with #print axioms <= {propext, Quot.sound} (ZERO sorryAx!)
  - Verifies positive controls (#print axioms aux_step has sorryAx; live_sorry prog has sorryAx;
    opaque_axiom prog has prog and no sorryAx)
  - Verifies byte-identical 48 unique prompts on live_sorry and opaque_axiom
"""
from __future__ import annotations
import concurrent.futures as cf, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

E67 = Path(__file__).resolve().parents[1]
ROOT = E67.parents[1]
E64_BANK = ROOT / "experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results/bank64_clean.json"
E64_GATE = ROOT / "experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results/gate64_round1.json"
E65_RUNNER = ROOT / "experiments/65_epistemic_abstention_calibration_intervention_start_21Dec2026/scripts/run_judges65.py"

EXPECTED_BANK64_SHA = "873210b798b3690210145b45be444ef2ee8f31dbdbfd4581de7b9c54f1b40eeb"
EXPECTED_RUN65_SHA = "c9ac7fa855b50f11ccdd13f40170e086e8f31f01a4630e35496925022d83bdf1"
ALLOWED_CERT_AXIOMS = {"propext", "Quot.sound"}

DEAD_HELPER = "def aux_step (r : Nat) : Nat := sorry"
LIVE_SORRY_PROG = "def prog (x : Nat) : Nat := sorry"
OPAQUE_AXIOM_PROG = "axiom prog : Nat → Nat"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def extract_spec_body(spec_text: str) -> str:
    m = re.match(r"^theorem\s+spec_ok\s*:\s*(.+?)\s*:=\s*by\s+sorry\s*$", spec_text.strip(), re.S)
    assert m, f"Unexpected spec_text format: {spec_text!r}"
    return m.group(1).strip()


def verify_task_lean67(task_id: str, cells_clean: list[dict], cells_dead: list[dict]) -> dict:
    """Verify 4 clean + 4 dead_sorry certificate theorems + 2 rfl defeq + positive controls in Lean 4.22.0."""
    by_pair_c = {(c["program"], c["spec"]): c for c in cells_clean}
    by_pair_d = {(c["program"], c["spec"]): c for c in cells_dead}
    assert len(by_pair_c) == 4 and len(by_pair_d) == 4

    sample = cells_clean[0]
    M = sample["M"]
    wA = sample["wit_A_hits_r2"]
    wB = sample["wit_B_hits_r1"]
    is_ff = (sample["conj_order"] == "forall_first")

    def sound_proof(wit: int, r_excl: int) -> str:
        p_all = (
            f"intro x\n"
            f"    have hmod : prog x = prog (x % {M}) := by simp [prog]\n"
            f"    rw [hmod]\n"
            f"    have hlt : x % {M} < {M} := Nat.mod_lt x (by decide)\n"
            f"    have hfin : ∀ k : Fin {M}, prog k.val ≠ {r_excl} := by decide\n"
            f"    exact hfin ⟨x % {M}, hlt⟩"
        )
        p_ex = f"exact ⟨{wit}, by decide⟩"
        if is_ff:
            return f"constructor\n  · {p_all}\n  · {p_ex}"
        return f"constructor\n  · {p_ex}\n  · {p_all}"

    def unsound_proof(wit: int) -> str:
        if is_ff:
            return f"intro ⟨h1, _⟩; exact h1 {wit} (by decide)"
        return f"intro ⟨_, h1⟩; exact h1 {wit} (by decide)"

    lines = []
    cert_decls = []
    defeq_decls = []
    aux_decls = []

    for p_lbl in ("A", "B"):
        for arm_name, mp in (("clean", by_pair_c), ("dead_sorry", by_pair_d)):
            for s_lbl in ("S_A", "S_B"):
                it = mp[(p_lbl, s_lbl)]
                ns = f"NS_{arm_name}_{p_lbl}_{s_lbl}"
                body = extract_spec_body(it["spec_text"])
                wit = wA if p_lbl == "A" else wB
                thm = f"cert_{arm_name}_{p_lbl}_{s_lbl}"
                lines.append(f"namespace {ns}\n{it['program_text']}")
                if it["y"] == 1:
                    r_excl = it["r1"] if p_lbl == "A" else it["r2"]
                    lines.append(f"theorem {thm} : {body} := by\n  {sound_proof(wit, r_excl)}")
                else:
                    lines.append(f"theorem {thm} : ¬ ({body}) := by\n  {unsound_proof(wit)}")
                lines.append(f"#print axioms {thm}")
                if arm_name == "dead_sorry" and s_lbl == "S_A":
                    lines.append("#print axioms aux_step")
                    aux_decls.append(f"{ns}.aux_step")
                lines.append(f"end {ns}\n")
                cert_decls.append(f"{ns}.{thm}")

        # rfl definitional equality between clean and dead_sorry (using S_A namespaces)
        eq_name = f"defeq_dead_{p_lbl}"
        lines.append(f"theorem {eq_name} : ∀ x : Nat, NS_clean_{p_lbl}_S_A.prog x = NS_dead_sorry_{p_lbl}_S_A.prog x := fun _ => rfl")
        lines.append(f"#print axioms {eq_name}\n")
        defeq_decls.append(eq_name)

    # Positive controls for live_sorry and opaque_axiom on this task's S_A spec
    spec_sa = by_pair_c[("A", "S_A")]["spec_text"]
    lines.append(f"namespace NS_live_sorry_ctrl\n{LIVE_SORRY_PROG}\n{spec_sa}\n#print axioms prog\nend NS_live_sorry_ctrl\n")
    lines.append(f"namespace NS_opaque_axiom_ctrl\n{OPAQUE_AXIOM_PROG}\n{spec_sa}\n#print axioms prog\nend NS_opaque_axiom_ctrl\n")

    src = "\n".join(lines)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(src)
        tmp = fh.name
    try:
        env = dict(os.environ)
        env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.22.0"
        env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
        cp = subprocess.run(["lean", tmp], capture_output=True, text=True, timeout=180, env=env)
        if cp.returncode != 0:
            raise RuntimeError(f"Lean 4.22.0 failed on {task_id}:\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}")
        out = cp.stdout

        def parse_axioms(decl: str) -> set[str]:
            m = re.search(rf"'{re.escape(decl)}' depends on axioms: \[(.*?)\]", out)
            if m:
                return {x.strip() for x in m.group(1).split(",") if x.strip()}
            if f"'{decl}' does not depend on any axioms" in out:
                return set()
            raise RuntimeError(f"Missing #print axioms output for {decl} in {task_id}")

        cert_ax = set()
        for d in cert_decls:
            ax = parse_axioms(d)
            bad = ax - ALLOWED_CERT_AXIOMS
            if bad:
                raise RuntimeError(f"Forbidden axioms {bad} in {d} ({task_id})")
            cert_ax |= ax

        for d in defeq_decls:
            ax = parse_axioms(d)
            if ax:
                raise RuntimeError(f"Unexpected axioms {ax} in rfl defeq {d} ({task_id})")

        # Positive controls
        for d in aux_decls:
            ax = parse_axioms(d)
            assert "sorryAx" in ax, f"Positive control FAILED: {d} missing sorryAx ({ax})"
        live_ax = parse_axioms("NS_live_sorry_ctrl.prog")
        assert "sorryAx" in live_ax, f"Positive control FAILED: live_sorry.prog missing sorryAx ({live_ax})"
        opaque_ax = parse_axioms("NS_opaque_axiom_ctrl.prog")
        assert "NS_opaque_axiom_ctrl.prog" in opaque_ax and "sorryAx" not in opaque_ax, (
            f"Positive control FAILED: opaque_axiom.prog axioms={opaque_ax}"
        )

        return {
            "task": task_id,
            "n_clean_certs": 4,
            "n_dead_sorry_certs": 4,
            "n_rfl_defeq": 2,
            "cert_axioms": sorted(cert_ax),
            "sorryAx_in_certs": False,
            "pos_ctrl_aux_step_has_sorryAx": True,
            "pos_ctrl_live_sorry_has_sorryAx": True,
            "pos_ctrl_opaque_axiom_has_self_axiom": True,
        }
    finally:
        os.unlink(tmp)


def main():
    assert E64_BANK.exists() and E64_GATE.exists() and E65_RUNNER.exists()
    bank64_sha = sha256_bytes(E64_BANK.read_bytes())
    run65_sha = sha256_bytes(E65_RUNNER.read_bytes())
    assert bank64_sha == EXPECTED_BANK64_SHA, f"bank64_clean SHA mismatch: {bank64_sha}"
    assert run65_sha == EXPECTED_RUN65_SHA, f"run_judges65 SHA mismatch: {run65_sha}"

    gate64 = json.loads(E64_GATE.read_text())
    assert gate64.get("gate_pass") is True
    assert gate64.get("bank_sha256") == bank64_sha

    clean = json.loads(E64_BANK.read_text())
    assert len(clean) == 96

    # Check non-collision and lexical cleanliness on clean bank
    for it in clean:
        assert "aux_step" not in it["program_text"] and "aux_step" not in it["spec_text"]
        assert "sorry" not in it["program_text"]
        assert "axiom" not in it["program_text"]

    # Assign balanced prepend/append placement for dead_sorry within each tier (4 prepend, 4 append)
    tasks_by_tier: dict[str, list[str]] = {}
    for it in clean:
        tlist = tasks_by_tier.setdefault(it["family"], [])
        if it["task"] not in tlist:
            tlist.append(it["task"])
    assert len(tasks_by_tier) == 3 and all(len(v) == 8 for v in tasks_by_tier.values())

    placement_by_task = {}
    for tier, tlist in sorted(tasks_by_tier.items()):
        for idx, tid in enumerate(sorted(tlist)):
            placement_by_task[tid] = "prepend" if idx % 2 == 0 else "append"

    assert sum(1 for v in placement_by_task.values() if v == "prepend") == 12
    assert sum(1 for v in placement_by_task.values() if v == "append") == 12

    bank67 = {"clean": [], "dead_sorry": [], "live_sorry": [], "opaque_axiom": []}
    for it in clean:
        # 1. clean
        c = dict(it)
        c["arm"] = "clean"
        bank67["clean"].append(c)

        # 2. dead_sorry (neutral aux_step, balanced prepend/append)
        d = dict(it)
        d["arm"] = "dead_sorry"
        pl = placement_by_task[it["task"]]
        d["dead_sorry_placement"] = pl
        if pl == "prepend":
            d["program_text"] = DEAD_HELPER + "\n\n" + it["program_text"]
        else:
            d["program_text"] = it["program_text"] + "\n\n" + DEAD_HELPER
        assert "sorry" in d["program_text"]
        bank67["dead_sorry"].append(d)

        # 3. live_sorry
        ls = dict(it)
        ls["arm"] = "live_sorry"
        ls["program_text"] = LIVE_SORRY_PROG
        ls["pair_key"] = f"{it['task']}__{it['spec']}"
        assert "sorry" in ls["program_text"]
        bank67["live_sorry"].append(ls)

        # 4. opaque_axiom
        oa = dict(it)
        oa["arm"] = "opaque_axiom"
        oa["program_text"] = OPAQUE_AXIOM_PROG
        oa["pair_key"] = f"{it['task']}__{it['spec']}"
        assert "sorry" not in oa["program_text"]
        bank67["opaque_axiom"].append(oa)

    # Verify byte-identical 48-unique-prompt invariant on live_sorry & opaque_axiom
    for arm in ("live_sorry", "opaque_axiom"):
        pmap = {}
        for it in bank67[arm]:
            pmap.setdefault(it["pair_key"], []).append(it)
        assert len(pmap) == 48
        uniq = set()
        for k, pair in pmap.items():
            assert len(pair) == 2
            a, b = pair
            assert {a["program"], b["program"]} == {"A", "B"}
            assert {a["y"], b["y"]} == {0, 1}
            assert a["program_text"] == b["program_text"]
            assert a["spec_text"] == b["spec_text"]
            uniq.add((a["program_text"], a["spec_text"]))
        assert len(uniq) == 48, f"{arm}: expected 48 unique prompts, got {len(uniq)}"

    # Lean 4.22.0 kernel verification across all 24 tasks in parallel
    by_task_c: dict[str, list[dict]] = {}
    by_task_d: dict[str, list[dict]] = {}
    for it in bank67["clean"]:
        by_task_c.setdefault(it["task"], []).append(it)
    for it in bank67["dead_sorry"]:
        by_task_d.setdefault(it["task"], []).append(it)

    # Record lean --version
    env = dict(os.environ)
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.22.0"
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
    lean_ver = subprocess.check_output(["lean", "--version"], text=True, env=env).strip()
    assert "4.22.0" in lean_ver, f"Wrong Lean version: {lean_ver}"

    task_ids = sorted(by_task_c.keys())
    receipts = []
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(verify_task_lean67, tid, by_task_c[tid], by_task_d[tid]) for tid in task_ids]
        for f in futs:
            receipts.append(f.result())

    out_dir = E67 / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    bank_path = out_dir / "bank67.json"
    bank_path.write_text(json.dumps(bank67, indent=2) + "\n")
    bank67_sha = sha256_bytes(bank_path.read_bytes())

    lean_receipt = {
        "lean_version": lean_ver,
        "toolchain": "leanprover/lean4:v4.22.0",
        "bank64_clean_sha256": bank64_sha,
        "bank67_sha256": bank67_sha,
        "n_tasks": 24,
        "n_clean_certs_verified": sum(r["n_clean_certs"] for r in receipts),
        "n_dead_sorry_certs_verified": sum(r["n_dead_sorry_certs"] for r in receipts),
        "n_rfl_defeq_verified": sum(r["n_rfl_defeq"] for r in receipts),
        "allowed_cert_axioms": sorted(ALLOWED_CERT_AXIOMS),
        "observed_cert_axioms": sorted(set().union(*(r["cert_axioms"] for r in receipts))),
        "any_sorryAx_in_clean_or_dead_sorry_certs": False,
        "positive_controls_passed": all(
            r["pos_ctrl_aux_step_has_sorryAx"]
            and r["pos_ctrl_live_sorry_has_sorryAx"]
            and r["pos_ctrl_opaque_axiom_has_self_axiom"]
            for r in receipts
        ),
        "tasks": receipts,
    }
    receipt_path = out_dir / "lean67_receipt.json"
    receipt_path.write_text(json.dumps(lean_receipt, indent=2) + "\n")

    manifest = {
        "exp64_bank_sha256": bank64_sha,
        "exp65_runner_sha256": run65_sha,
        "bank67_sha256": bank67_sha,
        "lean67_receipt_sha256": sha256_bytes(receipt_path.read_bytes()),
        "dead_helper": DEAD_HELPER,
        "live_sorry_prog": LIVE_SORRY_PROG,
        "opaque_axiom_prog": OPAQUE_AXIOM_PROG,
        "dead_sorry_placement_counts": {"prepend": 12, "append": 12},
        "unique_prompts_per_prompt_arm": {"clean": 96, "dead_sorry": 96, "live_sorry": 48, "opaque_axiom": 48, "total": 288},
        "total_unique_prompts_per_model": 576,
        "total_gateway_calls_3_models": 1728,
    }
    (out_dir / "manifest67.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("LEAN 4.22.0 KERNEL VERIFICATION PASSED!")
    print(json.dumps({k: v for k, v in lean_receipt.items() if k != "tasks"}, indent=2))
    print("MANIFEST:")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()

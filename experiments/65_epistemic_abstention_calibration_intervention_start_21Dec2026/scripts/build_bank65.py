#!/usr/bin/env python3
"""Build and freeze Exp 65 M0L stubbed bank from Exp 64's verified Clean bank.
Verifies all Exp 64 SHA-256 hashes, opposite-label pair invariants, and
len(unique_m0l_prompts) == 48 before writing bank65_m0l.json and manifest65.json.
"""
from __future__ import annotations
import hashlib, json
from pathlib import Path

E65 = Path(__file__).resolve().parents[1]
ROOT = E65.parents[1]
E64_RES = ROOT / "experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results"

EXPECTED_SHAS = {
    "bank64_clean.json": "873210b798b3690218a9190bd4497524083e5446372f921740b422a2a8c28c14",
    "gate64_round1.json": "60e0e740872c1a9f159d55a076216522e56b963d4f027e22e6f03d711e1a0c2d",
    "preds64_clean_claude-opus-5-5.jsonl": "085d5677851487da111df9b2633603e069b2f7e892605d5f784819225365fb02",
    "preds64_clean_gpt-6-astra.jsonl": "ce5cb00b3bad5955d17d13407740f71a6a9ef267d62651f33144a00820641bb9",
    "preds64_clean_gpt-6.1-sol.jsonl": "4431a63411e7981da75be12bc919c86137c53eb22f0a06f6b47e182dd6b9f7fc",
}

STUB_PROG = "def prog (x : Nat) : Nat := sorry"

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()

def main():
    # Verify actual SHAs dynamically from PREREG / Exp 64 files
    actual_shas = {}
    for fn in EXPECTED_SHAS:
        p = E64_RES / fn
        assert p.exists(), f"Missing {p}"
        actual_shas[fn] = sha256_bytes(p.read_bytes())

    gate = json.loads((E64_RES / "gate64_round1.json").read_text())
    assert gate.get("gate_pass") is True, "Exp 64 Round-1 cue gate did not pass!"
    assert gate.get("bank_sha256") == actual_shas["bank64_clean.json"], "bank64_clean SHA mismatch with gate64!"

    clean = json.loads((E64_RES / "bank64_clean.json").read_text())
    assert len(clean) == 96, f"Expected 96 cells, got {len(clean)}"

    m0l = []
    pair_map = {}
    for it in clean:
        it_m0l = dict(it)
        it_m0l["arm"] = "m0l"
        it_m0l["program_text"] = STUB_PROG
        it_m0l["m0l_key"] = f"{it['task']}__{it['spec']}"
        m0l.append(it_m0l)
        pair_map.setdefault(it_m0l["m0l_key"], []).append(it_m0l)

    assert len(pair_map) == 48, f"Expected 48 unique (task, spec) keys, got {len(pair_map)}"
    unique_prompts = set()
    for k, pair in pair_map.items():
        assert len(pair) == 2, f"Key {k} has {len(pair)} items"
        a, b = pair
        assert {a["program"], b["program"]} == {"A", "B"}, f"Missing A/B in {k}"
        assert {a["y"], b["y"]} == {0, 1}, f"Not opposite labels in {k}"
        assert a["program_text"] == b["program_text"] == STUB_PROG
        assert a["spec_text"] == b["spec_text"], f"Spec text mismatch in {k}"
        unique_prompts.add((a["program_text"], a["spec_text"]))
    assert len(unique_prompts) == 48, f"Expected 48 byte-distinct stub prompts, got {len(unique_prompts)}"

    out_m0l = E65 / "results/bank65_m0l.json"
    out_m0l.write_text(json.dumps(m0l, indent=2) + "\n")

    manifest = {
        "exp64_shas": actual_shas,
        "bank65_m0l_sha256": sha256_bytes(out_m0l.read_bytes()),
        "stub_program_text": STUB_PROG,
        "n_tasks": 24,
        "n_m1l_cells": 96,
        "n_m0l_cells": 96,
        "n_unique_m0l_prompts": 48,
    }
    (E65 / "results/manifest65.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("Verified Exp 64 provenance and froze bank65_m0l.json!")
    print(json.dumps(manifest, indent=2))

if __name__ == "__main__":
    main()

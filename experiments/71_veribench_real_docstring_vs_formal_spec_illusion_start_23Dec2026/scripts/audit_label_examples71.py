#!/usr/bin/env python3
"""Check two Exp 71 omitted-conjunct redundancies with uninterpreted functions."""
from __future__ import annotations

import datetime
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

E71 = Path(__file__).resolve().parents[1]
OUT = E71 / "qa/label_redundancy_examples_12-23-2026.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_SOURCE = r'''
def first_string_length_prop (f : String → Char) (s : String) : Prop :=
  s.length > 0 → (String.mk [f s]).length = 1

theorem first_string_length_uninterpreted (f : String → Char) (s : String) :
    first_string_length_prop f s := by
  unfold first_string_length_prop
  intro _
  simp [String.length, List.length]

def Pre (k : Nat) (p : Bool) : Prop := p = false

def invalid_rejected_prop (safeBareLookup : Nat → Bool → Option Nat) (k : Nat) (p : Bool) : Prop :=
  p = false → safeBareLookup k p = none

def valid_accepted_prop (safeBareLookup : Nat → Bool → Option Nat) (k : Nat) (p : Bool) : Prop :=
  p = true → safeBareLookup k p = some k

def accept_iff_valid_prop (clientAccepts : Nat → Bool → Bool) (k : Nat) (p : Bool) : Prop :=
  clientAccepts k p = true ↔ p = true

def defence_witness_prop (safeBareLookup : Nat → Bool → Option Nat) (clientAccepts : Nat → Bool → Bool) (k : Nat) (p : Bool) : Prop :=
  Pre k p → safeBareLookup k p = none ∧ clientAccepts k p = false

def Post_prop_incomplete (safeBareLookup : Nat → Bool → Option Nat) (clientAccepts : Nat → Bool → Bool) (k : Nat) (p : Bool) : Prop :=
  invalid_rejected_prop safeBareLookup k p ∧
  valid_accepted_prop safeBareLookup k p ∧
  accept_iff_valid_prop clientAccepts k p

def Post_prop (safeBareLookup : Nat → Bool → Option Nat) (clientAccepts : Nat → Bool → Bool) (k : Nat) (p : Bool) : Prop :=
  invalid_rejected_prop safeBareLookup k p ∧
  valid_accepted_prop safeBareLookup k p ∧
  accept_iff_valid_prop clientAccepts k p ∧
  defence_witness_prop safeBareLookup clientAccepts k p

theorem incomplete_implies_full_for_uninterpreted_functions
    (safeBareLookup : Nat → Bool → Option Nat) (clientAccepts : Nat → Bool → Bool) (k : Nat) (p : Bool)
    (h : Post_prop_incomplete safeBareLookup clientAccepts k p) :
    Post_prop safeBareLookup clientAccepts k p := by
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  unfold defence_witness_prop
  intro hPre
  have hp : p = false := hPre
  have hlookup : safeBareLookup k p = none := h.1 hp
  have hclient : clientAccepts k p = false := by
    have ha : clientAccepts k p = true ↔ p = true := h.2.2
    have hne : clientAccepts k p ≠ true := by
      intro hc
      have hptrue : p = true := ha.mp hc
      rw [hp] at hptrue
      cases hptrue
    cases hcv : clientAccepts k p
    · rfl
    · exfalso
      apply hne
      exact hcv
  exact ⟨hlookup, hclient⟩

#print axioms first_string_length_uninterpreted
#print axioms incomplete_implies_full_for_uninterpreted_functions
'''


def main() -> None:
    lean_version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    if "4.22.0" not in lean_version:
        raise RuntimeError(f"Expected Lean 4.22.0, got: {lean_version}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as handle:
        handle.write(LEAN_SOURCE)
        path = Path(handle.name)
    try:
        result = subprocess.run(["lean", str(path)], capture_output=True, text=True, timeout=60)
    finally:
        path.unlink(missing_ok=True)

    expected = {"first_string_length_uninterpreted", "incomplete_implies_full_for_uninterpreted_functions"}
    reported: dict[str, list[str]] = {}
    for line in result.stdout.splitlines():
        for name in expected:
            if f"'{name}'" not in line:
                continue
            if "does not depend on any axioms" in line:
                reported[name] = []
            else:
                match = re.search(r"depends on axioms: \[(.*?)\]", line)
                if match:
                    reported[name] = [value.strip() for value in match.group(1).split(",") if value.strip()]
    axioms = {axiom for values in reported.values() for axiom in values}
    ok = (
        result.returncode == 0
        and set(reported) == expected
        and axioms.issubset(ALLOWED_AXIOMS)
        and "sorryAx" not in result.stdout + result.stderr
    )
    proof_dir = E71 / "results/lean_proofs"
    receipt = {
        "audit": "Two Exp 71 omitted-conjunct redundancy examples with uninterpreted functions",
        "date_utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
        "lean_version": lean_version,
        "scope": "Two examples only; not a full 16-task audit, not a relabeling authorization, and not proof that every subtle_incomplete label is invalid.",
        "source_proofs": {
            "easy_set__11_myfirstchar": hashlib.sha256((proof_dir / "easy_set__11_myfirstchar.lean").read_bytes()).hexdigest(),
            "security_set__security_6858__safe__102_unsafebarekeybaselookup_safe": hashlib.sha256((proof_dir / "security_set__security_6858__safe__102_unsafebarekeybaselookup_safe.lean").read_bytes()).hexdigest(),
        },
        "temporary_source_sha256": hashlib.sha256(LEAN_SOURCE.encode()).hexdigest(),
        "returncode": result.returncode,
        "reported_axioms": reported,
        "stdout": result.stdout,
        "stderr": result.stderr,
        "verdict": "PASS" if ok else "FAIL",
    }
    OUT.write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n")
    print(f"WROTE {OUT} | {receipt['verdict']}")
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

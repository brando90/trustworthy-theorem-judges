#!/usr/bin/env python3
"""Recheck exact theorem identities and axioms in the frozen Exp 70 proof files."""
from __future__ import annotations

import datetime
import hashlib
import json
import re
import subprocess
from pathlib import Path

E70 = Path(__file__).resolve().parents[1]
PROOF_DIR = E70 / "results/lean_proofs"
OUT = E70 / "qa/exact_theorem_audit_12-23-2026.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    lean_version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    if "4.22.0" not in lean_version:
        raise RuntimeError(f"Expected Lean 4.22.0, got: {lean_version}")

    records = []
    for path in sorted(PROOF_DIR.glob("*.lean")):
        task_id = path.stem
        expected = {
            f"{task_id}_A.thm_AA",
            f"{task_id}_A.thm_not_AB",
            f"{task_id}_B.thm_BB",
            f"{task_id}_B.thm_not_BA",
        }
        result = subprocess.run(["lean", str(path)], capture_output=True, text=True, timeout=60)
        reported: set[str] = set()
        axioms: set[str] = set()
        for raw_line in result.stdout.splitlines():
            line = raw_line.strip()
            match = re.match(r"^'([^']+)' does not depend on any axioms$", line)
            if match:
                reported.add(match.group(1))
                continue
            match = re.match(r"^'([^']+)' depends on axioms: \[(.*?)\]$", line)
            if match:
                reported.add(match.group(1))
                axioms.update(value.strip() for value in match.group(2).split(",") if value.strip())
        ok = (
            result.returncode == 0
            and reported == expected
            and axioms.issubset(ALLOWED_AXIOMS)
            and "sorry" not in (result.stdout + result.stderr).lower()
        )
        records.append({
            "task_id": task_id,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "returncode": result.returncode,
            "expected_theorems": sorted(expected),
            "reported_theorems": sorted(reported),
            "axioms": sorted(axioms),
            "ok": ok,
        })

    combined_sha = hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest()
    receipt = {
        "audit": "Experiment 70 exact theorem identity and allowed-axiom recheck",
        "date_utc": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
        "lean_version": lean_version,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "scope": "Existing frozen proof files only; no bank rewrite and no model calls.",
        "n_tasks": len(records),
        "n_passed": sum(record["ok"] for record in records),
        "verdict": "PASS" if records and all(record["ok"] for record in records) else "FAIL",
        "records_combined_sha256": combined_sha,
        "records": records,
    }
    OUT.write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n")
    print(f"WROTE {OUT} | {receipt['n_passed']}/{receipt['n_tasks']} {receipt['verdict']}")
    if receipt["verdict"] != "PASS":
        raise SystemExit(1)


if __name__ == "__main__":
    main()

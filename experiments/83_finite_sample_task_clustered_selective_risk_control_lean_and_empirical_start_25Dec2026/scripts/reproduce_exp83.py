#!/usr/bin/env python3
"""Rerun Experiment 83 and verify byte-identical numerical artifacts."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import run_exp83 as exp

FILES = (
    "results/summary83.json",
    "results/splits83.json",
    "results/generated_results83.md",
    "results/run83_receipt.json",
)


def hashes() -> dict[str, str]:
    return {
        name: exp.sha256_bytes((exp.E83 / name).read_bytes())
        for name in FILES
    }


def main() -> None:
    summary = json.loads((exp.RES / "summary83.json").read_text())
    timestamp = summary["protocol"]["run_timestamp"]
    before = hashes()
    environment = os.environ.copy()
    environment["EXP83_RUN_TIMESTAMP"] = timestamp
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    completed = subprocess.run(
        [sys.executable, "scripts/run_exp83.py"],
        cwd=exp.E83,
        env=environment,
        capture_output=True,
        text=True,
        timeout=300,
    )
    print(completed.stdout, end="")
    if completed.stderr:
        print(completed.stderr, end="", file=sys.stderr)
    after = hashes()
    mismatches = [
        {"file": name, "before": before[name], "after": after[name]}
        for name in FILES
        if before[name] != after[name]
    ]
    receipt = {
        "command": "python3 scripts/reproduce_exp83.py",
        "runner_command": f"EXP83_RUN_TIMESTAMP='{timestamp}' python3 scripts/run_exp83.py",
        "run_timestamp": timestamp,
        "runner_returncode": completed.returncode,
        "outcome": "passed" if completed.returncode == 0 and not mismatches else "failed",
        "byte_identical": not mismatches,
        "files_checked": list(FILES),
        "before_sha256": before,
        "after_sha256": after,
        "mismatches": mismatches,
        "scope": "numerical summary, saved splits, generated numerical report, and run receipt; the live root results.md and checkpoint are intentionally excluded",
        "reproduction_script_sha256": exp.sha256_bytes(Path(__file__).read_bytes()),
        "runner_sha256": exp.sha256_bytes(Path(exp.__file__).read_bytes()),
    }
    (exp.RES / "reproduction83.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    if completed.returncode != 0 or mismatches:
        print(f"EXP83_REPRODUCTION_FAIL mismatches={len(mismatches)} returncode={completed.returncode}")
        raise SystemExit(1)
    print(f"EXP83_REPRODUCTION_PASS files={len(FILES)} byte_identical=true")


if __name__ == "__main__":
    main()

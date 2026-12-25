#!/usr/bin/env python3
"""Run Experiment 70 joint diagnostics twice and compare JSON bytes."""
from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

E70 = Path(__file__).resolve().parents[1]
RES = E70 / "results"
SCRIPT = E70 / "scripts/joint_diagnostics70.py"
ARTIFACTS = ("joint_diagnostics70.json", "joint_diagnostics70_predictions.json")
TIMEOUT_SECONDS = 1800


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_receipt(receipt: dict) -> None:
    (RES / "reproduction70.json").write_text(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")


def main() -> None:
    runs = []
    with tempfile.TemporaryDirectory(prefix="exp70-joint-repro-") as temporary:
        for label in ("run1", "run2"):
            output_dir = Path(temporary) / label
            env = os.environ.copy()
            env["PYTHONHASHSEED"] = "0"
            command = [sys.executable, str(SCRIPT), "--output-dir", str(output_dir)]
            completed = subprocess.run(command, cwd=E70, env=env, capture_output=True, text=True, timeout=TIMEOUT_SECONDS)
            normalized_stdout = completed.stdout.replace(str(output_dir), "<OUTPUT_DIR>")
            normalized_stderr = completed.stderr.replace(str(output_dir), "<OUTPUT_DIR>")
            runs.append({
                "label": label,
                "returncode": completed.returncode,
                "stdout": normalized_stdout,
                "stderr": normalized_stderr,
                "output_dir": output_dir,
            })
            if completed.returncode != 0:
                receipt = {
                    "schema_version": 1,
                    "status": "FAIL",
                    "command": "python3 scripts/reproduce_joint_diagnostics70.py",
                    "script_sha256": sha_bytes(SCRIPT.read_bytes()),
                    "python": platform.python_version(),
                    "python_hash_seed": "0",
                    "timeout_seconds_each": TIMEOUT_SECONDS,
                    "runs": [{k: v for k, v in run.items() if k != "output_dir"} for run in runs],
                }
                write_receipt(receipt)
                print(f"REPRODUCTION FAIL: {label} returncode={completed.returncode}")
                print(normalized_stdout)
                print(normalized_stderr, file=sys.stderr)
                raise SystemExit(1)

        comparisons = {}
        all_identical = True
        for name in ARTIFACTS:
            first = (runs[0]["output_dir"] / name).read_bytes()
            second = (runs[1]["output_dir"] / name).read_bytes()
            identical = first == second
            all_identical = all_identical and identical
            comparisons[name] = {
                "run1_sha256": sha_bytes(first),
                "run2_sha256": sha_bytes(second),
                "byte_identical": identical,
                "bytes": len(first),
            }
        stdout_identical = runs[0]["stdout"] == runs[1]["stdout"]
        stderr_identical = runs[0]["stderr"] == runs[1]["stderr"]
        all_identical = all_identical and stdout_identical and stderr_identical
        receipt = {
            "schema_version": 1,
            "status": "PASS" if all_identical else "FAIL",
            "command": "python3 scripts/reproduce_joint_diagnostics70.py",
            "script_sha256": sha_bytes(SCRIPT.read_bytes()),
            "python": platform.python_version(),
            "python_hash_seed": "0",
            "timeout_seconds_each": TIMEOUT_SECONDS,
            "runs": [{k: v for k, v in run.items() if k != "output_dir"} for run in runs],
            "stdout_normalized_identical": stdout_identical,
            "stderr_normalized_identical": stderr_identical,
            "artifacts": comparisons,
            "byte_identical": all_identical,
        }
        write_receipt(receipt)
        print(f"REPRODUCTION {receipt['status']}: byte_identical={all_identical}; stdout={stdout_identical}; stderr={stderr_identical}")
        for name, comparison in comparisons.items():
            print(f"{name}: {comparison['run1_sha256']} bytes={comparison['bytes']} identical={comparison['byte_identical']}")
        if not all_identical:
            raise SystemExit(1)


if __name__ == "__main__":
    main()

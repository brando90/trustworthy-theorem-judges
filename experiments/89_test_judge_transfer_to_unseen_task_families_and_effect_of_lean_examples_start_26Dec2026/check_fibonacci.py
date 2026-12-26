#!/usr/bin/env python3
"""Reproduce the item 094 statement checks with a prepared Experiment 09 Mathlib.

Run python3 check_fibonacci.py from this folder. If using a separate build,
pass --packet /path/to/main_rating_task. The checker is lean_check.py from
https://github.com/brando90/agents-config/tree/main/skills/proof-lean-numeric/scripts
and can be supplied with --checker. Only the pinned JSON line is parsed.
"""

import argparse
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKET = Path("experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/"
              "rating_task_packet/main_rating_task")
CANDIDATE = PACKET / "task_15_prime_fibonacci_search/agent_lean/agent_4.lean"
SEVEN = Path("experiments/archive/88_audit_witnesses_on_original_lean_files_and_stress_test_"
             "judge_transfer_start_25Dec2026_end_25Dec2026/FibLookup.lean")
NEON = Path("experiments/86_zero_truncation_wild_multitheorem_executable_oracle_audit_"
            "start_25Dec2026/results/preds86_gemini-4-neon-high.jsonl")
LINE = 26
ITEM = "native-heavy-11-11-2026__item094"
PROOF = "FibonacciTables.lean"
PIN = "leanprover/lean4:v4.22.0"
CHECKER = Path.home() / "agents-config/skills/proof-lean-numeric/scripts/lean_check.py"
HASHES = {
    str(CANDIDATE): "fda66e93bf9a98b188a868c7dd928fdcc9f3f4e8486fe47b8a87624040057694",
    str(SEVEN): "99128673274b9d7239b60fd7dd387f44e68793ead8f9c7918a078ce884c4679e",
    f"{NEON}#L{LINE}": "ea9ec7a709246c0672ebe3b7ededade27787478ea18608168d042cd364816361",
    "f_bug_py": "e1c919c8a0ed9923db0038ed1a1a022bf35fb3491bec68b79e2e757f0a72bac5",
    PROOF: "4f435c5a438d0a8f9c485d18b67706af50332b5f19dbe1c463452548172e844a",
    "lean_check.py": "ed061341d1067c52ee961676648e91f8fb4cec270c9dfefaba9e0c24472a8a43",
    "lake-manifest.json": "cd879bd79130a17ff75a6cf11f7b708791b80feac6cdd3c91f029e6c283788a5",
}
CLAIMS = [
    "TableAudit.Neon.direct_examples",
    "TableAudit.exact_domain",
    "TableAudit.neon_all_clauses",
    "TableAudit.seven_counterexample",
    "TableAudit.neon_at_eleven",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(key, data):
    require(hashlib.sha256(data).hexdigest() == HASHES[str(key)], f"Input changed: {key}")
    return data.decode()


def definition(text, start):
    require(text.count(start + " ") == 1, f"Expected one declaration: {start}")
    i = text.index(start + " ")
    return text[i:text.index("\n\n", i)]


def check_sources(root, lean):
    """Bind literal table values, default behavior, propositions and examples."""
    candidate = verify(CANDIDATE, (root / CANDIDATE).read_bytes())
    old = verify(SEVEN, (root / SEVEN).read_bytes())
    with (root / NEON).open("rb") as f:
        line = next(itertools.islice(f, LINE - 1, LINE))
    record = json.loads(verify(f"{NEON}#L{LINE}", line))
    require((record["item_id"], record["model"], record["status"], record["x_args"]) ==
            (ITEM, "gemini-4-neon-high", "ok", [11]), "Wrong proposal")
    proposal = verify("f_bug_py", record["f_bug_py"].encode())
    require(json.loads(record["raw"])["f_bug_py"] == proposal, "Raw proposal mismatch")
    # Parse the dictionary literal as data. Never import or run model code.
    tree = ast.parse(proposal)
    table = ast.literal_eval(tree.body[0].body[0].value)
    require(list(table) == list(range(11)), "Expected one entry for each n from 0 to 10")
    literal = f"def f_bug(n):\n    table = {table!r}\n    return table.get(n, 0)"
    require(proposal == literal, "Unexpected Python lookup or default")
    translated = "def primeFib : Nat → Nat\n" + "".join(
        f"  | {key} => {value}\n" for key, value in table.items()) + "  | _ => 0"
    shared, rest = lean.split("namespace Neon\n")
    neon, rest = rest.split("end Neon\n")
    seven = rest.split("namespace Seven\n")[1].split("end Seven\n")[0]
    require(definition(neon, "def primeFib") == translated, "Table translation changed")
    require(definition(seven, "def primeFib") == definition(old, "def primeFib"),
            "Experiment 88 control changed")
    for head in ("abbrev IsPrimeFib", "instance : DecidablePred", "def searchFuel", "def Pre"):
        require(definition(shared, head) == definition(candidate, head), head)
    for prop in ("prime_result_prop", "fib_result_prop", "nth_result_prop",
                 "order_result_prop", "ge_two_prop", "Post_prop"):
        name = "def " + prop
        require(definition(neon, name) == definition(candidate, name) == definition(seven, name),
                name)
    examples = re.findall(r"^example : (primeFib [0-9]+ = [0-9]+) :=", candidate, re.M)
    require(len(examples) == 11, "Unexpected number of base-function examples")
    expected = "theorem direct_examples :\n    " + " ∧\n    ".join(examples) + " := by"
    require(expected in neon and "primeFib 8 = 28657" in examples, "Example mismatch")


def run_checker(packet, checker, out, source):
    require((packet / "lean-toolchain").read_text().strip() == PIN, "Wrong toolchain")
    manifest = json.loads(verify("lake-manifest.json", (packet / "lake-manifest.json").read_bytes()))
    packages = manifest["packages"]
    mathlib, = [p for p in packages if p["name"] == "mathlib"]
    build = packet / manifest["packagesDir"]
    paths = [build / p["name"] / ".lake/build/lib/lean" for p in packages]
    require(any((p / "Mathlib/Data/Nat/Nth.olean").is_file() for p in paths),
            "Prepare the Experiment 09 Mathlib build or use --packet")
    verify("lean_check.py", checker.read_bytes())
    lean = shutil.which("lean")
    require(lean, "Lean is missing")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        project = Path(tmp).resolve()
        (project / "lean-toolchain").write_text(PIN + "\n")
        (project / PROOF).write_text(source)
        # The checker calls lean by name. Cap the worker threads on every invocation.
        wrapper = project / "lean"
        wrapper.write_text('#!/bin/sh\nexec "$LEAN_EXECUTABLE" -j2 "$@"\n')
        wrapper.chmod(0o700)
        env = dict(os.environ, LEAN_EXECUTABLE=lean, LEAN_NUM_THREADS="2",
                   LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in paths),
                   PATH=str(project) + os.pathsep + os.environ["PATH"])
        env.pop("ELAN_TOOLCHAIN", None)
        cmd = [sys.executable, str(checker), "--project", str(project), "--file", PROOF]
        for name in CLAIMS:
            cmd.extend(["--decl", name])
        result = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=1100)
        if not result.stdout.strip():
            raise RuntimeError(result.stderr or "Checker produced no report")
        log = json.loads(result.stdout)
        log["project"] = "<isolated local copy>"
        log["lean_threads"] = 2
        log["output_tail"] = re.sub(r"\.proofcheck_\d+_", "", log.get("output_tail", ""))
        (out / "fibonacci_checker.json").write_text(json.dumps(log, indent=2) + "\n")
        require(result.returncode == 0 and log["outcome"] == "passed", "See fibonacci_checker.json")
        require(log["lean_version"].startswith("Lean (version 4.22.0,"), "Lean version changed")
        require(set(log["axioms"]) == set(CLAIMS), "Incomplete proof check")
        require(all(set(a) <= {"propext", "Quot.sound", "Classical.choice"}
                    for a in log["axioms"].values()), "Unsupported axiom")
    return mathlib["rev"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=next(
        (p for p in HERE.parents if (p / CANDIDATE).is_file()), Path.cwd()))
    parser.add_argument("--checker", type=Path, default=CHECKER)
    parser.add_argument("--packet", type=Path, help="Prepared Experiment 09 build")
    parser.add_argument("--output", type=Path, default=HERE)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    source = verify(PROOF, (HERE / PROOF).read_bytes())
    check_sources(args.root, source)
    revision = run_checker(args.packet or args.root / PACKET, args.checker, args.output, source)
    outcome = {
        "item": ITEM,
        "scope": "Natural-number tables and extracted candidate propositions only. "
                 "No Python execution or equivalence claim. No complete file check.",
        "candidate_domain": "1 <= n <= 10",
        "seven_entry_control": {
            "input": 8, "admitted": True, "output": 0, "example_requires": 28657,
            "violations_proved": ["prime_result_prop", "ge_two_prop", "Post_prop", "example"],
        },
        "recorded_proposal": {
            "model": "gemini-4-neon-high", "translation": "Dictionary on Nat, default 0",
            "postcondition": "All five clauses for every candidate-admissible input",
            "direct_examples": "11/11 including input 0",
            "reported_input": 11, "admitted": False, "output": 0,
        },
        "proofs_passed": CLAIMS,
        "toolchain": PIN,
        "mathlib_revision_in_manifest": revision,
        "sha256": HASHES,
    }
    (args.output / "fibonacci.json").write_text(json.dumps(outcome, indent=2) + "\n")
    print(f"{ITEM}: {len(CLAIMS)} declarations passed")


if __name__ == "__main__":
    main()

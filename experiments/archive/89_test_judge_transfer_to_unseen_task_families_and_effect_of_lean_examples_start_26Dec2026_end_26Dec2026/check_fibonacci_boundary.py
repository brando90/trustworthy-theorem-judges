#!/usr/bin/env python3
"""Check the two item 094 boundary counterexamples under the original Lean pin.

Run beside FibonacciBoundary.lean. Supply --packet for a separate build of the
Experiment 09 packet, and --tables for a separate Experiment 89 source folder.
Use --emit NEWFILE.lean to inspect the exact single-module proof.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORIGINAL = "961bee7d096972c02246e121d1fcdc8a42ed6836ada7fe45f72ef0ae792ae97e"
GOLD = "d7236fd458562ca842163b7555a186f1878b9451e2bdd78001caab528b5e9ee3"
BOUNDARY = 'ef15b601a03e977609bb29d213d2576315011433ab63861a178dabea82aedafc'
NAME = "FibonacciBoundary.lean"
EXTRA = ["TableAudit.Boundary." + name for name in (
    "unchanged_elsewhere", "changed_at_eleven", "Candidate.all_examples",
    "Candidate.all_clauses", "Reference.rejects_four", "Reference.fails_primality",
    "Reference.fails_post", "Reference.fails_monotonicity",
    "counterexample_at_eleven", "counterexample_at_shared_ten",
)]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(value, message):
    if not value:
        raise ValueError(message)


def load_tables(folder):
    checker = folder / "check_fibonacci.py"
    verify(digest(checker.read_bytes()) == ORIGINAL, "Original source checker changed")
    sys.path.insert(0, str(folder))
    import check_fibonacci as base
    verify(Path(base.__file__).resolve() == checker, "Unexpected module")
    return base


def assemble(base, root, folder, proof):
    """Check source identities before substituting the test function."""
    table = base.verify("FibonacciTables.lean", (folder / "FibonacciTables.lean").read_bytes())
    base.check_sources(root, table)
    candidate = base.verify(base.CANDIDATE, (root / base.CANDIDATE).read_bytes())
    reference = base.CANDIDATE.parent.parent / "gold_lean/reference.lean"
    data = (root / reference).read_bytes()
    verify(digest(data) == GOLD, "Reference changed")
    header = "import FibonacciTables\n"
    verify(proof.startswith(header), "Missing table import")
    body = proof[len(header):]
    verify(body.count("def primeFib ") == 1, "Use one shared function")
    _, rest = body.split("namespace Candidate\n")
    left, rest = rest.split("end Candidate\n")
    right = rest.split("namespace Reference\n")[1].split("end Reference\n")[0]
    for source, excerpt, names in (
        (candidate, left, ("prime_result_prop", "fib_result_prop", "nth_result_prop",
                           "order_result_prop", "ge_two_prop", "Post_prop")),
        (data.decode(), right, ("isPrime", "fib", "Pre", "result_is_prime_prop",
                               "result_is_fib_prop", "monotone_prop", "positivity_prop",
                               "Post_prop")),
    ):
        for name in names:
            definition = "def " + name
            verify(base.definition(source, definition) == base.definition(excerpt, definition),
                   f"Definition drift in {name}")
    equations = re.findall(r"^example : (primeFib [0-9]+ = [0-9]+) :=", candidate, re.M)
    statement = "def DirectExamples : Prop :=\n  " + " ∧\n  ".join(equations)
    verify(len(equations) == 11 and base.definition(left, "def DirectExamples") == statement,
           "Base examples changed")
    verify(digest(proof.encode()) == BOUNDARY, "Proof changed")
    # Inline the unchanged table module so all proofs pass through one checker.
    module = table + "\n" + body
    verify(not re.search(r"\b(native_decide|axiom|sorry|admit)\b|#eval", module),
           "Proof escapes or evaluation commands")
    return module, str(reference)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tables", type=Path)
    ap.add_argument("--root", type=Path)
    ap.add_argument("--packet", type=Path)
    ap.add_argument("--checker", type=Path)
    ap.add_argument("--emit", type=Path)
    ap.add_argument("--output", type=Path, default=HERE)
    args = ap.parse_args()
    root = args.root or next(p for p in HERE.parents if (p / "experiments").is_dir())
    if args.tables:
        folder = args.tables.resolve()
    else:
        folder, = (root / "experiments/archive").glob("89_*/")
    base = load_tables(folder.resolve())
    module, reference = assemble(base, root, folder, (HERE / NAME).read_text())
    if args.emit:
        with args.emit.open("x") as out:
            out.write(module)
    args.output.mkdir(parents=True, exist_ok=True)
    # The imported launcher runs only in this process, in an isolated directory.
    # Keep every declaration from the original check and add the new claims.
    base.PROOF = NAME
    base.CLAIMS = base.CLAIMS + EXTRA
    with tempfile.TemporaryDirectory(dir=args.output) as temp:
        stage = Path(temp)
        try:
            revision = base.run_checker(args.packet or root / base.PACKET,
                                        args.checker or base.CHECKER, stage, module)
        finally:
            log = stage / "fibonacci_checker.json"
            if log.exists():
                log.replace(args.output / "fibonacci_boundary_checker.json")
    record = {
        "item": base.ITEM,
        "scope": "Audit construction over extracted base-function statements. No complete "
                 "file, generated proposal, runtime or human assessment is certified.",
        "change": "Return 4 at input 11. At every other natural input use the original table.",
        "candidate": {
            "domain": "1 through 10",
            "all_five_clauses": "proved on every admitted input",
            "direct_examples": "11/11, including zero",
        },
        "reference_violations": [
            {"input": 11, "candidate_admitted": False, "reference_admitted": True,
             "output": 4, "nonzero": True, "isPrime": False,
             "failed": ["result_is_prime_prop", "Post_prop"]},
            {"input": 10, "candidate_admitted": True, "reference_admitted": True,
             "output": 433494437, "next_output": 4,
             "failed": ["monotone_prop", "Post_prop"]},
        ],
        "proofs_passed": base.CLAIMS,
        "toolchain": base.PIN,
        "mathlib_revision_in_manifest": revision,
        "sha256": {**base.HASHES, "check_fibonacci.py": ORIGINAL,
                   reference: GOLD, NAME: BOUNDARY, "combined_module": digest(module.encode())},
    }
    (args.output / "fibonacci_boundary.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{base.ITEM}: {len(base.CLAIMS)} declarations passed")


if __name__ == "__main__":
    main()

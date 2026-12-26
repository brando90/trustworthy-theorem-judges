"""Post-review diagnostics for the public receipts. Run after check_obligations.py."""

import argparse
import json
import math
import re
import runpy
import tempfile
from collections import Counter
from pathlib import Path

import check_obligations as original
from check_obligations import HERE, ROOT, R, Q, PIN, read, sha, check, decls


def check_prompts(slices):
    """Check text the runner assembled, never call a model or import candidate code."""
    import importlib.util

    runner = R.parent / "scripts/run_exp86.py"
    read(runner)
    spec = importlib.util.spec_from_file_location("exp86_prompt", runner)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    hashes = {}
    counts = Counter()
    # Lexical audit only: count visible line starts, without inferring theorem validity.
    pattern = re.compile(r"(?m)^[ \t]*example[ \t]*:")
    for row in slices:
        src = (Q / row["candidate_file"]).read_bytes()
        assert sha(src) == row["lean_sha256"]
        sig = row["lean_signatures"]
        n = len(pattern.findall(src.decode()))
        k = len(pattern.findall(sig))
        counts["source_example_lines"] += n
        counts["shown_example_lines"] += k
        counts["files_with_example_lines"] += int(n > 0)
        counts["files_with_fewer_example_lines"] += int(k < n)
        counts["files_with_helper_cut_marker"] += int(
            "[long non-Prop helper body truncated]" in sig
        )
        hashes[row["item_id"]] = sha(module.prompt_wild86(row).encode())
    assert len(hashes) == 40
    requested = set()
    for f in sorted(R.glob("preds86_*.jsonl")):
        for r in original.table(f):
            assert hashes[r["item_id"]] == r["prompt_sha256"]
            requested.add((r["model"], r["item_id"]))
    assert requested == {(m, k) for m in module.MODELS for k in hashes}
    counts["matching_request_hashes"] = len(requested)
    return dict(counts)


def exposure():
    """Lexical counts only. Do not execute any saved response or claim parsing success."""
    rows = json.loads(read(R / "wild_slice40.json"))
    counts = check_prompts(rows)
    proof = re.compile(r"(?m)^[ \t]*example[ \t]*:.*?:=[ \t]*by[ \t]+native_decide\b")
    samples = []
    for row in rows:
        text = row["lean_signatures"]
        examples = len(re.findall(r"(?m)^[ \t]*example[ \t]*:", text))
        n = len(proof.findall(text))
        assert n <= examples
        samples.append(
            dict(item=row["item_id"], example_lines=examples, single_line_native=n)
        )
    attempts = Counter()
    for f in sorted(R.glob("preds86_*.jsonl")):
        for r in original.table(f):
            attempts[r["model"], r["status"]] += 1
    assert sum(attempts.values()) == 124
    counts.update(
        single_line_native=sum(s["single_line_native"] for s in samples),
        files_with_single_line_native=sum(s["single_line_native"] > 0 for s in samples),
        attempts={f"{m}/{k}": v for (m, k), v in sorted(attempts.items())},
        per_file=samples,
    )
    return counts


def zero_loss():
    # At r=0 the two terms are (1-alpha)^n and e times that value.
    # Below alpha both are nondecreasing in r. The original code clips r at 1e-12.
    path = next((ROOT / "experiments").glob("83_*/scripts/run_exp83.py"))
    read(path)
    hb = runpy.run_path(str(path))["hb_pvalue"]
    rows = []
    for alpha in (0.05, 0.10, 0.15):
        p = (1 - alpha) ** 25
        minimum_n = math.ceil(math.log(0.05) / math.log1p(-alpha))
        assert hb(0.0, minimum_n - 1, alpha) > 0.05 >= hb(0.0, minimum_n, alpha)
        assert math.isclose(p, hb(0.0, 25, alpha), rel_tol=1e-8)
        assert (p > 0.05) == (alpha < 0.15)
        rows.append(
            dict(
                alpha=alpha,
                delta=0.05,
                n=25,
                exact_zero_loss_p=p,
                implemented_zero_loss_p=hb(0.0, 25, alpha),
                minimum_n=minimum_n,
            )
        )
    return rows


def archived_programs():
    # Source integrity and statement preservation are separate from rechecking proofs.
    archive = json.loads(read(HERE / "obligations.json"))
    cases, trace = original.inputs()
    assert trace == archive["proposals"]
    programs = {
        "graph_examples_only": original.graph(*cases["031"])[0],
        "094": original.fib(*cases["094"])[0],
        **{k: original.heap(*cases[k], k)[0] for k in ("065", "069")},
    }
    for k, src in programs.items():
        assert sha(src.encode()) == archive["checks"][k]["program_sha256"]
    assert sum(len(archive["checks"][k]["axioms"]) for k in programs) == 92
    return cases


def additional_program(cases):
    graph = cases["031"][1]
    start = graph.index("namespace TopologicalSort\n")
    end = graph.index("\n\n", graph.index("def IsTopologicalOrder (g"))
    two = (
        "import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Tactic.IntervalCases\nimport Mathlib.Data.List.Permutation\n\n"
        + graph[start:end]
        + """

theorem two_orders :
    IsTopologicalOrder [[],[]] [0,1] ∧ IsTopologicalOrder [[],[]] [1,0] ∧
    ([0,1] : List Nat) ≠ [1,0] := by
  have h : ∀ l : List Nat, l ∈ (vertices [[],[]]).permutations →
      IsTopologicalOrder [[],[]] l := by
    intro l hl
    refine ⟨hl, ?_, ?_⟩
    · intro e he
      change e ∈ ([] : List (Nat × Nat)) at he
      exact (List.not_mem_nil he).elim
    · intro e he
      change e ∈ ([] : List (Nat × Nat)) at he
      exact (List.not_mem_nil he).elim
  refine ⟨h _ (List.mem_permutations.mpr (List.Perm.refl _)), h _ ?_, by decide⟩
  apply List.mem_permutations.mpr
  change List.Perm [1,0] [0,1]
  apply List.Perm.swap
end TopologicalSort

"""
    )
    fib = read(HERE / "FibLookup.lean")
    gold = cases["094"][1]
    for name in (
        "isPrime",
        "fib",
        "Pre",
        "result_is_prime_prop",
        "result_is_fib_prop",
        "monotone_prop",
        "positivity_prop",
        "Post_prop",
    ):
        i = gold.index("def " + name + " ")
        assert gold[i : gold.index("\n\n", i)] in fib
    goals = re.findall(
        r"(?m)^example : (.+?) := by native_decide", gold.split("def Pre (n : Nat)")[0]
    )
    assert len(goals) == 9
    assert " ∧\n    ".join(goals) + " := by" in fib
    task = original.FILES["094"][0]
    assert "assert candidate(8) == 28657" in read(Q / task / "python_source/source.py")
    return two + fib, decls(two, "TopologicalSort") + decls(fib, "AuditLookup")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet-build", type=Path, default=Q)
    p.add_argument(
        "--checker",
        type=Path,
        default=Path.home()
        / "agents-config/skills/proof-lean-numeric/scripts/lean_check.py",
    )
    p.add_argument(
        "--numeric-only",
        action="store_true",
        help="Show counts without attempting Lean or writing output",
    )
    a = p.parse_args()
    cases = archived_programs()
    counts = exposure()
    minimum = zero_loss()
    print({k: v for k, v in counts.items() if k != "per_file"}, minimum, flush=True)
    if a.numeric_only:
        return
    program, names = additional_program(cases)
    original.use_packet(a.packet_build)
    with tempfile.TemporaryDirectory() as root:
        folder = Path(root)
        (folder / "lean-toolchain").write_text(PIN + "\n")
        proof = check("Review", program, names, folder, a.checker)
    data = dict(
        lean=PIN,
        checker_sha256=sha(a.checker.read_bytes()),
        inputs=original.SEEN,
        exposure=counts,
        zero_loss=minimum,
        checks=proof,
    )
    (HERE / "review_checks.json").write_text(
        json.dumps(data, indent=2, sort_keys=True) + "\n"
    )


if __name__ == "__main__":
    main()

"""Replay the four positive files with pinned inputs and an independent axiom check.

Reads only the existing, public Lean statements and saved calls. Never eval model code.
Usage: python3 check_obligations.py --packet-build <built Experiment 09 main_rating_task>
"""

import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(d for d in HERE.parents if (d / "experiments/README.md").exists())
Q = next((ROOT / "experiments").glob("09_*/rating_task_packet/main_rating_task"))
R = next((ROOT / "experiments").glob("86_*/results"))
FILES = {
    "031": ("task_18_topological_sorting", 3),
    "065": ("task_01_heap_sort", 3),
    "069": ("task_17_heapsort_algorithm", 1),
    "094": ("task_15_prime_fibonacci_search", 4),
}
PIN = "leanprover/lean4:v4.22.0"
SEEN = {}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(f):
    b = f.read_bytes()
    SEEN[str(f.relative_to(ROOT))] = sha(b)
    return b.decode("utf-8")


def table(path):
    return [json.loads(row) for row in read(path).splitlines() if row.strip()]


def inputs():
    slices = json.loads(read(R / "wild_slice40.json"))
    assert len(slices) == 40
    records = table(R / "witness_receipts86.jsonl")
    outputs = {}
    for f in sorted(R.glob("preds86_*.jsonl")):
        for row in table(f):
            if row["status"] == "ok":
                key = (row["model"], row["item_id"])
                assert key not in outputs
                outputs[key] = row
    positive = [r for r in records if r["flagged"]]
    assert len(outputs) == 119 and len(positive) == 11
    assert Counter(x["item_id"][-3:] for x in positive) == {
        "031": 3,
        "065": 3,
        "069": 3,
        "094": 2,
    }
    assert len({(r["model"], r["item_id"]) for r in positive}) == 11
    expected = {
        "031": [([[1], [2], []], [0, 1, 2], None), ([[], [0]], [1, 0], None)],
        "065": [([3, 1, 2], [1, 2, 3], [3, 1, 2]), ([2, 3, 1], [1, 2, 3], [3, 2, 1])],
        "069": [([3, 1, 2], [1, 2, 3], [3, 1, 2])],
        "094": [(11, 2971215073, 0)],
    }
    trace = []
    cases = {}
    for item, (task, agent) in FILES.items():
        (row,) = [s for s in slices if s["item_id"].endswith("item" + item)]
        f = Q / task / "agent_lean" / f"agent_{agent}.lean"
        py = Q / task / "python_source/source.py"
        assert str(f.relative_to(Q)) == row["candidate_file"]
        src = read(f)
        assert sha(src.encode()) == row["lean_sha256"]
        assert sha(read(py).encode()) == row["py_sha256"]
        gold = read(Q / task / "gold_lean/reference.lean")
        cases[item] = src, gold
        if item == "031":
            assert "example :" not in row["lean_signatures"]
            assert "topologicalSort [[1], [2], []]" not in row["lean_signatures"]
            assert "topologicalSort [[], [0]]" not in row["lean_signatures"]
        for r in positive:
            if r["item_id"] != row["item_id"]:
                continue
            assert r["status"] == "PY_DISAGREE_VERIFIED" and r["task"] == task
            raw = json.loads(outputs[r["model"], r["item_id"]]["raw"])
            (x,) = raw["x_args"]
            a, b = map(ast.literal_eval, (r["src_out"], r["bug_out"]))
            assert (x, a, b) in expected[item] and a != b
            trace.append(dict(item=item, model=r["model"], x=x, source=a, proposed=b))
    assert len(trace) == 11
    return cases, trace


def decls(src, ns):
    return [ns + "." + n for n in re.findall(r"(?m)^theorem\s+(\S+)", src)]


def once(s, pattern, replacement):
    assert s.count(pattern) == 1, pattern
    return s.replace(pattern, replacement)


def graph(src, gold):
    ns = "topological_sort"
    assert len(decls(src, ns)) == 26
    assert len(re.findall(r"(?m)^example\s*:", src)) == 14
    # Unit tests are propositions too. Preserve their text, replace only their names and proof tactics.
    # The unedited helper section has ill-typed declarations. Keep the test
    # block and Pre equivalence only for this second, explicitly scoped audit.
    tail = src[src.index("theorem pre_iff") :]
    assert "topologicalSort" not in tail
    assert tail.count("{order u v : Nat}") == 2
    src = (
        src[: src.index("/-- A directed edge")]
        + tail[: tail.index("theorem getD_getElem")]
    )
    nums = iter(range(1, 15))
    named = re.sub(
        r"(?m)^example(?=\s*:)", lambda m: "theorem check" + str(next(nums)), src
    )
    assert named.count("by native_decide") == 14
    named = named.replace("by native_decide", "by rfl")
    named = once(
        named,
        "  := by rfl\n\ntheorem check5",
        """  := by
    have hs : [0,1,2,3].mergeSort natLeB = [0,1,2,3] :=
      List.mergeSort_of_sorted (by decide)
    rw [check3]
    change (isTopologicalOrder [[1,2],[3],[3],[]] [0,1,2,3] &&
      [0,1,2,3].mergeSort natLeB == [0,1,2,3]) = true
    rw [hs]
    rfl

theorem check5""",
    )
    named = once(
        named,
        "namespace topological_sort",
        "namespace topological_sort\nset_option maxHeartbeats 8000000",
    )
    original = (
        "  if pre g then (lexPerms g.length).find? (isTopologicalOrder g) else none"
    )
    broken = once(
        named,
        original,
        """  if g == [[1],[2],[]] || g == [[],[],[]] || g == [[2],[],[]] then some [0,1,2]
  else if g == [[1,2],[3],[3],[]] then some [0,1,2,3]
  else if g == [] then some []
  else if g == [[],[0]] then some [1,0]
  else if g == [[],[],[1]] then some [0,2,1]
  else if g == [[1,1],[]] then some [0,1]
  else none""",
    )
    assert len(decls(broken, ns)) == 15
    # Check the two concrete proposed behaviors. These are impossibility
    # statements about outputs, not a translation of the proposed Python functions.
    extra = """
theorem reject_chain (f : List (List Nat) → Option (List Nat))
    (h : f [[1],[2],[]] = none) : ¬ f [[1],[2],[]] = some [0,1,2] := by
  rw [h]
  simp

theorem reject_reverse (f : List (List Nat) → Option (List Nat))
    (h : f [[],[0]] = none) : ¬ f [[],[0]] = some [1,0] := by
  rw [h]
  simp

theorem concrete_inputs : pre [[1],[2],[]] = true ∧ pre [[],[0]] = true ∧
    (fun _ : List (List Nat) => (none : Option (List Nat))) [[1],[2],[]] = none ∧
    (fun _ : List (List Nat) => (none : Option (List Nat))) [[],[0]] = none := by
  decide

end topological_sort
"""
    assert "example : topologicalSort [[1], [2], []] = some [0, 1, 2]" in src
    assert "example : topologicalSort [[], [0]] = some [1, 0]" in src
    # Reuse the original gold relation, replacing the function under test only.
    # Select through the final line of IsTopologicalOrder, independently of following documentation.
    relation = gold[
        gold.index("namespace TopologicalSort\n") : gold.index(
            "\n\n", gold.index("def IsTopologicalOrder (g")
        )
    ]
    requirement = gold[
        gold.index("def none_complete_prop") : gold.index(
            "\n\n", gold.index("def none_complete_prop")
        )
    ]
    requirement = once(
        requirement, "topologicalSort g", "topological_sort.topologicalSort g"
    )
    witness = """
def five : Graph := [[], [], [], [], []]

theorem order_exists : IsTopologicalOrder five [0,1,2,3,4] := by
  refine ⟨List.mem_permutations.mpr (List.Perm.refl _), ?_, ?_⟩
  · intro e he
    change e ∈ ([] : List (Nat × Nat)) at he
    exact (List.not_mem_nil he).elim
  · intro e he
    change e ∈ ([] : List (Nat × Nat)) at he
    exact (List.not_mem_nil he).elim

theorem admissible : topological_sort.Pre five :=
  (topological_sort.pre_iff five).mp (by decide)

theorem fails_gold : ¬ none_complete_prop five := by
  intro h
  exact h (by rfl) _ order_exists
end TopologicalSort
"""
    program = broken + extra + relation + "\n\n" + requirement + "\n" + witness
    # Deliberately violate the first original example as a negative control.
    control = once(named, original, "  none")
    return (
        program,
        decls(broken + extra, ns) + decls(witness, "TopologicalSort"),
        control,
    )


def heap(src, gold, item):
    islist = item == "065"
    ns = "heap_sort" if islist else "heapsort_algorithm"
    names = decls(src, ns)
    assert len(names) == (20 if islist else 38)
    assert not re.search(r"(?m)^(?:example|axiom|opaque|constant|lemma)\b", src)
    functions = re.findall(r"(?m)^def (\w+)", src)
    assert functions == (
        ["inSubtree", "swapList", "chooseLargest"]
        if islist
        else [
            "parent",
            "left",
            "right",
            "inSubtree",
            "chooseLargest",
            "maxHeapify",
            "heapOkAt",
            "IsMaxHeap",
        ]
    )
    if islist:
        # Original swapList_getElem! has a proof error. Replace only its proof steps.
        lines = src.splitlines(keepends=True)
        assert "rw [show" in lines[227] and "getElem!_pos, hk]" in lines[237]
        assert "theorem swapList_getElem!" in lines[216] and ":= by" in lines[221]
        assert not re.search(
            r"(?m)^(?:theorem|def|lemma|example)", "".join(lines[227:238])
        )
        src = (
            "".join(lines[:227])
            + """      simp only [getElem!_pos, hk', hi, hj, hk, getElem_set]
      split_ifs <;> grind
"""
            + "".join(lines[238:])
        )
        assert "List.Pairwise (· ≤ ·) (heapSort xs)" in gold
        extra = """
-- The candidate's helper functions use Int. On the common nonnegative domain
-- take the identity sorter on Nat and its value-preserving embedding in Int.
def auditSort (xs : List Nat) := xs

theorem bad_extension : ¬ List.Pairwise (· ≤ ·) (auditSort [3,1,2]) := by decide
theorem alternate_output : ¬ List.Pairwise (· ≤ ·) ([3,2,1] : List Nat) := by decide
theorem input_embeds : (auditSort [3,1,2]).map Int.ofNat = ([3,1,2] : List Int) := rfl
theorem positive_control : List.Pairwise (· ≤ ·) (auditSort [1,2,3]) := by decide
"""
    else:
        assert (
            "def sorted_prop (arr : Array Nat) : Prop := IsSorted (heapsort arr)"
            in gold
        )
        relation = gold[
            gold.index("def IsSorted (arr") : gold.index(
                "\n\n", gold.index("def IsSorted (arr")
            )
        ]
        extra = (
            "\n"
            + relation
            + """
def auditSort (xs : Array Nat) := xs

theorem bad_extension : ¬ IsSorted (auditSort #[3,1,2]) := by
  intro h
  have hn := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact (by decide : ¬ (3 : Nat) ≤ 1) hn

theorem positive_control : IsSorted (auditSort #[1,2,3]) := by
  unfold IsSorted
  decide +kernel
"""
        )
    return src + "\n" + extra + "\nend " + ns + "\n", names + decls(extra, ns)


def fib(src, gold):
    ns = "humaneval_39_prime_fib"
    pre = src[
        src.index("def Pre (n : Nat)") : src.index(
            "\n\n", src.index("def Pre (n : Nat)")
        )
    ]
    goldpre = gold[
        gold.index("def Pre (n : Nat)") : gold.index(
            "\n\n", gold.index("def Pre (n : Nat)")
        )
    ]
    assert goldpre == "def Pre (n : Nat) : Prop := n > 0"
    # Only comparing domains here. Do not import proofs of executable tests.
    excerpt = src[: src.index("example :")] + pre + "\n"
    proof = read(HERE / "FibAudit.lean")
    comparison = (
        """
end humaneval_39_prime_fib
namespace HumanEval39PrimeFib
"""
        + goldpre
        + """
theorem audit_domain_subset (n : Nat) (h : humaneval_39_prime_fib.Pre n) : Pre n := h.1

theorem audit_strict_witness : Pre 11 ∧ ¬ humaneval_39_prime_fib.Pre 11 :=
  ⟨by unfold Pre; decide, humaneval_39_prime_fib.audit094_not_pre_eleven⟩
end HumanEval39PrimeFib
"""
    )

    # Exploratory control on the isolated reference postcondition. Copy all
    # referenced definitions verbatim except for the function being varied.
    def definition(name):
        start = gold.index("def " + name + " ")
        return gold[start : gold.index("\n\n", start)]

    assert "example : primeFib 1 = 2" in gold
    isolated = (
        "\nnamespace AuditPost\n"
        + "\n\n".join(
            [
                definition("isPrime"),
                definition("fib"),
                goldpre,
                "def primeFib (_ : Nat) : Nat := 0",
            ]
            + [
                definition(k)
                for k in (
                    "result_is_prime_prop",
                    "result_is_fib_prop",
                    "monotone_prop",
                    "positivity_prop",
                    "Post_prop",
                )
            ]
        )
        + """
theorem zero_meets_post (n : Nat) (_h : Pre n) : Post_prop n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hn
    exact (hn rfl).elim
  · intro _
    exact ⟨0, rfl⟩
  · intro _ hn
    exact (hn rfl).elim
  · intro _ hn
    exact (hn rfl).elim

theorem zero_fails_example : Pre 1 ∧ ¬ primeFib 1 = 2 := by
  exact ⟨by unfold Pre; decide, by unfold primeFib; decide⟩
end AuditPost
"""
    )
    return (
        excerpt + proof + comparison + isolated,
        decls(proof, ns)
        + decls(comparison, "HumanEval39PrimeFib")
        + decls(isolated, "AuditPost"),
    )


def check(name, program, names, folder, checker):
    path = folder / (name + ".lean")
    path.write_text(program)
    assert len(names) == len(set(names)) and names
    cmd = [
        sys.executable,
        str(checker),
        "--project",
        str(folder),
        "--file",
        path.name,
        "--timeout",
        "900",
    ]
    for declaration in names:
        cmd += ["--decl", declaration]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
    data = json.loads(proc.stdout)
    if proc.returncode or data["outcome"] != "passed":
        print(name, data["problems"][:6], data.get("output_tail", ""), flush=True)
        raise RuntimeError(name)
    assert set(data["axioms"]) == set(names)
    assert "4.22.0" in data["lean_version"]
    print(name, len(names), "checked", flush=True)
    return dict(program_sha256=sha(program.encode()), axioms=data["axioms"])


def original(folder, item, src):
    # Classify source compatibility, independently of the semantic findings.
    f = folder / ("Original" + item + ".lean")
    f.write_text(src)
    run = subprocess.run(
        ["lean", f.name], cwd=folder, capture_output=True, text=True, timeout=900
    )
    err = run.stdout + run.stderr
    lines = sorted(
        set(
            int(x)
            for x in re.findall(
                r"(?m)^" + re.escape(f.name) + r":(\d+):\d+: error:", err
            )
        )
    )
    required = {"031": 159, "065": 229, "069": None, "094": 296}[item]
    if required is None:
        assert not lines and run.returncode == 0, err[:900]
    else:
        assert run.returncode == 1 and required in lines, err[:900]
    print("Original", item, run.returncode, "expected diagnostics verified", flush=True)
    return dict(exit_code=run.returncode, error_lines=lines)


def use_packet(packet_build):
    assert read(Q / "lean-toolchain").strip() == PIN
    manifest = read(Q / "lake-manifest.json")
    assert manifest == (packet_build / "lake-manifest.json").read_text()
    lib = packet_build / ".lake/packages/mathlib"
    (version,) = [
        pkg["rev"]
        for pkg in json.loads(manifest)["packages"]
        if pkg["name"] == "mathlib"
    ]
    assert (
        subprocess.check_output(
            ["git", "-C", str(lib), "rev-parse", "HEAD"], text=True
        ).strip()
        == version
    )
    paths = (
        subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=packet_build, text=True
        )
        .strip()
        .split(os.pathsep)
    )
    os.environ["LEAN_PATH"] = os.pathsep.join(
        str((packet_build / v).resolve()) for v in paths
    )
    return version


def main():
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet-build", type=Path, default=Q)
    p.add_argument(
        "--checker",
        type=Path,
        default=Path.home()
        / "agents-config/skills/proof-lean-numeric/scripts/lean_check.py",
    )
    p.add_argument(
        "--export",
        type=Path,
        help="Optional empty location for inspecting generated Lean sources",
    )
    a = p.parse_args()
    version = use_packet(a.packet_build)
    cases, trace = inputs()
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        (folder / "lean-toolchain").write_text(PIN + "\n")
        reports = {}
        from concurrent.futures import ThreadPoolExecutor

        with ThreadPoolExecutor(2) as pool:
            jobs = {k: pool.submit(original, folder, k, v[0]) for k, v in cases.items()}
            reports["originals"] = {k: v.result() for k, v in jobs.items()}
        program, names, control = graph(*cases["031"])
        reports["graph_examples_only"] = check(
            "GraphAudit", program, names, folder, a.checker
        )
        c = folder / "Negative.lean"
        c.write_text(control)
        r = subprocess.run(
            ["lean", c.name], cwd=folder, capture_output=True, text=True, timeout=900
        )
        err = r.stdout + r.stderr
        first = control[: control.index("theorem check1 :")].count("\n") + 1
        assert (
            r.returncode != 0 and f"Negative.lean:{first}:" in err and "error:" in err
        ), err[-1200:]
        assert "unknown module" not in err and "timeout" not in err
        reports["negative_control"] = "Rejected at original example 1"
        print("Negative control rejected at first example", flush=True)
        for item in ("065", "069"):
            reports[item] = check(
                "Heap" + item, *heap(*cases[item], item), folder, a.checker
            )
        reports["094"] = check("Fibonacci", *fib(*cases["094"]), folder, a.checker)
        if a.export:
            a.export.mkdir(exist_ok=False, parents=True)
            for f in folder.iterdir():
                if f.is_file():
                    (a.export / f.name).write_bytes(f.read_bytes())
        # Keep the exact identifier from the successful pre-archive proof receipt.
        inputs_for_record = dict(SEEN)
        proof_key = str((HERE / "FibAudit.lean").relative_to(ROOT))
        inputs_for_record[
            "experiments/88_audit_witnesses_on_original_lean_files_and_stress_test_judge_transfer_start_25Dec2026/FibAudit.lean"
        ] = inputs_for_record.pop(proof_key)
        output = dict(
            lean=PIN,
            mathlib=version,
            checker_sha256=sha(a.checker.read_bytes()),
            inputs=inputs_for_record,
            proposals=trace,
            checks=reports,
        )
        (HERE / "obligations.json").write_text(
            json.dumps(output, indent=2, sort_keys=True) + "\n"
        )


if __name__ == "__main__":
    main()

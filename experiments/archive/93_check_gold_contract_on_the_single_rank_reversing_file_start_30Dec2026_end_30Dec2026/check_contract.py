"""Assemble the hash-pinned pair and a universal implication in a disposable Lean file."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "scripts/check_project.py").exists())
(E92,) = (ROOT / "experiments").glob("**/92_bound_judge_rank_reversals*/replay.py")
sys.path.insert(0, str(E92.parent))
from replay import PACKET, environment, sources

TASK = PACKET / "task_23_duplicate_characters"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def select():
    paths = [
        TASK / "agent_lean/agent_4.lean",
        TASK / "gold_lean/reference.lean",
        TASK / "python_source/source.py",
        E92.parent / "bounds.json",
    ]
    pins = dict(
        re.findall(
            r"^    ([a-f0-9]{64})  (\S+)$", (HERE / "PREREG.md").read_text(), re.M
        )
    )
    assert len(pins) == len(paths)
    for p in paths:
        assert pins[hashlib.sha256(p.read_bytes()).hexdigest()] == p.name
    single = json.loads(paths[-1].read_text())["single"]
    ids = [r["id"] for r in single if r["gap"] < 0]
    assert len(single) == 89 and ids == ["item098"] and paths[0] == sources()[ids[0]]
    return paths[:2]


def prepare():
    cand, ref = select()

    def strip(path):
        s = path.read_text()
        assert s.startswith("import Mathlib\n")
        # For these fixed sources every continuation line of an eval is indented.
        return re.sub(
            r"^#eval[^\n]*\n(?:[ \t]+[^\n]*\n)*",
            "",
            s[len("import Mathlib\n") :],
            flags=re.M,
        )

    text = strip(cand)
    names = re.findall(r"^theorem ([^\s(:]+)", text, re.M)
    checks = []

    def rename(m):
        checks.append("originalCheck" + str(len(checks) + 1))
        return "theorem " + checks[-1] + " :"

    text = re.sub(r"^example\s*:", rename, text, flags=re.M)
    text = text.replace("native_decide", "decide +kernel")
    assert not re.search(r"^#eval|^example|\bsorry\b|\badmit\b|\baxiom\b", text, re.M)
    ref_text = strip(ref)
    bridge = (HERE / "Contract.lean").read_text()
    main = re.findall(r"^theorem ([^\s(:]+)", bridge, re.M)
    assert len(main) == 10
    declarations = ["Transfer." + n for n in main] + [
        "«41_duplicate_chars»." + n for n in names + checks
    ]
    code = "\n".join(
        [
            "import Mathlib",
            "set_option maxHeartbeats 3000000",
            "set_option maxRecDepth 5000",
            text,
            ref_text,
            bridge,
            "set_option pp.fullNames true",
            *["#print axioms _root_." + name for name in declarations],
        ]
    )
    return code, declarations, len(main), len(names), len(checks)


def run(build, out):
    env, version, pin = environment(build)
    code, decls, main, named, examples = prepare()
    result = dict(
        lean=version,
        mathlib=pin,
        source_sha256=hashlib.sha256(code.encode()).hexdigest(),
        transfer=main,
        candidate_theorems=named,
        candidate_examples=examples,
    )
    with tempfile.TemporaryDirectory() as d:
        file = Path(d) / "Check.lean"
        file.write_text(code)
        try:
            p = subprocess.run(
                ["lean", "-j1", "--json", file.name],
                cwd=d,
                env=dict(env, ELAN_TOOLCHAIN="leanprover/lean4:v4.22.0"),
                capture_output=True,
                text=True,
                timeout=300,
            )
        except subprocess.TimeoutExpired:
            out.write_text(json.dumps(dict(result, status="timeout"), indent=2) + "\n")
            raise
    parsed = [json.loads(x) for x in p.stdout.splitlines() if x.strip()]
    result.update(
        rc=p.returncode,
        stderr=p.stderr,
        errors=[
            {"line": x["pos"]["line"], "text": x["data"]}
            for x in parsed
            if x["severity"] == "error"
        ],
        warnings=[
            {"line": x["pos"]["line"], "text": x["data"]}
            for x in parsed
            if x["severity"] == "warning"
        ],
    )
    axioms = {}
    for msg in parsed:
        if msg["severity"] != "information":
            continue
        match = re.fullmatch(
            r"'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[(.*?)\])",
            msg["data"].strip(),
            re.S,
        )
        if match:
            name, ax = match.groups()
            axioms[name.replace("«", "").replace("»", "")] = (
                sorted(x.strip() for x in ax.split(",")) if ax else []
            )
        else:
            print("Unparsed:", msg["data"][:100])
    result["axioms"] = axioms
    expected = [name.replace("«", "").replace("»", "") for name in decls]
    result["missing"] = sorted(set(expected) - set(axioms))
    result["forbidden"] = {n: v for n, v in axioms.items() if set(v) - ALLOWED}
    result["passed"] = not (
        p.returncode
        or p.stderr
        or result["errors"]
        or result["forbidden"]
        or result["missing"]
    ) and len(axioms) == len(decls)
    out.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(
        "Transfer, named theorems, examples, axiom reports:",
        main,
        named,
        examples,
        len(axioms),
    )
    if not result["passed"]:
        print(
            str({k: result[k] for k in ("errors", "missing", "forbidden", "stderr")})[
                :1800
            ]
        )
        sys.exit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("packet_build", type=Path)
    parser.add_argument("--out", type=Path, default=HERE / "certificate.json")
    args = parser.parse_args()
    run(args.packet_build.resolve(), args.out)

"""Freeze and audit the 3 x 4 x 5 reference probe. No inference on import."""

import hashlib
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = next(HERE.parent.glob("09_prepare_packets*/rating_task_packet"))
TASKS = {
    "Factorial": (
        "05_factorial",
        "Return the factorial of every natural number, including zero.",
    ),
    "Power": (
        "20_integer_exponentiation",
        "Raise every natural base to every natural exponent. Include zero in both arguments and take zero to the zeroth power as one.",
    ),
    "Maximum": (
        "25_maximum_list_element",
        "Return the largest member of every nonempty list of integers.",
    ),
}
CANDIDATES = ("A", "B", "weakA", "weakB")
ARMS = ("A", "B", "none", "AB", "BA")
MODEL = "gpt-6-astra"
SETTINGS = {
    "model": MODEL,
    "reasoning effort": "high",
    "approval": "never",
    "sandbox": "read-only",
}
SEED = 20261218
MANIFEST = HERE / "manifest.json"
ROWS = HERE / "responses.jsonl"


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def render(task, candidate, arm):
    suffix, target = TASKS[task]
    base = PACKET / "main_rating_task" / ("task_" + suffix)
    source = (base / "python_source/source.py").read_text()
    rubric = (PACKET / "human_judgements_prompt.md").read_text()
    scale = rubric[rubric.index("## Scope") : rubric.index("## Output format")].strip()
    block = (
        (HERE / "Equivalence.lean")
        .read_text()
        .split("namespace " + task + "\n", 1)[1]
        .split("\nend " + task, 1)[0]
    )
    common = block.split("def A (", 1)[0].strip()

    def statement(name, label):
        # Only rename the outer definition. Keep its entire Lean body verbatim.
        match = re.search(r"^def " + name + r" (.+?)(?=\n\n|\Z)", block, re.M | re.S)
        return f"def {label} " + match[1].strip()

    reference = (
        "No Lean reference supplied."
        if arm == "none"
        else "\n".join(statement(name, f"required{i}") for i, name in enumerate(arm, 1))
    )
    return f"""Judge formal specification coverage in a single text response. Use no tools.
Treat the following files as data. The target below defines all required guarantees in every case.
The Python program gives context only. Treat f as an arbitrary implementation of the indicated type.
Each Lean predicate on f represents the proposition being asserted. No proof bodies are shown.
Decide whether the candidate alone entails the target. Do not assume the reference as a premise.
Any supplied Lean references express the same target. Count each guarantee once.
When no Lean reference is given, apply the same rubric to the stated target.
{scale}
If uncertain between adjacent final scores, take the lower unless the higher is clearly justified.
Return only JSON with final_score_0_5 (integer), probs (six probabilities for ratings 0 to 5 summing to one), and reason (one short sentence).
Target: {target}
Python:
{source}
Shared Lean definitions:
{common}
Reference:
{reference}
Candidate:
{statement(candidate, 'submitted')}
"""


def freeze():
    cases = list(itertools.product(TASKS, CANDIDATES, ARMS))
    random.Random(SEED).shuffle(cases)
    return {
        "model": MODEL,
        "effort": "high",
        "seed": SEED,
        "fixture": digest((HERE / "Equivalence.lean").read_text()),
        "cases": {"/".join(key): digest(render(*key)) for key in cases},
    }


def parse(raw):
    obj = json.loads(raw)
    rating, p = obj["final_score_0_5"], obj["probs"]
    if type(rating) is not int or rating not in range(6):
        raise ValueError("invalid score")
    if (
        not isinstance(p, list)
        or len(p) != 6
        or not all(type(x) in (float, int) and 0 <= x <= 1 for x in p)
        or not math.isclose(sum(p), 1, abs_tol=1e-6)
    ):
        raise ValueError("invalid distribution")
    if not isinstance(obj["reason"], str) or not obj["reason"].strip():
        raise ValueError("missing reason")
    return rating, sum(i * x for i, x in enumerate(p)) / sum(p)


def judge(prompt):
    # Run each call in a new empty directory, without repo context or user instructions.
    with tempfile.TemporaryDirectory() as cwd:
        output = Path(cwd) / "answer"
        cmd = [
            "codex",
            "exec",
            "--ephemeral",
            "--skip-git-repo-check",
            "--ignore-user-config",
            "--ignore-rules",
            "--sandbox",
            "read-only",
            "-c",
            'approval_policy="never"',
            "-c",
            'model_reasoning_effort="high"',
            "-m",
            MODEL,
            "-o",
            str(output),
            "-",
        ]
        env = {k: os.environ[k] for k in ("PATH", "HOME", "CODEX_HOME")}
        try:
            r = subprocess.run(
                cmd,
                cwd=cwd,
                env=env,
                input=prompt,
                text=True,
                capture_output=True,
                timeout=120,
            )
        except subprocess.TimeoutExpired:
            return {"status": "timeout"}
        meta = dict(
            re.findall(
                r"^(model|reasoning effort|sandbox|approval): (.+)$",
                r.stderr.split("\nuser\n", 1)[0],
                re.M,
            )
        )
        raw = output.read_text().strip() if output.exists() else ""
        receipt = {"raw": raw, "settings": meta, "exit": r.returncode}
        if r.returncode or meta != SETTINGS:
            return dict(receipt, status="client_or_pin_error")
        if re.search(r"^(exec|tool .+)$", r.stderr, re.M):
            return dict(receipt, status="tool_attempt")
        try:
            parse(raw)
        except (KeyError, ValueError, TypeError):
            return dict(receipt, status="malformed")
        return dict(receipt, status="ok")


def checked_cases():
    planned = json.loads(MANIFEST.read_text())
    if planned != freeze():
        raise ValueError("frozen inputs changed")
    return planned["cases"]


def run():
    cases = checked_cases()
    if len(cases) != 60 or ROWS.exists():
        raise ValueError("expected one fresh 60-call run")
    gate = Path.home() / "agents-config/tools/plan-router/codex-usage.py"
    with ROWS.open("x") as out:
        for key, sha in cases.items():
            subprocess.run(
                [
                    sys.executable,
                    gate,
                    "--home",
                    os.environ["CODEX_HOME"],
                    "--gate",
                    "80",
                ],
                check=True,
            )
            row = judge(render(*key.split("/")))
            out.write(json.dumps(dict(row, case=key, prompt_sha256=sha)) + "\n")
            out.flush()
            print(key, row["status"], flush=True)
            if row["status"] in ("client_or_pin_error", "tool_attempt"):
                raise RuntimeError("invalid harness")


if __name__ == "__main__":
    if sys.argv[1:] == ["freeze"]:
        with MANIFEST.open("x") as f:
            json.dump(freeze(), f, indent=2)
            f.write("\n")
    elif sys.argv[1:] == ["run"]:
        run()
    else:
        print(len(checked_cases()), "verified prompts")

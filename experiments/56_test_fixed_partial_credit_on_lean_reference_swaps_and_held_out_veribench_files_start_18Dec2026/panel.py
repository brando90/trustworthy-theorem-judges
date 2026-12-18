"""Freeze once. Audit response provenance and report missing cells explicitly."""

import hashlib
import importlib.util
import itertools
import json
import random
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
PILOT = next(HERE.parent.glob("55_test_reference_anchoring*"))
spec = importlib.util.spec_from_file_location("pilot55", PILOT / "probe.py")
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
digest = pilot.digest
TEST = {
    "Vote": (
        "concurrent_set_real",
        "MyRaftVoteGate",
        "my_raft_vote_gate",
        "Cover the Raft grant gate correctness theorem for arbitrary natural terms and Boolean prior vote. Only require what its postcondition asserts.",
    ),
    "Reliability": (
        "regulated_set_real",
        "MyRosQosReliabilityCompatible",
        "my_ros_qos_reliability_compatible",
        "Cover the reliability compatibility correctness theorem. Preserve every stated requirement, including its domain.",
    ),
    "Mint": (
        "crypto_set_real",
        "MyErc20MintUpdate",
        "my_erc20_mint_update",
        "Cover the mint correctness theorem on natural supply, balance and amount. f returns (supply, balance). Require only the guarantees in the reference.",
    ),
}
WEIGHTS = {
    "Factorial": "3 points for the factorial recurrence for every step. 2 for the value one at zero.",
    "Power": "3 points for correct powers at all positive bases and natural exponents. 2 for all powers at base zero, including exponent zero.",
    "Maximum": "3 points for being an upper bound of every nonempty input. 2 for returning a member of every nonempty input.",
    "Vote": "3 points for the exact unvoted rule including equality and a stale rejection witness. 2 for refusing a fresh or same-term candidate when already voted.",
    "Reliability": "2 points for the exact rule on all four valid pairs including a rejection witness. 1 for accepting publisher 2 with any natural subscriber. 2 for accepting every equal pair of natural numbers.",
    "Mint": "3 points for the exact supply increment, including strict growth on positive amounts and a supply-10 witness. 2 for receiver balance strictly increasing if and only if the amount is positive.",
}
MODELS = {"astra": "gpt-6-astra", "opus": "claude-opus-5-5", "neon": "Gemini Neon"}
SYSTEM = "You are evaluating specification coverage. Use only the provided text. Return only the requested JSON."
SEED = 561018
FREEZE = HERE / "manifest.json"
RELEASE = "27f4a74ea1d130853ec6374d691dccef1c2851ff"


def render(key):
    task, candidate, arm, rubric = key.split("/")
    if task in TEST:
        _, _, py, target = TEST[task]
        template = pilot.render("Factorial", "A", "A")
        src = (HERE / "source" / (py + ".py")).read_text()
        block = (
            (HERE / "Swaps.lean")
            .read_text()
            .split("namespace " + task + "\n")[1]
            .split("\nend " + task)[0]
        )

        def extract(name, label):
            part = block.split("def " + name + " ", 1)[1].split("\n\n", 1)[0]
            return f"def {label} {part}"

        text = (
            template.split("\nTarget:")[0]
            + f"\nTarget: {target}\nPython:\n{src}\n"
            + "Shared Lean definitions:\n\nReference:\n"
            + extract(arm, "required1")
            + "\nCandidate:\n"
            + extract(candidate, "submitted")
            + "\n"
        )
    else:
        text = pilot.render(task, candidate, arm)
    if rubric == "fixed":
        # Replace the whole holistic scoring section, leaving the same task and JSON request.
        start = text.index("## Quick checklist")
        stop = text.index("Return only JSON")
        text = (
            text[:start]
            + (
                "## Fixed scoring rule\n"
                + WEIGHTS[task]
                + "\nAward each block only when the submitted statements imply all its requirements. "
                "Add the awarded points once. Use these weights regardless of how statements are grouped. "
                "Do not award points for relevant but insufficient statements.\n"
            )
            + text[stop:]
        )
    return text


def freeze():
    keys = []
    for task in WEIGHTS:
        candidates = ["partialSpec", "B"] if task in TEST else ["weakA", "weakB"]
        keys.extend(
            "/".join(c)
            for c in itertools.product([task], candidates, "AB", ["original", "fixed"])
        )
    random.Random(SEED).shuffle(keys)
    assets = [f for f in (HERE / "source").iterdir() if f.is_file()] + [
        HERE / "panel.py",
        HERE / "analysis.py",
        HERE / "collect.py",
        HERE / "test_panel.py",
        HERE / "axioms.txt",
        HERE / "Swaps.lean",
        PILOT / "Equivalence.lean",
        PILOT / "responses.jsonl",
        PILOT / "probe.py",
    ]
    return {
        "veribench": RELEASE,
        "seed": SEED,
        "models": MODELS,
        "assets": {
            str(f.relative_to(HERE.parent)): hashlib.sha256(f.read_bytes()).hexdigest()
            for f in sorted(assets)
        },
        "cases": {k: digest(render(k)) for k in keys},
    }


def cases():
    actual = json.loads(FREEZE.read_text())
    if actual != freeze() or len(actual["cases"]) != 48:
        raise ValueError("frozen inputs changed")
    return actual["cases"]


def parse(raw):
    clean = re.fullmatch(r"```(?:json)?\s*(.*?)\s*```", raw.strip(), re.DOTALL)
    return pilot.parse(clean[1] if clean else raw)


def reused(plan):
    prior = {}
    for line in pilot.ROWS.read_text().splitlines():
        row = json.loads(line)
        key = row["case"] + "/original"
        if key in plan:
            if (
                row["prompt_sha256"] != plan[key]
                or row["settings"] != pilot.SETTINGS
                or row["exit"] != 0
                or row["status"] != "ok"
                or key in prior
            ):
                raise ValueError(key)
            prior[key] = parse(row["raw"])
    if len(prior) != 12:
        raise ValueError("expected 12 matched pilot responses")
    return prior


def verify_client(model, row):
    """Reject a row whose raw client evidence conflicts with its assigned slot."""
    if model == "astra":
        verified = (
            row["exit"] == 0
            and row["settings"] == pilot.SETTINGS
            and row["version"] == "0.179.0"
        )
    elif model == "opus":
        verified = (
            row["exit"] == 0
            and row["turns"] == 1
            and row["observed"] == [MODELS["opus"]]
            and row["system_sha256"] == digest(SYSTEM)
            and row["tools"] == []
            and row["version"] == "2.1.352"
        )
    else:
        verified = (
            row["before"] == row["after"] == "Neon High"
            and row["tools"] == []
            and row["client"] == "Gemini web, new standard chat"
        )
    if not verified:
        raise ValueError("observed client mismatch")


def load(model, plan, path=None):
    data = reused(plan) if model == "astra" else {}
    path = path or HERE / (model + ".jsonl")
    seen = set(data)
    if path.exists():
        for line in path.read_text().splitlines():
            r = json.loads(line)
            key = r["case"]
            if (
                key in seen
                or r["sha"] != plan[key]
                or r["model"] != MODELS[model]
                or r["effort"] != "high"
            ):
                raise ValueError(key)
            seen.add(key)
            if r["status"] == "ok":
                verify_client(model, r)
                data[key] = parse(r["raw"])
    return data, seen


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["freeze"]:
        with FREEZE.open("x") as f:
            json.dump(freeze(), f, indent=2)
            f.write("\n")
    plan = cases()
    print(len(plan), "prompts,", len(reused(plan)), "Astra pilot responses reused")

import itertools
import json
import math
import re
import subprocess

import pytest

# Several experiment directories contain an unrelated analyze.py.
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

_spec = spec_from_file_location("analysis55", Path(__file__).with_name("analyze.py"))
analysis = module_from_spec(_spec)
_spec.loader.exec_module(analysis)
load, report = analysis.load, analysis.report
from probe import ARMS, CANDIDATES, HERE, ROWS, TASKS, checked_cases, parse, render


def test_inputs():
    cases = checked_cases()
    assert len(cases) == len(set(cases.values())) == 60
    for task, candidate in itertools.product(TASKS, CANDIDATES):
        prompts = [render(task, candidate, arm) for arm in ARMS]
        assert (
            len(
                {
                    re.sub(r"\nReference:.*?\nCandidate:", "", p, flags=re.S)
                    for p in prompts
                }
            )
            == 1
        )
        for p, n in zip(prompts, (1, 1, 0, 2, 2)):
            assert p.count("def required") == n
            assert all(
                s not in p
                for s in ("weakA", "weakB", "#print", ":= by", "counterexample")
            )


def test_lean():
    text = subprocess.check_output(["lean", "Equivalence.lean"], cwd=HERE, text=True)
    assert text == (HERE / "axioms.txt").read_text()
    assert len(text.splitlines()) == 16
    assert set(
        re.findall(r"\w+(?:\.\w+)*", " ".join(re.findall(r"\[(.*?)\]", text)))
    ) <= {"propext", "Quot.sound", "Classical.choice"}


def test_oracles():
    for n in range(12):
        assert math.factorial(n + 1) == (n + 1) * math.factorial(n)
        assert 0 == math.factorial(n) * 0
        for b in range(12):
            assert b ** (n + 1) == b * b**n
    assert 0 != math.factorial(0) and 0 != 0**0
    for xs in itertools.product(range(-3, 4), repeat=3):
        m = max(xs)
        assert m in xs and m + 1 not in xs
        for z in range(-4, 6):
            assert (m <= z) == all(x <= z for x in xs)
            assert not m + 1 <= z or all(x <= z for x in xs)


def test_score():
    assert parse('{"final_score_0_5":4,"probs":[0,0,0,0,0.8,0.2],"reason":"ok"}') == (
        4,
        4.2,
    )
    with pytest.raises(ValueError):
        parse('{"final_score_0_5":5,"probs":[0,0,0,0,0,0],"reason":"ok"}')
    values = {
        (t, c, a): (x, x, [int(k == x) for k in range(6)])
        for t, c, a in itertools.product(TASKS, CANDIDATES, ARMS)
        for x in [5 if c in "AB" else 2]
    }
    assert report(values)["mean"] == [5, 5, 0, 0, 0]
    for t in TASKS:
        values[t, "A", "B"] = (4, 4, [0, 0, 0, 0, 1, 0])
        values[t, "weakA", "none"] = (5, 5, [0, 0, 0, 0, 0, 1])
    assert report(values)["mean"] == [5, 4.5, 0.5, 0.25, 0.5]


def test_missing(tmp_path):
    p = tmp_path / "empty"
    p.write_text("")
    with pytest.raises(ValueError, match="0/60"):
        load(p)


def test_receipts():
    if ROWS.exists():
        assert report(load(ROWS)) == json.loads((HERE / "summary.json").read_text())


def test_displayed_lean(tmp_path):
    """Elaborate all rendered predicates together without the proof namespaces."""
    blocks = ["import Std"]
    for i, key in enumerate(itertools.product(TASKS, CANDIDATES, ARMS)):
        text = render(*key).split("Shared Lean definitions:\n", 1)[1]
        text = text.replace("Reference:\n", "").replace("Candidate:\n", "")
        text = text.replace("No Lean reference supplied.", "")
        blocks.append(f"namespace Case{i}\n{text}\nend Case{i}")
    p = tmp_path / "Rendered.lean"
    p.write_text("\n".join(blocks))
    subprocess.run(["lean", p], cwd=HERE, check=True)


@pytest.mark.parametrize("key", ["approval", "sandbox", "model", "reasoning effort"])
def test_reject_bad_header(monkeypatch, key):
    import probe

    monkeypatch.setenv("CODEX_HOME", "unused")

    def fake(cmd, **kwargs):
        settings = {**probe.SETTINGS, key: "unexpected"}
        return subprocess.CompletedProcess(
            cmd, 0, stderr="\n".join(f"{k}: {v}" for k, v in settings.items())
        )

    monkeypatch.setattr(subprocess, "run", fake)
    assert probe.judge("toy")["status"] == "client_or_pin_error"

import json
from itertools import product

import pytest

from analysis import describe, paired
from panel import HERE, cases, load, parse, pilot, render, reused


def test_locks_and_exact_reuse():
    plan = cases()
    assert len(reused(plan)) == 12
    assert len(set(plan.values())) == 48
    assert set(pilot.checked_cases()) >= {k.rsplit("/", 1)[0] for k in reused(plan)}
    for key in plan:
        text = render(key)
        assert "theorem " not in text.split("Reference:\n")[-1]
        assert "def submitted " in text
        assert ("Fixed scoring rule" in text) == key.endswith("fixed")
        before, after = text.split("Reference:\n")
        other = render(key.replace("/A/", "/B/"))
        assert before == other.split("Reference:\n")[0]
        assert after.split("Candidate:\n")[1] == other.split("Candidate:\n")[1]


def test_known_good_and_bad():
    assert parse('{"final_score_0_5":5,"probs":[0,0,0,0,0,1],"reason":"both"}') == (
        5,
        5,
    )
    assert parse(
        '```json\n{"final_score_0_5":0,"probs":[1,0,0,0,0,0],"reason":"none"}\n```'
    ) == (0, 0)
    for raw in [
        "{}",
        "0/5",
        '{"final_score_0_5":true,"probs":[0,0,0,1,0,0],"reason":"a"}',
        '{"final_score_0_5":3,"probs":[0,0,0,0,0,0],"reason":"a"}',
    ]:
        with pytest.raises((ValueError, KeyError)):
            parse(raw)


def test_complete_missing_and_sign():
    plan = cases()
    toy = {
        k: (5, 5)
        if k.split("/")[1] == "B"
        else ((1, 1) if k.endswith("/B/original") else (3, 3))
        for k in plan
    }
    out = describe(toy, set(toy))
    assert out["screen"] and out["direction_replicated"]
    wrong = dict(toy, **{"Mint/B/A/fixed": (3, 3)})
    assert not describe(wrong, set(plan))["screen"]
    del wrong["Mint/B/A/fixed"]
    assert describe(wrong, set(plan))["screen"] is None
    assert out["fixed_correct"] == 24
    assert out["full_fives"] == 12 and out["partial_fives"] == 0
    assert out["held_out"]["mean"] == 2 and out["held_out"]["interval"] == [2, 2]
    assert paired([0, 0, 0])["p"] == 1 and paired([1, 1, 1])["p"] == 0.25
    del toy["Mint/partialSpec/B/fixed"]
    assert "held_out" not in describe(toy, set(plan))


def test_bad_receipt(tmp_path):
    plan = cases()
    key = next(iter(plan))
    path = tmp_path / "bad"
    r = {
        "case": key,
        "model": "Gemini Neon",
        "effort": "high",
        "status": "timeout",
        "sha": plan[key],
    }
    for bad in [dict(r, sha="changed"), dict(r, model="wrong"), dict(r, effort="low")]:
        path.write_text(json.dumps(bad))
        with pytest.raises(ValueError):
            load("neon", plan, path)
    path.write_text((json.dumps(r) + "\n") * 2)
    with pytest.raises(ValueError):
        load("neon", plan, path)


def test_finite_implementations():
    # All Boolean tables on {0,1,2}² exercise inner vs outer quantification.
    gaps = 0
    for v in product([False, True], repeat=9):

        def f(p, s, v=v):
            return v[3 * p + s]

        valid = all(f(p, s) == ((p, s) != (1, 2)) for p, s in product([1, 2], repeat=2))
        global_pub = all(f(2, s) for s in range(3))
        partial = valid and global_pub and not all(v)
        full = partial and all(f(r, r) for r in range(3))
        assert full == (not f(1, 2) and all(f(r, r) and f(2, r) for r in range(3)))
        gaps += int(partial and not full)
    assert gaps > 0
    for c, k in product(range(5), repeat=2):
        for fresh, voted in product([True, False], repeat=2):
            assert (fresh == (c <= k) and (c > k or not voted)) == (
                fresh == (c <= k) and not (c <= k and voted)
            )
    for s, b, a, x, y in product(range(5), repeat=5):
        assert (x == s + a and (a == 0 or x > s) and ((y > b) == (a > 0))) == (
            x == s + a and ((y <= b) == (a == 0))
        )
    assert "sorry" not in (HERE / "axioms.txt").read_text()


def test_reported_settings():
    from panel import verify_client

    with pytest.raises((KeyError, ValueError)):
        verify_client("astra", {"exit": 0, "settings": {}})
    with pytest.raises((KeyError, ValueError)):
        verify_client(
            "opus",
            {
                "exit": 0,
                "turns": 1,
                "observed": ["claude-opus-5-5-high"],
                "steps": ["agent_response", "run_command"],
            },
        )
    with pytest.raises((KeyError, ValueError)):
        verify_client(
            "neon",
            {
                "before": "Neon High",
                "after": "Auto",
                "tools": [],
                "client": "Gemini web, new standard chat",
            },
        )


def test_factorial_baseline():
    rows = reused(cases())
    for name in ("weakA", "weakB"):
        assert rows["Factorial/" + name + "/A/original"][0] == 3
        assert rows["Factorial/" + name + "/B/original"][0] == 1

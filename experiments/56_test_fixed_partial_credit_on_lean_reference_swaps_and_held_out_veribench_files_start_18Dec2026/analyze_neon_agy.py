"""Companion 3-company analysis for Experiment 56 including the 48/48 Antigravity CLI (`agy`)
Gemini Neon High panel (`neon_agy.jsonl`), while keeping `panel.py`, `analysis.py`, `collect.py`,
`test_panel.py`, `manifest.json`, `summary.json`, and historical 15-row web-chat `neon.jsonl`
completely unmodified.
"""

from __future__ import annotations

import json
from pathlib import Path

from analysis import describe
from panel import HERE, MODELS, SYSTEM, cases, digest, load, parse

AGY_PATH = HERE / "neon_agy.jsonl"
OUT_JSON = HERE / "summary_neon_agy.json"
EXPECTED_CLIENT = "Antigravity CLI (agy --sandbox --disable-slash-commands)"


def load_neon_agy(plan: dict[str, str]):
    data: dict[str, tuple[int, float]] = {}
    seen: set[str] = set()
    sys_sha = digest(SYSTEM)
    if AGY_PATH.exists():
        for line in AGY_PATH.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            key = r["case"]
            if key not in plan:
                raise ValueError(f"Unknown case {key}")
            if key in seen:
                raise ValueError(f"Duplicate case in neon_agy.jsonl: {key}")
            if r["sha"] != plan[key]:
                raise ValueError(f"SHA mismatch on {key}")
            if r["model"] != "gemini-4-neon-high" or r["effort"] != "high":
                raise ValueError(f"Model/effort mismatch on {key}")
            if r.get("system_sha256") != sys_sha:
                raise ValueError(f"System prompt SHA mismatch on {key}")
            if r.get("client") != EXPECTED_CLIENT or not str(r.get("version", "")).strip():
                raise ValueError(f"Client/version mismatch on {key}")
            seen.add(key)
            if r.get("status") == "ok":
                if r.get("exit") != 0:
                    raise ValueError(f"Non-zero exit on ok row {key}")
                data[key] = parse(r["raw"])
    return data, seen


def summarize_all():
    plan = cases()
    results = {model: describe(*load(model, plan)) for model in MODELS}
    results["neon_agy"] = describe(*load_neon_agy(plan))
    # Compute 3-company Holm adjustment across the three complete panels: astra, opus, neon_agy
    complete_keys = ["astra", "opus", "neon_agy"]
    ps = sorted(
        (results[m]["held_out"]["p"], m)
        for m in complete_keys
        if "held_out" in results[m]
    )
    floor = 0.0
    for i, (p, m) in enumerate(ps):
        floor = max(floor, min(1.0, (len(complete_keys) - i) * p))
        results[m]["held_out"]["holm_3company"] = floor
    return results


if __name__ == "__main__":
    out = summarize_all()
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({
        k: {
            "valid": v["valid"],
            "full_fives": f"{v['full_fives']}/{v['full_valid']}",
            "partial_fives": f"{v['partial_fives']}/{v['partial_valid']}",
            "fixed_correct": f"{v['fixed_correct']}/{v['fixed_valid']}",
            "screen": v["screen"],
            "held_out": v.get("held_out"),
            "pilot": v.get("pilot"),
        }
        for k, v in out.items()
    }, indent=2))

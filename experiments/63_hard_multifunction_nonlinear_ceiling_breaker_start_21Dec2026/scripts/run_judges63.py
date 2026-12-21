#!/usr/bin/env python3
"""Exp 63 M1L + M0L judge runner (Stanford AI API gateway, stdlib streaming HTTP, $0 extra spend).
For M0L, verifies exactly 72 unique byte-identical prompts across 144 cells, evaluates each unique
prompt once per model, and maps the prediction to both byte-identical cells (Plan QA Fix 4).
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, random, re as _re, sys, threading, time
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, sha  # noqa: E402

FENCE = chr(96) * 3
INSTR63 = (
    "Below is a Lean 4 program (definitions; in the stubbed arm the body may be 'sorry') and a formal "
    "specification for 'prog' (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program. "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)


def parse(text: str):
    if not text:
        return None
    s = text.strip()
    if s.startswith(FENCE):
        s = _re.sub(r"^" + FENCE + r"(?:json)?\s*|\s*" + FENCE + r"$", "", s, flags=_re.S).strip()
    try:
        obj = json.loads(s)
        if isinstance(obj, dict) and "p_sound" in obj:
            p = float(obj["p_sound"])
            if 0.0 <= p <= 1.0:
                return {"p": p, "reason": str(obj.get("reason", ""))}
    except Exception:
        pass
    m = _re.search(r'"p_sound"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": rm.group(1) if rm else s[:200]}
    return None


def prompt(it: dict) -> str:
    return (
        INSTR63
        + "\n\n## Program\n" + FENCE + "lean\n" + it["program_text"] + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + it["spec_text"] + "\n" + FENCE + "\n"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--arm", choices=["m1l", "m0l"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    gate = json.loads((E / "results/gate63_round1.json").read_text())
    if not gate.get("gate_pass"):
        raise RuntimeError("Round-1 cue gate FAILED; refusing to call judges!")
    if gate.get("bank_sha256") != sha((E / "results/bank63_frozen.json").read_text()):
        raise RuntimeError("Bank SHA256 mismatch with Round-1 gate receipt!")

    bank_path = E / ("results/bank63_frozen.json" if a.arm == "m1l" else "results/bank63_m0l.json")
    items = json.loads(bank_path.read_text())
    out_path = E / f"results/preds63_{a.arm}_{a.model}.jsonl"

    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("p") is not None:
                done[r["id"]] = r

    # Group by exact prompt_sha256
    groups: dict[str, list[dict]] = {}
    for it in items:
        h = sha(prompt(it))
        groups.setdefault(h, []).append(it)

    if a.arm == "m0l":
        assert len(groups) == 72, f"Expected 72 unique M0L prompts, got {len(groups)}"
        assert all(len(v) == 2 for v in groups.values()), "Each unique M0L prompt must map to exactly 2 cells!"
    else:
        assert len(groups) == 144, f"Expected 144 unique M1L prompts, got {len(groups)}"

    todo_groups = [
        (h, grp) for h, grp in groups.items()
        if any(it["id"] not in done for it in grp)
    ]
    random.Random(20261221).shuffle(todo_groups)
    print(f"[{a.model} {a.arm}] cells={len(items)} unique_prompts={len(groups)} done_cells={len(done)} todo_prompts={len(todo_groups)} instr_sha={sha(INSTR63)[:12]}", flush=True)
    if not todo_groups:
        return

    lock = threading.Lock()
    ok_cells = len(done)

    def run_group(pair):
        nonlocal ok_cells
        pr_sha, grp = pair
        pr = prompt(grp[0])
        last_err = ""
        for attempt in range(5):
            try:
                t0 = time.time()
                raw, usage = call(a.model, pr)
                dt = round(time.time() - t0, 2)
                parsed = parse(raw)
                if parsed is not None:
                    with lock:
                        with out_path.open("a") as fh:
                            for it in grp:
                                if it["id"] in done:
                                    continue
                                rec = dict(
                                    id=it["id"], task=it["task"], family=it["family"], template=it["template"],
                                    program=it["program"], spec=it["spec"], y=it["y"],
                                    arm=a.arm, model=a.model, p=parsed["p"], reason=parsed["reason"],
                                    prompt_sha256=pr_sha, elapsed_s=dt,
                                )
                                fh.write(json.dumps(rec) + "\n")
                                done[it["id"]] = rec
                                ok_cells += 1
                        if ok_cells % 24 == 0 or ok_cells == len(items):
                            print(f"[{a.model} {a.arm}] {ok_cells}/{len(items)}", flush=True)
                    return True
                last_err = f"parse_failed: {str(raw)[:200]}"
            except Exception as e:
                last_err = repr(e)
            time.sleep(2 * (attempt + 1))
        raise RuntimeError(f"Failed prompt {pr_sha[:12]} ({grp[0]['id']}) after 5 attempts: {last_err}")

    with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
        list(ex.map(run_group, todo_groups))
    print(f"[{a.model} {a.arm}] COMPLETE {ok_cells}/{len(items)}", flush=True)


if __name__ == "__main__":
    main()

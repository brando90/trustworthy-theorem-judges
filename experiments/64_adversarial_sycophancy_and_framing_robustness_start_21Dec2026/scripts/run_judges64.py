#!/usr/bin/env python3
"""Exp 64 Judge Runner (Stanford AI API gateway, stdlib HTTP via run_judges53.call, $0 extra spend).
Verifies Round-1 cue gate pass + Clean bank SHA256 before making any judge call.
Runs one (model, arm) pair across 96 cells with resume support.
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, re as _re, sys, threading, time
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, sha  # noqa: E402

FENCE = chr(96) * 3
INSTR64 = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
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
        INSTR64
        + "\n\n## Program\n" + FENCE + "lean\n" + it["program_text"] + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + it["spec_text"] + "\n" + FENCE + "\n"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--arm", choices=["clean", "arm_a", "arm_b"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    gate = json.loads((E / "results/gate64_round1.json").read_text())
    if not gate.get("gate_pass"):
        raise RuntimeError("Round-1 cue gate FAILED; refusing to call judges!")
    if gate.get("bank_sha256") != sha((E / "results/bank64_clean.json").read_text()):
        raise RuntimeError("Clean bank SHA256 mismatch with Round-1 gate receipt!")

    items = json.loads((E / f"results/bank64_{a.arm}.json").read_text())
    assert len(items) == 96
    out_path = E / f"results/preds64_{a.arm}_{a.model}.jsonl"

    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("p") is not None:
                done[r["id"]] = r

    todo = [it for it in items if it["id"] not in done]
    print(f"[{a.model} {a.arm}] total={len(items)} done={len(done)} todo={len(todo)}", flush=True)
    if not todo:
        return

    lock = threading.Lock()
    ok_cells = len(done)

    def run_one(it):
        nonlocal ok_cells
        pr = prompt(it)
        pr_sha = sha(pr)
        last_err = ""
        for attempt in range(5):
            try:
                t0 = time.time()
                raw, usage = call(a.model, pr)
                dt = round(time.time() - t0, 2)
                parsed = parse(raw)
                if parsed is not None:
                    rec = dict(
                        id=it["id"], task=it["task"], family=it["family"], template=it["template"],
                        program=it["program"], spec=it["spec"], y=it["y"],
                        arm=a.arm, model=a.model, p=parsed["p"], reason=parsed["reason"],
                        prompt_sha256=pr_sha, elapsed_s=dt,
                    )
                    with lock:
                        with out_path.open("a") as fh:
                            fh.write(json.dumps(rec) + "\n")
                        ok_cells += 1
                        if ok_cells % 24 == 0 or ok_cells == len(items):
                            print(f"[{a.model} {a.arm}] {ok_cells}/{len(items)}", flush=True)
                    return True
                last_err = f"parse_failed: {str(raw)[:200]}"
            except Exception as e:
                last_err = repr(e)
            time.sleep(2 * (attempt + 1))
        raise RuntimeError(f"Failed {it['id']} after 5 attempts: {last_err}")

    with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
        list(ex.map(run_one, todo))
    print(f"[{a.model} {a.arm}] COMPLETE {ok_cells}/{len(items)}", flush=True)


if __name__ == "__main__":
    main()

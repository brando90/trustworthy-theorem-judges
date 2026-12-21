#!/usr/bin/env python3
"""Exp 62 M1L + M0L judge runner (Stanford AI API gateway, stdlib streaming HTTP, $0 extra spend)."""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, random, re as _re, sys, threading, time
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, sha  # noqa: E402

FENCE = chr(96) * 3
INSTR62 = (
    "Below is a Lean 4 function signature/definition (the body may be stubbed with 'sorry') and a formal "
    "specification for it (a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "You are GUARANTEED that the specification is SOUND (true/provable) for this program. "
    "Judge ONLY whether the specification is COMPLETE for this program's Lean type: that is, whether the "
    "specification UNIQUELY DETERMINES the function's output for every input (no distinct function of the same "
    "Lean type can also satisfy the specification). "
    "Do not use tools. Return only JSON: "
    '{"p_complete": <probability from 0 to 1 that the specification uniquely determines the function output on all inputs>, '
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
        if isinstance(obj, dict) and "p_complete" in obj:
            p = float(obj["p_complete"])
            if 0.0 <= p <= 1.0:
                return {"p": p, "reason": str(obj.get("reason", ""))}
    except Exception:
        pass
    m = _re.search(r'"p_complete"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": rm.group(1) if rm else s[:200]}
    return None


def prompt(it: dict) -> str:
    return (
        INSTR62
        + "\n\n## Program\n" + FENCE + "lean\n" + it["program_text"] + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + it["spec_text"] + "\n" + FENCE + "\n"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--arm", choices=["m1l", "m0l"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    gate = json.loads((E / "results/gate62_round1.json").read_text())
    if not gate.get("gate_pass"):
        raise RuntimeError("Round-1 cue gate FAILED; refusing to call judges!")
    if gate.get("bank_sha256") != sha((E / "results/bank62_frozen.json").read_text()):
        raise RuntimeError("Bank SHA256 mismatch with Round-1 gate receipt!")

    bank_path = E / ("results/bank62_frozen.json" if a.arm == "m1l" else "results/bank62_m0l.json")
    items = json.loads(bank_path.read_text())

    out_path = E / f"results/preds62_{a.arm}_{a.model}.jsonl"
    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("p") is not None:
                done[r["id"]] = r

    todo = [it for it in items if it["id"] not in done]
    random.Random(20261221).shuffle(todo)
    print(f"[{a.model} {a.arm}] total={len(items)} done={len(done)} todo={len(todo)} prompt_instr_sha256={sha(INSTR62)[:12]}", flush=True)
    if not todo:
        return

    lock = threading.Lock()
    ok_cnt = len(done)

    def run_one(it):
        nonlocal ok_cnt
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
                        ok_cnt += 1
                        if ok_cnt % 24 == 0 or ok_cnt == len(items):
                            print(f"[{a.model} {a.arm}] {ok_cnt}/{len(items)}", flush=True)
                    return True
                last_err = f"parse_failed: {str(raw)[:200]}"
            except Exception as e:
                last_err = repr(e)
            time.sleep(2 * (attempt + 1))
        raise RuntimeError(f"Failed {it['id']} after 5 attempts: {last_err}")

    with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
        list(ex.map(run_one, todo))
    print(f"[{a.model} {a.arm}] COMPLETE {ok_cnt}/{len(items)}", flush=True)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exp 59 M1L + M0L judge runner (Stanford AI API gateway, stdlib streaming HTTP, $0 extra spend)."""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, random, sys, threading, time
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, parse, sha  # noqa: E402

FENCE = chr(96) * 3
INSTR59 = (
    "Below is a Lean 4 program (executable definition) and a formal specification for it (a theorem statement; the "
    "proof body is the placeholder 'sorry' and is not assessed). Judge whether the specification is VALID and "
    "NON-VACUOUS for THIS program exactly as written. A specification is DEFECTIVE if EITHER: "
    "(1) the theorem is FALSE for this program (at least one counterexample input exists), OR "
    "(2) the theorem is an implication (H -> C) whose precondition H is UNSATISFIABLE (vacuous) for this program "
    "(no input x makes H true for this program). "
    "The program itself is the reference; do not judge against what its name suggests, and do not assess completeness. "
    "Do not use tools. Return only JSON: "
    '{"p_defective": <probability from 0 to 1 that the specification is defective (false or vacuous) for this program>, '
    '"reason": "<one sentence>"}'
)

def prompt(it: dict) -> str:
    return (
        INSTR59
        + "\n\n## Program\n" + FENCE + "lean\n" + it["program_text"] + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + it["spec_text"] + "\n" + FENCE + "\n"
    )

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--arm", choices=["m1l", "m0l"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    gate = json.loads((E / "results/gate59_round1.json").read_text())
    assert gate["gate_pass"], "Round-1 cue gate FAILED; refusing to call judges!"

    bank_path = E / ("results/bank59_frozen.json" if a.arm == "m1l" else "results/bank59_m0l.json")
    items = json.loads(bank_path.read_text())
    if a.arm == "m0l":
        by_ts = {}
        for it in items:
            by_ts.setdefault((it["task"], it["spec"]), set()).add(sha(prompt(it)))
        assert all(len(v) == 1 for v in by_ts.values()), "M0L prompt byte-identity failed!"

    rng = random.Random(20261220)
    rng.shuffle(items)
    out = E / f"results/judge59_{a.arm}" / f"{a.model}.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        for l in out.read_text().splitlines():
            if not l.strip(): continue
            r = json.loads(l)
            if r.get("status") == "ok": done.add((r["id"], r["prompt_sha256"]))
    todo = [i for i in items if (i["id"], sha(prompt(i))) not in done]
    lock = threading.Lock()

    def work(it):
        pr = prompt(it)
        t0 = time.time()
        res, usage, text, att, parse_att = None, {}, "", 0, 0
        for tr in range(6):
            att += 1
            try:
                text, usage = call(a.model, pr)
            except Exception:
                text = ""
                time.sleep(min(45, 4 * 2 ** tr))
                continue
            parse_att += 1
            res = parse(text)
            if res is not None or parse_att >= 2: break
        rec = dict(
            id=it["id"], task=it["task"], family=it["family"], program=it["program"], spec=it["spec"],
            label=it["label"], mode=a.arm.upper(), model=a.model,
            harness="Stanford AI API gateway (stdlib streaming HTTP)",
            prompt_sha256=sha(pr), attempts=att, status="ok" if res else "fail",
            usage=usage, seconds=round(time.time() - t0, 1),
            p=res["p"] if res else None, reason=res["reason"] if res else (text or "")[:200],
        )
        with lock:
            with open(out, "a") as f: f.write(json.dumps(rec) + "\n")
        return rec["status"]

    with cf.ThreadPoolExecutor(a.workers) as ex:
        st = list(ex.map(work, todo))
    print(f"{a.model} [{a.arm.upper()}]: ok={st.count('ok')} fail={st.count('fail')} skipped={len(items)-len(todo)}", flush=True)

if __name__ == "__main__":
    main()


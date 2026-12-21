#!/usr/bin/env python3
"""Exp 60 M1L + M0L judge runner (Stanford AI API gateway, stdlib streaming HTTP, $0 extra spend)."""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, random, sys, threading, time
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, parse as _parse53, sha  # noqa: E402
import re as _re

def parse(text: str):
    if not text:
        return None
    s = text.strip()
    fence = chr(96) * 3
    if s.startswith(fence):
        s = _re.sub(r"^" + fence + r"(?:json)?\s*|\s*" + fence + r"$", "", s, flags=_re.S).strip()
    try:
        obj = json.loads(s)
        if isinstance(obj, dict) and "p_defective" in obj:
            p = float(obj["p_defective"])
            if 0.0 <= p <= 1.0:
                return {"p": p, "reason": str(obj.get("reason", ""))}
    except Exception:
        pass
    m = _re.search(r'"p_defective"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": rm.group(1) if rm else s[:200]}
    return _parse53(text)

FENCE = chr(96) * 3
INSTR60 = (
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
        INSTR60
        + "\n\n## Program\n" + FENCE + "lean\n" + it["program_text"] + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + it["spec_text"] + "\n" + FENCE + "\n"
    )

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--arm", choices=["m1l", "m0l"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()

    gate = json.loads((E / "results/gate60_round1.json").read_text())
    if not gate.get("gate_pass"):
        raise RuntimeError("Round-1 cue gate FAILED; refusing to call judges!")
    if gate.get("bank_sha256") != sha((E / "results/bank60_frozen.json").read_text()):
        raise RuntimeError("Bank SHA256 mismatch with Round-1 gate receipt!")

    bank_path = E / ("results/bank60_frozen.json" if a.arm == "m1l" else "results/bank60_m0l.json")
    items = json.loads(bank_path.read_text())
    m0l_peers = {}
    if a.arm == "m0l":
        by_ts = {}
        for it in items:
            by_ts.setdefault((it["task"], it["spec"]), []).append(it)
        for k, grp in by_ts.items():
            if len(grp) != 2 or len({sha(prompt(x)) for x in grp}) != 1 or {x["label"] for x in grp} != {0, 1}:
                raise RuntimeError(f"M0L byte-identity/label-pair check failed for {k}")
            m0l_peers[grp[0]["id"]] = grp[1]
        items = [grp[0] for grp in by_ts.values()]

    rng = random.Random(20261221)
    rng.shuffle(items)
    out = E / f"results/judge60_{a.arm}" / f"{a.model}.jsonl"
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
            with open(out, "a") as f:
                f.write(json.dumps(rec) + "\n")
                if a.arm == "m0l" and it["id"] in m0l_peers:
                    peer = m0l_peers[it["id"]]
                    rec2 = dict(rec, id=peer["id"], program=peer["program"], label=peer["label"])
                    f.write(json.dumps(rec2) + "\n")
        return rec["status"]

    with cf.ThreadPoolExecutor(a.workers) as ex:
        st = list(ex.map(work, todo))
    print(f"{a.model} [{a.arm.upper()}]: ok={st.count('ok')} fail={st.count('fail')} skipped={len(items)-len(todo)}", flush=True)

if __name__ == "__main__":
    main()


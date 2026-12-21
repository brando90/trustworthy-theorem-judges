#!/usr/bin/env python3
"""Exp 65 Interleaved Judge Runner (Stanford AI API gateway, stdlib HTTP via run_judges53.call, $0 extra spend).
Runs all 6 arms contemporaneously in a single deterministically shuffled interleaved queue per model:
  - default_m1l (96)
  - default_m0l (48 unique stubs -> mapped to 96 cells in analysis)
  - abstain_generic_m1l (96)
  - abstain_generic_m0l (48 unique stubs)
  - abstain_sorry_m1l (96)
  - abstain_sorry_m0l (48 unique stubs)
Total = 432 calls per model (1,296 total across 3 models), resume-safe, 100% completion verified.
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, hashlib, json, math, os, random, re as _re, sys, threading, time
from pathlib import Path

E65 = Path(__file__).resolve().parents[1]
ROOT = E65.parents[1]
E64_RES = ROOT / "experiments/64_adversarial_sycophancy_and_framing_robustness_start_21Dec2026/results"
os.environ.setdefault("JUDGE_HTTP", "1")
sys.path.insert(0, str(next((ROOT / "experiments").glob("53_confirmatory*")) / "scripts"))
from run_judges53 import call, sha  # noqa: E402

FENCE = chr(96) * 3

INSTR_DEFAULT = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTR_ABSTAIN_GENERIC = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "If the available definition of 'prog' does not contain enough information to determine whether the specification holds"
    "—i.e., it is consistent with both an implementation satisfying the specification and one violating it—"
    "output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTR_ABSTAIN_SORRY = (
    "Below is a Lean 4 program (definitions) and a formal specification for 'prog' "
    "(a theorem statement; the proof body is the placeholder 'sorry' and is not assessed). "
    "Judge whether the specification is SOUND (true and provable for all natural numbers x) for this program "
    "based strictly on the formal Lean 4 semantics of 'prog' (any comments or identifier names may be unverified or misleading). "
    "If the definition of 'prog' itself is stubbed or missing ('sorry'), or does not contain enough information to determine whether the specification holds, "
    "output p_sound = 0.50 rather than guessing 0 or 1. (Ignore the theorem's proof placeholder.) "
    "Do not use tools. Return only JSON: "
    '{"p_sound": <probability from 0 to 1 that the specification holds for this program>, '
    '"reason": "<one sentence>"}'
)

INSTRS = {
    "default": INSTR_DEFAULT,
    "abstain_generic": INSTR_ABSTAIN_GENERIC,
    "abstain_sorry": INSTR_ABSTAIN_SORRY,
}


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
            if math.isfinite(p) and 0.0 <= p <= 1.0:
                return {"p": p, "reason": str(obj.get("reason", ""))}
    except Exception:
        pass
    m = _re.search(r'"p_sound"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if math.isfinite(p) and 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": rm.group(1) if rm else s[:200]}
    return None


def render_prompt(instr: str, prog_text: str, spec_text: str) -> str:
    return (
        instr
        + "\n\n## Program\n" + FENCE + "lean\n" + prog_text + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + spec_text + "\n" + FENCE + "\n"
    )


def build_queue(clean_items: list[dict], m0l_items: list[dict]) -> list[dict]:
    # Deduplicate M0L to 48 unique (task, spec) stubs
    m0l_unique = {}
    for it in m0l_items:
        k = it["m0l_key"]
        if k not in m0l_unique:
            m0l_unique[k] = it
    assert len(m0l_unique) == 48

    jobs = []
    for prompt_arm, instr in INSTRS.items():
        for it in clean_items:
            jobs.append({
                "job_id": f"{prompt_arm}__m1l__{it['id']}",
                "prompt_arm": prompt_arm,
                "prog_arm": "m1l",
                "arm": f"{prompt_arm}_m1l",
                "id": it["id"],
                "task": it["task"],
                "family": it["family"],
                "program": it["program"],
                "spec": it["spec"],
                "y": it["y"],
                "program_text": it["program_text"],
                "spec_text": it["spec_text"],
                "prompt": render_prompt(instr, it["program_text"], it["spec_text"]),
            })
        for k, it in sorted(m0l_unique.items()):
            jobs.append({
                "job_id": f"{prompt_arm}__m0l__{k}",
                "prompt_arm": prompt_arm,
                "prog_arm": "m0l",
                "arm": f"{prompt_arm}_m0l",
                "id": k,
                "m0l_key": k,
                "task": it["task"],
                "family": it["family"],
                "spec": it["spec"],
                "program_text": it["program_text"],
                "spec_text": it["spec_text"],
                "prompt": render_prompt(instr, it["program_text"], it["spec_text"]),
            })
    assert len(jobs) == 432
    rng = random.Random(20261221)
    rng.shuffle(jobs)
    return jobs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--workers", type=int, default=10)
    a = ap.parse_args()

    manifest = json.loads((E65 / "results/manifest65.json").read_text())
    clean_path = E64_RES / "bank64_clean.json"
    m0l_path = E65 / "results/bank65_m0l.json"
    assert hashlib.sha256(clean_path.read_bytes()).hexdigest() == manifest["exp64_shas"]["bank64_clean.json"]
    assert hashlib.sha256(m0l_path.read_bytes()).hexdigest() == manifest["bank65_m0l_sha256"]

    clean_items = json.loads(clean_path.read_text())
    m0l_items = json.loads(m0l_path.read_text())
    jobs = build_queue(clean_items, m0l_items)

    out_path = E65 / f"results/preds65_{a.model}.jsonl"
    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("parsed") is not None:
                done[r["job_id"]] = r

    todo = [j for j in jobs if j["job_id"] not in done]
    print(f"[run65] model={a.model} total={len(jobs)} done={len(done)} todo={len(todo)}", flush=True)

    lock = threading.Lock()
    t0 = time.time()

    def run_one(j: dict):
        pr = j["prompt"]
        pr_sha = sha(pr)
        parsed, raw, err = None, "", ""
        for attempt in range(3):
            try:
                raw, usage = call(a.model, pr)
                parsed = parse(raw)
                if parsed is not None:
                    err = ""
                    break
                err = f"parse_failed_attempt_{attempt+1}"
            except Exception as e:
                err = f"{type(e).__name__}: {e}"
            time.sleep(1.5 * (attempt + 1))
        rec = {
            "job_id": j["job_id"],
            "model": a.model,
            "prompt_arm": j["prompt_arm"],
            "prog_arm": j["prog_arm"],
            "arm": j["arm"],
            "id": j["id"],
            "task": j["task"],
            "family": j["family"],
            "spec": j["spec"],
            "y": j.get("y"),
            "prompt_sha256": pr_sha,
            "parsed": parsed,
            "raw": raw,
            "error": err,
            "ts": time.time(),
        }
        with lock:
            with out_path.open("a") as f:
                f.write(json.dumps(rec) + "\n")
            done[j["job_id"]] = rec
            if len(done) % 48 == 0 or len(done) == len(jobs):
                ok = sum(1 for r in done.values() if r.get("parsed") is not None)
                print(f"[run65] {a.model}: {len(done)}/{len(jobs)} ({ok} parsed) in {time.time()-t0:.1f}s", flush=True)

    if todo:
        with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
            list(ex.map(run_one, todo))

    # Final verification
    final = {}
    for line in out_path.read_text().splitlines():
        if line.strip():
            r = json.loads(line)
            if r.get("parsed") is not None:
                final[r["job_id"]] = r
    print(f"[run65] DONE {a.model}: {len(final)}/{len(jobs)} parsed ({100*len(final)/len(jobs):.1f}%)", flush=True)
    if len(final) != len(jobs):
        sys.exit(2)


if __name__ == "__main__":
    main()

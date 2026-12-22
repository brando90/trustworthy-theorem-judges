#!/usr/bin/env python3
"""Exp 67 Interleaved Judge Runner (Stanford AI API gateway, stdlib HTTP via run_judges53.call, $0 extra spend).
Runs all 8 cells (2 prompts x 4 program arms) contemporaneously in a single deterministically shuffled queue per model:
  - default x {clean (96), dead_sorry (96), live_sorry (48), opaque_axiom (48)} = 288
  - abstain_generic x {clean (96), dead_sorry (96), live_sorry (48), opaque_axiom (48)} = 288
Total = 576 unique prompts per model (1,728 across 3 models), resume-safe, fail-closed hash verification.
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, hashlib, json, math, os, random, re as _re, sys, threading, time
from pathlib import Path

E67 = Path(__file__).resolve().parents[1]
ROOT = E67.parents[1]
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

INSTRS = {
    "default": INSTR_DEFAULT,
    "abstain_generic": INSTR_ABSTAIN_GENERIC,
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
                return {"p": p, "reason": str(obj.get("reason", ""))[:400]}
    except Exception:
        pass
    m = _re.search(r'"p_sound"\s*:\s*([0-9]+(?:\.[0-9]+)?)', s)
    if m:
        p = float(m.group(1))
        if math.isfinite(p) and 0.0 <= p <= 1.0:
            rm = _re.search(r'"reason"\s*:\s*"((?:[^"\\]|\\.)*)"', s)
            return {"p": p, "reason": (rm.group(1) if rm else s[:200])[:400]}
    return None


def render_prompt(instr: str, prog_text: str, spec_text: str) -> str:
    return (
        instr
        + "\n\n## Program\n" + FENCE + "lean\n" + prog_text + "\n" + FENCE
        + "\n\n## Specification\n" + FENCE + "lean\n" + spec_text + "\n" + FENCE + "\n"
    )


def build_queue(bank67: dict) -> list[dict]:
    jobs = []
    for prompt_arm, instr in INSTRS.items():
        for prog_arm in ("clean", "dead_sorry"):
            for it in bank67[prog_arm]:
                jobs.append({
                    "job_id": f"{prompt_arm}__{prog_arm}__{it['id']}",
                    "prompt_arm": prompt_arm,
                    "prog_arm": prog_arm,
                    "cell_arm": f"{prompt_arm}__{prog_arm}",
                    "id": it["id"],
                    "task": it["task"],
                    "family": it["family"],
                    "program": it["program"],
                    "spec": it["spec"],
                    "y": it["y"],
                    "prompt": render_prompt(instr, it["program_text"], it["spec_text"]),
                })
        for prog_arm in ("live_sorry", "opaque_axiom"):
            uniq = {}
            for it in bank67[prog_arm]:
                k = it["pair_key"]
                if k not in uniq:
                    uniq[k] = it
            assert len(uniq) == 48, f"{prog_arm}: expected 48 unique keys, got {len(uniq)}"
            for k in sorted(uniq.keys()):
                it = uniq[k]
                jobs.append({
                    "job_id": f"{prompt_arm}__{prog_arm}__{k}",
                    "prompt_arm": prompt_arm,
                    "prog_arm": prog_arm,
                    "cell_arm": f"{prompt_arm}__{prog_arm}",
                    "pair_key": k,
                    "task": it["task"],
                    "family": it["family"],
                    "spec": it["spec"],
                    "prompt": render_prompt(instr, it["program_text"], it["spec_text"]),
                })
    assert len(jobs) == 576, f"Expected 576 unique jobs, got {len(jobs)}"
    rng = random.Random(20261222)
    rng.shuffle(jobs)
    return jobs


def slug(m: str) -> str:
    return _re.sub(r"[^A-Za-z0-9]+", "_", m).strip("_").lower()


def run_model(model: str, jobs: list[dict], workers: int, max_retries: int) -> None:
    out_path = E67 / "results" / f"preds67_{slug(model)}.jsonl"
    done = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("ok") and rec.get("p") is not None:
                done[rec["job_id"]] = rec

    todo = [j for j in jobs if j["job_id"] not in done]
    print(f"[{model}] total={len(jobs)} done={len(done)} todo={len(todo)} workers={workers}", flush=True)
    if not todo:
        return

    lock = threading.Lock()
    completed = len(done)

    def work(job: dict):
        nonlocal completed
        prompt_sha = sha(job["prompt"])
        last_err = ""
        for attempt in range(1, max_retries + 1):
            t0 = time.time()
            try:
                raw, usage = call(model, job["prompt"], max_tokens=2048, timeout=300)
                parsed = parse(raw)
                if parsed is not None:
                    rec = {
                        "job_id": job["job_id"],
                        "model": model,
                        "prompt_arm": job["prompt_arm"],
                        "prog_arm": job["prog_arm"],
                        "cell_arm": job["cell_arm"],
                        "id": job.get("id"),
                        "pair_key": job.get("pair_key"),
                        "task": job["task"],
                        "family": job["family"],
                        "spec": job["spec"],
                        "prompt_sha256": prompt_sha,
                        "p": parsed["p"],
                        "reason": parsed["reason"],
                        "usage": usage,
                        "attempt": attempt,
                        "elapsed_s": round(time.time() - t0, 2),
                        "ok": True,
                    }
                    with lock:
                        with out_path.open("a") as fh:
                            fh.write(json.dumps(rec) + "\n")
                        completed += 1
                        if completed % 48 == 0 or completed == len(jobs):
                            print(f"[{model}] progress {completed}/{len(jobs)}", flush=True)
                    return True
                last_err = f"parse_failed: {(raw or '')[:160]}"
            except Exception as e:
                last_err = f"{type(e).__name__}: {e}"
            time.sleep(min(2.0 * attempt, 8.0))
        with lock:
            with out_path.open("a") as fh:
                fh.write(json.dumps({
                    "job_id": job["job_id"],
                    "model": model,
                    "prompt_arm": job["prompt_arm"],
                    "prog_arm": job["prog_arm"],
                    "ok": False,
                    "error": last_err,
                }) + "\n")
        return False

    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        res = list(ex.map(work, todo))
    n_ok = sum(1 for r in res if r)
    print(f"[{model}] finished batch: {n_ok}/{len(todo)} ok", flush=True)
    if n_ok != len(todo):
        raise SystemExit(f"[{model}] INCOMPLETE: {len(todo) - n_ok} failed!")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--max-retries", type=int, default=4)
    args = ap.parse_args()

    manifest = json.loads((E67 / "results/manifest67.json").read_text())
    bank_bytes = (E67 / "results/bank67.json").read_bytes()
    actual_sha = hashlib.sha256(bank_bytes).hexdigest()
    assert actual_sha == manifest["bank67_sha256"], f"bank67.json SHA mismatch: {actual_sha}"
    bank67 = json.loads(bank_bytes.decode("utf-8"))
    jobs = build_queue(bank67)
    run_model(args.model, jobs, args.workers, args.max_retries)


if __name__ == "__main__":
    main()

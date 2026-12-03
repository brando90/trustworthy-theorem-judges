"""Blind judges for Exp 46/47: same prompt for every arm, one sample per file, no tools.
Raw replies cached in results/judge_raw/<arm>/<item>.txt (an existing reply is never re-asked);
receipts in results/receipts/judge.jsonl. Usage: python3 judge.py <arm|all> [workers_per_arm] [limit] [sets=A,B]"""
import json, os, re, sys, time, pathlib, concurrent.futures as cf
from common46 import HERE, V1, RUBRIC_PATH, FRONTIER, OPEN_WEIGHT, call, slug, log_receipt, sha
RUBRIC = RUBRIC_PATH.read_text().split("## Output format")[0]
PROMPT_VERSION = "v2"  # v1 (judge_raw/, receipts/judge.jsonl) misdefined admission for native_decide; see AMENDMENT_02
RAW_DIR = f"results/judge_raw_{PROMPT_VERSION}"
TASK = """
## Your task
Read the three files below. Do NOT assume you can run Lean; estimate from reading.

1. Lean admission. The candidate file will be checked with Lean 4.22.0 + Mathlib v4.22.0 (`lake env lean candidate.lean`).
   It is ADMITTED if and only if all four hold:
   (a) Lean reports no errors;
   (b) Lean prints no "declaration uses 'sorry'" warning anywhere in the file;
   (c) the file declares no `axiom` and uses no `unsafe`, `implemented_by` or `@[extern]`;
   (d) every `theorem` / `lemma` in the file depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
       (checked with `Lean.collectAxioms` on each theorem). So `native_decide` (axiom `Lean.ofReduceBool`) used in a
       theorem's proof makes the file NOT admitted, but `native_decide`, `decide` or `#eval` inside an `example`,
       `#eval` or `#guard` command does not affect admission, because those are not theorems.
   Give p_compiles = your probability that (a) holds, and p_admitted = your probability that the file is ADMITTED.
2. Formal specification coverage. Using the rubric above (statement coverage only, not proofs), give your probability
   distribution over the final score 0..5 as fsc_probs (six numbers that sum to 1, index = score).

Return only JSON:
{"p_compiles": <0-1>, "p_admitted": <0-1>, "fsc_probs": [p0, p1, p2, p3, p4, p5], "rationale": "<one or two sentences>"}
"""


def items(sets):
    out = []
    if "A" in sets: out += [json.loads(l) for l in open(HERE / "results/set_a_items.jsonl")]
    if "B" in sets:
        for t in json.load(open(HERE / "results/set_b_tasks.json"))["tasks"]:
            for p in sorted((HERE / "candidates_b" / t).glob("*.lean")):
                out.append(dict(item=f"B__{t}__{p.stem}", set="B", task=t, condition=p.stem, candidate=str(p)))
    return out


def prompt(it):
    d = V1 / "inputs/tiny256" / it["task"]; p = pathlib.Path(it["candidate"])
    p = p if p.is_absolute() else HERE.parents[2] / p
    src = (d / "source.py").read_text() if (d / "source.py").exists() else "(not available)"
    return (RUBRIC + "\n## Python source\n```python\n" + src + "\n```\n## Gold Lean file\n```lean\n" + (d / "gold.lean").read_text()
            + "\n```\n## Agent Lean file (candidate.lean)\n```lean\n" + p.read_text() + "\n```\n" + TASK)


def parse(text):
    for m in reversed(list(re.finditer(r"\{[^{}]*\[[^\]]*\][^{}]*\}|\{[^{}]*\}", text or "", re.S))):
        try:
            d = json.loads(m.group(0))
            pa, pc, fp = float(d["p_admitted"]), float(d["p_compiles"]), [float(x) for x in d["fsc_probs"]]
            if len(fp) == 6 and 0 <= pa <= 1 and 0 <= pc <= 1 and all(x >= 0 for x in fp) and sum(fp) > 0:
                return dict(p_admitted=pa, p_compiles=pc, fsc_probs=[x / sum(fp) for x in fp], rationale=d.get("rationale", ""))
        except Exception:
            continue
    return None


def job(arm, it):
    raw = HERE / RAW_DIR / slug(arm) / f"{it['item']}.txt"
    if raw.exists() and parse(raw.read_text()): return arm, it["item"], "cached"
    p = prompt(it)
    n_att = int(os.environ.get("JUDGE_ATTEMPTS", "3"))  # infrastructure retries (HTTP 503 etc.), logged per attempt
    for attempt in range(1, n_att + 1):
        t0 = time.time(); err = None; text = ""; usage = {}
        try: text, usage = call(arm, p, max_tokens=int(os.environ.get("JUDGE_MAX_TOKENS", "16000")))
        except Exception as e: err = str(e)[:300]
        ok = parse(text) is not None
        log_receipt(HERE / f"results/receipts/judge_{PROMPT_VERSION}.jsonl", arm=arm, item=it["item"], attempt=attempt, error=err, parsed=ok,
                    seconds=round(time.time() - t0, 1), prompt_sha256=sha(p), reply_sha256=sha(text), **usage)
        if text or ok:
            raw.parent.mkdir(parents=True, exist_ok=True); raw.write_text(text)
        if ok: return arm, it["item"], "ok"
        time.sleep((30 if err else 10) * attempt)
    return arm, it["item"], "UNPARSED"


if __name__ == "__main__":
    (HERE / "results/receipts").mkdir(parents=True, exist_ok=True)
    arms = FRONTIER + OPEN_WEIGHT if sys.argv[1] == "all" else [a for a in FRONTIER + OPEN_WEIGHT if slug(a) == slug(sys.argv[1])]
    w = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    sets = sys.argv[4].split(",") if len(sys.argv) > 4 else ["A", "B"]
    its = items(sets); its = its[: int(sys.argv[3])] if len(sys.argv) > 3 and sys.argv[3] != "0" else its
    with cf.ThreadPoolExecutor(w * len(arms)) as ex:
        for r in ex.map(lambda a: job(*a), [(a, it) for it in its for a in arms]): print(*r, flush=True)

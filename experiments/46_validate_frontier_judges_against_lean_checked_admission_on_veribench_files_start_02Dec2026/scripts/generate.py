"""Set B generation: open-weight generators write a Lean 4 file from the Python source only (gold never shown).
Cached by (task, generator); receipts in results/receipts/generate.jsonl. Usage: python3 generate.py [workers]"""
import json, re, sys, time, concurrent.futures as cf
from common46 import HERE, V1, GENERATORS, call, slug, log_receipt, sha
PROMPT = """You are formalizing a Python program for the VeriBench benchmark.
Write ONE self-contained Lean 4 file (Lean 4.22.0, Mathlib v4.22.0; start with `import Mathlib`) that:
1. implements the Python function(s) faithfully as Lean definitions,
2. defines a precondition `Pre` and a postcondition `Post` (as `Prop`s) that specify the program's intended behaviour,
3. states theorems about the implementation, including a main correctness theorem whose name contains `correct`,
   and proves them. Do not use `sorry`, `axiom`, `native_decide`, `unsafe` or `implemented_by`.
Return only the Lean file inside one ```lean code block.

## Python source
```python
{src}
```"""


def lean_block(text):
    m = re.findall(r"```lean4?\s*\n(.*?)```", text, re.S)
    return max(m, key=len) if m else None


def job(task, gen):
    out = HERE / "candidates_b" / task / f"{slug(gen)}.lean"
    if out.exists(): return task, gen, "cached"
    src = (V1 / "inputs/tiny256" / task / "source.py").read_text(); p = PROMPT.format(src=src)
    for attempt in range(1, 4):
        t0 = time.time(); err = None; text = ""
        try: text, usage = call(gen, p, max_tokens=12000)
        except Exception as e: err, usage = str(e)[:300], {}
        code = lean_block(text) if not err else None
        log_receipt(HERE / "results/receipts/generate.jsonl", task=task, generator=gen, attempt=attempt, error=err,
                    has_lean=code is not None, seconds=round(time.time() - t0, 1), prompt_sha256=sha(p), **usage)
        if code:
            out.parent.mkdir(parents=True, exist_ok=True); out.write_text(code); return task, gen, "ok"
        time.sleep(5 * attempt)
    return task, gen, "FAILED"


if __name__ == "__main__":
    (HERE / "results/receipts").mkdir(parents=True, exist_ok=True)
    tasks = json.load(open(HERE / "results/set_b_tasks.json"))["tasks"]
    if len(sys.argv) > 2: tasks = tasks[:int(sys.argv[2])]
    with cf.ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 8) as ex:
        for r in ex.map(lambda a: job(*a), [(t, g) for t in tasks for g in GENERATORS]): print(*r, flush=True)

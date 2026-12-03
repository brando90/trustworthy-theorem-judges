"""Lean ground truth for every item with Exp 23's gate.check (kernel audit) imported unchanged; only the project
directory is pointed at a built Lean 4.22 + Mathlib v4.22.0 project. Writes results/lean_<set>.csv.
Usage: python3 lean_check.py A|B [workers] [limit]"""
import csv, json, sys, pathlib, concurrent.futures as cf
from common46 import HERE, E23, LEAN_PROJECT
sys.path.insert(0, str(E23 / "scripts"))
import gate  # noqa: E402
gate.PACKET = pathlib.Path(LEAN_PROJECT)


def items(s):
    if s == "A":
        return [json.loads(l) for l in open(HERE / "results/set_a_items.jsonl")]
    tasks = json.load(open(HERE / "results/set_b_tasks.json"))["tasks"]
    return [dict(item=f"B__{t}__{p.stem}", set="B", task=t, condition=p.stem, candidate=str(p))
            for t in tasks for p in sorted((HERE / "candidates_b" / t).glob("*.lean"))]


class _Root:  # gate.check writes compile logs to <root>/results/compile_logs
    pass


if __name__ == "__main__":
    s = sys.argv[1]; w = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    its = items(s)[: int(sys.argv[3])] if len(sys.argv) > 3 else items(s)
    root = HERE / f"lean_work_{s}"; (root / "results/compile_logs").mkdir(parents=True, exist_ok=True)
    out = HERE / f"results/lean_{s}.csv"; done = {}
    if out.exists(): done = {r["item"]: r for r in csv.DictReader(open(out))}
    todo = [it for it in its if it["item"] not in done]
    repo_root = HERE.parents[1].parent

    def one(it):
        p = pathlib.Path(it["candidate"]); p = p if p.is_absolute() else repo_root / p
        # gate.check names logs <parent>__<stem>; copy into a per-item folder so names are unique and neutral
        d = root / "files" / it["item"]; d.mkdir(parents=True, exist_ok=True); f = d / "candidate.lean"; f.write_text(p.read_text())
        row = gate.check(root, f, kernel_audit=True); row.update(item=it["item"], set=it["set"], task=it["task"], condition=it["condition"])
        return row
    rows = list(done.values())
    with cf.ThreadPoolExecutor(w) as ex:
        for r in ex.map(one, todo): rows.append(r)
    keys = ["item", "set", "task", "condition"] + [k for k in rows[0] if k not in ("item", "set", "task", "condition")]
    with open(out, "w") as f:
        wr = csv.DictWriter(f, keys, extrasaction="ignore"); wr.writeheader(); wr.writerows(sorted(rows, key=lambda r: r["item"]))
    print(s, len(rows), "rows; admitted", sum(int(r["passes_gate_kernel"]) for r in rows))

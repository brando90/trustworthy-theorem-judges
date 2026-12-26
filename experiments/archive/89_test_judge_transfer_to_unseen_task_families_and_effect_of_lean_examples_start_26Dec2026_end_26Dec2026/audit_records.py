"""Count stored outcomes and the attempt counters available on successful outcomes."""
from collections import Counter
import hashlib
import json
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    here = Path(__file__).resolve().parent
    root = next(p for p in here.parents if (p / "scripts/check_project.py").is_file())
    dirs = [d for parent in ("experiments", "experiments/archive")
            for d in (root / parent).glob("86_*/results")]
    assert len(dirs) == 1
    files = sorted(dirs[0].glob("preds86_*.jsonl"))
    rows = [json.loads(line) for p in files for line in p.read_text().splitlines()]
    keys = {(r["model"], r["item_id"]) for r in rows}
    success = [r for r in rows if r["status"] == "ok"]
    assert len(keys) == 120 and len(rows) == 124 and len(success) == 119
    assert len({(r["model"], r["item_id"]) for r in success}) == len(success)
    assert all(r.get("attempt") in (1, 2, 3) if r["status"] == "ok" else
               r["status"] == "fail" and "attempt" not in r for r in rows)
    audit = {}
    for name in sorted({r["model"] for r in rows}):
        values = [r for r in rows if r["model"] == name]
        counts = Counter(r["attempt"] for r in values if r["status"] == "ok")
        audit[name] = dict(pairs=len({r["item_id"] for r in values}), saved=len(values),
                           successes=sum(counts.values()), success_at=dict(counts),
                           failed_records_without_counter=len(values)-sum(counts.values()),
                           sum_of_success_counters=sum(i * n for i, n in counts.items()))
    total = sum(r["attempt"] for r in success)
    assert total == 145
    runner = dirs[0].parent / "scripts/run_exp86.py"
    # Under this specific runner a failure is written only after all three
    # iterations, and call_model tries exactly one CLI process per iteration.
    assert hashlib.sha256(runner.read_bytes()).hexdigest() == (
        "7bb030141d6d027105f6f4074d418dff33002362ad3e0c8b902daf7c07fd9fed")
    for entry in audit.values():
        entry["implied_cli_attempts"] = (entry["sum_of_success_counters"] +
                                         3*entry["failed_records_without_counter"])
    attempts = sum(row["implied_cli_attempts"] for row in audit.values())
    assert attempts == 160 and sorted(x["implied_cli_attempts"] for x in audit.values()) == [40, 48, 72]
    out = dict(implied_cli_attempts=attempts, backend_calls=None, sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in [runner, *files]}, pairs=len(keys), records=len(rows),
               successes=len(success), success_counter_sum=total, by_model=audit)
    (here / "records.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()

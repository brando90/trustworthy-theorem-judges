#!/usr/bin/env python3
"""Build deterministic M0L (stubbed program body) bank from frozen Exp 54 bank.
Verifies hard invariant: stub(P_A) == stub(P_B) byte-for-byte for every task."""
from __future__ import annotations
import hashlib, json, re
from pathlib import Path

E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
BANK54 = ROOT / "experiments/54_crossed_program_spec_soundness_cue_free_start_14Dec2026/results/bank54_frozen.json"
OUT = E / "results/bank57_m0l.json"

def stub_program(prog: str) -> str:
    lines = prog.splitlines()
    blocks = []
    cur = []
    for line in lines:
        if line and not line[0].isspace() and re.match(r"^(private\s+)?(partial\s+)?(def|abbrev)\b", line):
            if cur:
                blocks.append(cur)
            cur = [line]
        elif line and not line[0].isspace() and re.match(r"^(termination_by|decreasing_by|where)\b", line):
            continue
        else:
            if cur:
                cur.append(line)
    if cur:
        blocks.append(cur)

    stubbed = []
    for blk in blocks:
        header_lines = []
        for ln in blk:
            if re.match(r"^\s*\|", ln):
                break
            if ":=" in ln:
                header_lines.append(ln.split(":=", 1)[0].rstrip())
                break
            header_lines.append(ln.rstrip())
        hdr = "\n".join(header_lines).rstrip()
        stubbed.append(f"{hdr} := sorry")
    return "\n\n".join(stubbed)

def main():
    raw = BANK54.read_bytes()
    bank54 = json.loads(raw)
    out = []
    by_task = {}
    for it in bank54:
        st = stub_program(it["program_text"])
        assert st.strip(), f"Empty stub for {it['id']}"
        rec = dict(it)
        rec["program_text_m1l_sha256"] = hashlib.sha256(it["program_text"].encode()).hexdigest()
        rec["program_text"] = st
        rec["mode"] = "M0L"
        out.append(rec)
        by_task.setdefault(it["task"], set()).add(st)

    mismatches = [t for t, s in by_task.items() if len(s) != 1]
    assert not mismatches, f"M0L stub mismatch between P_A and P_B on tasks: {mismatches}"

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=2))
    print(f"Wrote {len(out)} M0L items across {len(by_task)} tasks; stub(P_A)==stub(P_B) verified 100% ({len(mismatches)} mismatches)")
    print("Sample stub:\n" + out[0]["program_text"])

if __name__ == "__main__":
    main()

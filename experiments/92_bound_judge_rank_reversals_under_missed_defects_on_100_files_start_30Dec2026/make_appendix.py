"""Export just the ranking analysis and two proof checks without repository metadata."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile, ZipInfo

import analysis92 as analysis
from replay import HERE, ROOT

(contract_file,) = HERE.parent.glob("93_check_gold_contract_*/check_contract.py")
sys.path.insert(0, str(contract_file.parent))
import check_contract

DEST = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges/appendix_h.zip"
README = """# Reproducing Appendix H and the two conditional trends

This package reproduces the fixed-panel ranking bounds, deletion diagnostics,
audit budget, conditional tests, and both Lean checks in studies S22 and S23.
It starts from the published screen decisions and ranks. It cannot reproduce
collection, screening, adjudication, the earlier bootstrap, or the separate
original-file compilation diagnostic. It contains no individual rating rows.

With unmodified Python 3.11, run the following from this directory.

    python3 -I verify.py

The script checks the full numerical receipt against its frozen digest and
writes bounds.json with all endpoints, adverse allocations, tests and counts.
The 100 panel rows give public task groups and item labels, whether either
screen flagged the file, whether adjudication confirmed a strict defect,
the human rating band (0 unanimous 5, 1 other mean at least 4, 2 lower),
and doubled risk midranks for the human mean and the three-judge forecast.
Only order and ties are used. Higher rank means lower predicted or observed
coverage. Unflagged files have no confirmed defect and may hide one.

With Lean 4.22.0 and the pinned Mathlib, check both proofs separately.

    lean -j1 RankBudget.lean
    lake update
    lake exe cache get
    lake env lean -j1 Check.lean

The Mathlib setup needs network access unless cached. The budget proof needs
only core Lean. Its nine dependency reports and the 65 in Check.lean should
use at most propext, Classical.choice and Quot.sound. Three reference linter
warnings are expected. The Python check binds the budget vector to the panel.

Check.lean contains a copy of the selected candidate and reference followed
by a proof for every satisfying function. The input texts have been modified
for verification. Evaluation commands are omitted, anonymous candidate examples
are named and native decisions in them are replaced by kernel checks. The
universal implication concerns the five reference postconditions on one file.
It cannot certify other files or the absence of any other defect.

The panel had already been examined. The second study was planned after
selection of the unique strict reversal. No claim of a new blind test is made.
See LICENSE for the Apache License, Version 2.0.
"""
DRIVER = """
if __name__ == "__main__":
    import ast
    import hashlib
    from pathlib import Path
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    root = Path(__file__).resolve().parent
    rows = json.loads((root / "panel.json").read_text())
    assert len(rows)==100 and len(eligible(rows,"primary"))==89
    assert hashlib.sha256((root/"Check.lean").read_bytes()).hexdigest()=="CONTRACT_DIGEST"
    scores = ranks(rows)
    for key in ("judge","human"):
        assert scores[key]=={i:r[key] for i,r in rows.items()}
    costs = scores["gap"]
    budget = (root/"RankBudget.lean").read_text()
    given = ast.literal_eval(budget.split("def costs : List Int :=")[1].split("set_option")[0].strip())
    assert given==sorted(costs[i] for i in eligible(rows,"primary"))
    assert sum(costs[i] for i,r in rows.items() if r["positive"])==84
    result = analyze(rows)
    receipt = encode(result).encode()
    assert hashlib.sha256(receipt).hexdigest()=="RESULT_DIGEST"
    (root/"bounds.json").write_bytes(receipt)
    print("Receipt matches. Observed and one-miss intervals")
    print(encode(result["modes"]["primary"]["curve"][:2]))
    print("Ties and reversals", [(s["id"], float(s["gap"])) for s in result["single"] if s["gap"]<=0])
    print("Holm p", [float(t["holm"]) for t in result["conditional"]])
    print("Minimum targeted clearance count", result["audit"]["targeted"])
"""


def contents():
    rows = analysis.inputs()
    scores = analysis.ranks(rows)
    fields = ("task", "flagged", "positive", "band")
    reduced = {
        i: dict(
            {k: r[k] for k in fields},
            human=scores["human"][i],
            judge=scores["judge"][i],
        )
        for i, r in rows.items()
    }
    receipt = (HERE / "bounds.json").read_bytes()
    assert analysis.encode(analysis.analyze(reduced)).encode() == receipt
    code = Path(analysis.__file__).read_text()
    assert code.count("def direct(") == 1
    standalone = (
        code.split("from replay import")[0]
        + "def direct("
        + code.split("def direct(")[1].split("if __name__ ==")[0]
    )
    cert = json.loads((contract_file.parent / "certificate.json").read_text())
    contract = check_contract.prepare()[0]
    assert hashlib.sha256(contract.encode()).hexdigest() == cert["source_sha256"]
    standalone += DRIVER.replace(
        "RESULT_DIGEST", hashlib.sha256(receipt).hexdigest()
    ).replace("CONTRACT_DIGEST", cert["source_sha256"])
    budget = (HERE / "RankBudget.lean").read_text()
    declarations = json.loads((HERE / "proof.json").read_text())["declarations"]
    budget += "\n" + "\n".join("#print axioms " + d for d in declarations) + "\n"
    return {
        "README.md": README,
        "LICENSE": (ROOT / "LICENSE").read_text(),
        "panel.json": json.dumps(reduced, indent=2, ensure_ascii=False) + "\n",
        "verify.py": standalone,
        "Check.lean": contract,
        "RankBudget.lean": budget,
        "lean-toolchain": "leanprover/lean4:v4.22.0\n",
        "lakefile.toml": 'name = "supplement"\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "'
        + cert["mathlib"]
        + '"\n',
    }


def build(out):
    files = contents()
    with ZipFile(out, "w") as z:
        for name, body in sorted(files.items()):
            assert not re.search(
                r"brando|miranda|stanford|/Users/|/tmp/|@gmail|rater_id|rater_name|agent-sync|\.git/|/home/",
                body,
                re.I,
            ), name
            info = ZipInfo(name, date_time=(2026, 12, 30, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, body.encode())
    print(out.name, len(files), "entries", hashlib.sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=DEST)
    build(parser.parse_args().out)

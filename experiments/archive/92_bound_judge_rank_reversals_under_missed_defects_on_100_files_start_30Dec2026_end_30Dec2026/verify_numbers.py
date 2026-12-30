"""Check the published analysis against frozen data and both anonymous PDFs.

Run from any location with Python 3.11, PyMuPDF, and the archived experiments
in a complete checkout. Replays exact deterministic arithmetic only, never Lean
or model calls. The publication snapshot is dated 12-30-2026.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

import fitz

import analysis92 as a
from replay import HERE, ROOT, PACKET, frozen

PAPER = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges"
(REVIEW,) = HERE.parent.glob("93_check_gold_contract_*/check_contract.py")
sys.path.insert(0, str(REVIEW.parent))
import check_contract as contract


def load(path):
    return json.loads(path.read_text())


def check_numbers(rows):
    result = a.analyze(rows)
    assert a.encode(result) == (HERE / "bounds.json").read_text()
    summary = load(frozen()["summary91.json"])
    pair = summary["h91d_predictors"]["paired_diff_human_minus_avg3"]
    assert pair["n_valid_draws"] == 9971
    assert [-x for x in reversed(pair["ci95"])] == [-0.049436, 0.210937]
    assert round(summary["holm_m4"]["holm_p"][3], 4) == 0.7458
    assert round(summary["holm_m4"]["holm_p"][0], 4) == 0.0367
    assert Counter(r["band"] for r in rows.values()) == {0: 58, 1: 29, 2: 13}
    assert Counter(r["band"] for r in rows.values() if r["positive"]) == {
        0: 2,
        1: 1,
        2: 4,
    }
    assert not result["h92a"] and not result["robust_trend"]
    for i, (n, pos, tasks, tail, total, p) in enumerate(
        [(100, 7, 4, 120, 2304, Fraction(5, 48)), (88, 3, 1, 12, 24, Fraction(1, 2))]
    ):
        t = result["conditional"][i]
        assert (
            t["n"],
            t["positives"],
            len(t["informative"]),
            t["tail"],
            t["allocations"],
            t["holm"],
        ) == (n, pos, tasks, tail, total, p)
    single = result["single"]
    assert len(single) == 89
    assert [x["id"] for x in single if x["gap"] < 0] == ["item098"]
    assert [x["id"] for x in single if x["gap"] == 0] == ["item019"]
    primary = result["modes"]["primary"]["curve"]
    assert round(float(primary[0]["gap_lo"]), 6) == -pair["diff"]
    assert [round(float(primary[1][key]), 4) for key in ["gap_lo", "gap_hi"]] == [
        -0.017,
        0.123,
    ]
    assert len(result["remove"]) == 25
    assert all(x[0]["gap_lo"] > 0 > x[1]["gap_lo"] for x in result["remove"].values())
    for name, length in [("primary", 90), ("distinct", 26), ("relaxed", 93)]:
        mode = result["modes"][name]
        assert len(mode["curve"]) == length
        assert [len(mode["first"][x]) for x in ["judge", "human"]] == [5, 8]
    # Pairwise comparisons on the actual data independently of rank optimization.
    costs = a.ranks(rows)["gap"]
    assert (costs["item098"], costs["item019"]) == (-109, -84)
    budget = result["audit"]
    assert [
        budget[x]
        for x in ("base", "targeted", "previous_worst", "worst_remaining", "random_n")
    ] == [84, 34, -9, 4, 85]
    for q, numerator in [(33, -9), (34, 4)]:
        rest = [
            i
            for i, r in rows.items()
            if not r["flagged"] and i not in budget["ids"][:q] and costs[i] < 0
        ]
        p = 7 + len(rest)
        assert (
            a.direct(rows, "judge", rest) - a.direct(rows, "human", rest)
        ) * 2 * p * (100 - p) == numerator
    print(
        "Six pins, 300 sources, 200 screens, 254 ratings, 89 single misses, task deletions, exact tests and audit budgets verified."
    )


def check_proofs():
    r = load(HERE / "proof.json")
    assert r["outcome"] == "passed" and not r["problems"] and len(r["axioms"]) == 9
    code, names, *counts = contract.prepare()
    c = load(REVIEW.parent / "certificate.json")
    assert c["passed"] and not c["errors"] and not c["forbidden"] and c["rc"] == 0
    assert counts == [10, 31, 24] and len(c["warnings"]) == 3
    assert hashlib.sha256(code.encode()).hexdigest() == c["source_sha256"]
    assert {x.replace("«", "").replace("»", "") for x in names} == set(c["axioms"])
    assert len(c["axioms"]) == 65
    for receipt in (r, c):
        assert all(set(v) <= contract.ALLOWED for v in receipt["axioms"].values())
    print("Nine budget and 65 contract dependency reports verified.")


def check_replay(rows):
    data = load(HERE / "replay.json")
    assert list(data["files"]) == list(rows)
    pin = next(
        x["rev"]
        for x in load(PACKET / "lake-manifest.json")["packages"]
        if x["name"] == "mathlib"
    )
    assert data["mathlib"] == pin and "version 4.22.0," in data["lean"]
    assert data["controls"][0]["status"] == "ok"
    assert data["controls"][1]["errors"][0]["false_eval"]
    for v in data["files"].values():
        if v["status"] == "timeout":
            assert v["rc"] is None and v["warnings"] is None and not v["errors"]
        else:
            assert v["warnings"] >= 0
            assert (v["status"] == "ok") == (v["rc"] == 0 and not v["errors"])
    all_files = Counter(v["status"] for v in data["files"].values())
    unflagged = Counter(
        v["status"] for k, v in data["files"].items() if not rows[k]["flagged"]
    )
    assert sum(all_files.values()) == 100 and sum(unflagged.values()) == 89
    leads = [
        (k, e["line"])
        for k, v in data["files"].items()
        for e in v["errors"]
        if e["false_eval"]
    ]
    print(
        "Replay (all / unflagged), direct evaluations",
        dict(all_files),
        dict(unflagged),
        leads,
    )
    assert leads == [("item034", 722)]
    assert [all_files[k] for k in ("ok", "error", "timeout")] == [77, 11, 12]
    assert [unflagged[k] for k in ("ok", "error", "timeout")] == [71, 7, 11]
    results = (HERE / "results.md").read_text()
    assert "| All files | 100 | 77 | 11 | 12 | 126 on 21 files |" in results
    assert "| Unflagged | 89 | 71 | 7 | 11 | 74 on 14 files |" in results
    return all_files, unflagged, leads


def check_pdfs():
    main = None
    for name in ("00_main.pdf", "00_main_supplementary.pdf"):
        with fitz.open(PAPER / name) as doc:
            pages = [p.get_text() for p in doc]
            assert doc.metadata.get("author") == "Anonymous Authors"
            links = [link.get("uri", "") for p in doc for link in p.get_links()]
            text = "\n".join(pages + links + [str(doc.metadata)])
            # The bibliography cites the published VeriBench paper in third person.
            assert not re.search(
                r"brando|/Users/|@stanford|@gmail|agent-sync|github\.com/|0000-000[0-9]-",
                text,
                re.I,
            )
            assert all(
                "Miranda et al." in line or line.startswith("Miranda, B.,")
                for line in text.splitlines()
                if "Miranda" in line
            )
            assert "??" not in text
            for xref, ext, typ, *_ in {font for p in doc for font in p.get_fonts()}:
                assert typ != "Type3" and ext != "n/a", (xref, typ, ext)
            abstract = " ".join(pages[0].split())
            assert "one ties the rankings and one reverses them" in abstract
            assert "Other defects could still" in pages[0]
            assert "exchangeability" in pages[7]
            assert "7. Conclusion" in pages[7] and "Impact Statement" in pages[8]
            assert not any("Impact Statement" in p for p in pages[:8])
            assert all(
                t in pages[7]
                for t in (
                    "0.037",
                    "0.104",
                    "0.50",
                    "0.8203",
                    "0.7558",
                    "−0.017, 0.123",
                    "at least 34",
                )
            )
            assert "H. When Could an Unseen Defect" in pages[13] and "−109" in pages[13]
            if main is None:
                assert len(pages) == 14
                main = pages
            else:
                assert pages[:8] == main[:8]
                assert "survives Lean compilation" not in text
                assert "simplifier makes no progress at line 296" in text
                assert "12 timed out" in text and "11 timed out" in text
                assert all(
                    t in text
                    for t in (
                        "Experiment 92.",
                        "Experiment 93.",
                        "120/2,304",
                        "0.1042",
                        "12/24",
                        "0.5000",
                    )
                )
            print(
                name,
                len(pages),
                "pages, conclusion p8, impact p9, author and font checks passed.",
            )
    with fitz.open(ROOT / "paper_latex/mega_tech_report/mega_tech_report.pdf") as doc:
        tail = "\n".join(p.get_text() for p in doc[-5:])
        assert all(
            t in tail
            for t in ("experiment 92", "experiment 93", "0.1042", "0.5000", "0.0645")
        )
        print("Report", len(doc), "pages, both studies present.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions.")
    rows = a.inputs()
    check_numbers(rows)
    check_proofs()
    check_pdfs()
    check_replay(rows)

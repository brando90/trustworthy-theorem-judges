from pathlib import Path
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_contract as c


def test_selection_and_extraction():
    candidate, _ = c.select()
    assert "task_23_duplicate_characters" in str(candidate)
    code, names, n, t, e = c.prepare()
    assert (n, t, e) == (10, 31, 24)
    cand = code.split("namespace «41_duplicate_chars»")[1].split(
        "end «41_duplicate_chars»"
    )[0]
    assert "native_decide" not in cand and "#eval" not in cand
    assert "«41_duplicate_chars».dupList_get?" in names
    src = candidate.read_text()

    def statements(text, pattern):
        return [
            x.strip()
            for x in re.findall(pattern + r"\s*:(.*?)\s*:= by", text, re.M | re.S)
        ]

    assert statements(src, r"^example") == statements(
        cand, r"^theorem originalCheck\d+"
    )
    assert len(statements(src, r"^example")) == e


def test_axioms_and_provenance():
    code, names, *_ = c.prepare()
    r = json.loads((HERE / "certificate.json").read_text())
    assert hashlib.sha256(code.encode()).hexdigest() == r["source_sha256"]
    assert r["passed"] and r["rc"] == 0 and not r["errors"] and not r["forbidden"]
    assert {x.replace("«", "").replace("»", "") for x in names} == set(r["axioms"])
    assert all(set(v) <= c.ALLOWED for v in r["axioms"].values())
    assert "Transfer.negative" in r["axioms"] and "Transfer.covers" in r["axioms"]

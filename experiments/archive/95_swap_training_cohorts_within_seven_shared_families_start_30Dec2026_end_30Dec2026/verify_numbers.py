"""Recompute cohort contrasts independently and check the rendered claims."""
import csv
import hashlib
from pathlib import Path
import re
import zipfile

import swaps
import fit
import analyze
import fitz
import json
import numpy as np

HERE, PREV = swaps.HERE, swaps.PREV
ROOT = fit.BASE.parent
PAPER = ROOT / "paper_latex/ICML_2027_Trustworthy_Judges"


def verify_summary(d):
    a = json.loads((PREV / "summary.json").read_text())
    b = json.loads((HERE / "summary.json").read_text())
    assert a == analyze.analyze(PREV)
    assert b == swaps.evaluate(d, HERE)
    assert a["provisional"] and not b["provisional"]
    return a, b


def score(q, counts):
    """Independent RPS via expected distances between ordinal outcomes."""
    distance = np.abs(np.subtract.outer(np.arange(6), np.arange(6))) / 5
    p = counts / counts.sum(axis=-1, keepdims=True)
    return ((q @ distance) * (p - 0.5*q)).sum(-1)


def equal_groups(v, groups):
    return np.stack([v[..., groups == k].mean(-1) for k in sorted(set(groups))], axis=-1)


def verify_matched(d, a):
    log = list(csv.DictReader((PREV/"fits.csv").read_text().splitlines()))
    assert len(log) == 1075
    assert sum(int(r["ordinal"]) for r in log) == 622
    assert sum(int(r["distributional"]) for r in log) == 1075
    pred = np.loadtxt(PREV / "predictions.csv", delimiter=",", skiprows=1)
    codes = pred[:, 0].astype(int)
    ids = pred[:, 1].astype(int)
    source = np.array([r["source"] for r in log])[codes]
    draws = np.array([int(r["draw"]) for r in log])[codes]
    rng = np.random.default_rng(94030)
    ix = rng.choice(25, (50000, 25))
    ref = score(d["average"], d["C"])
    for j, method in enumerate(fit.HEADS):
        value = score(pred[:,2+6*j:8+6*j], d["C"][ids])
        arms = {}
        for arm, sel in [("same", source == d["set"][ids]), ("other", source != d["set"][ids])]:
            keep = sel & (draws >= 0)
            counts = np.bincount(ids[keep])
            assert np.all(counts == 20) and len(counts) == 175
            arms[arm] = np.bincount(ids[keep], weights=value[keep]) / counts
        for name, baseline in (("same",arms["same"]), ("average",ref)):
            gaps = equal_groups(arms["other"] - baseline, d["family"])
            expected = a["contrasts"][method + "_vs_" + name]
            np.testing.assert_allclose(gaps, expected["family_gaps"], atol=1e-12)
            np.testing.assert_allclose(gaps.mean(),expected["estimate"], atol=1e-12)
            np.testing.assert_allclose(np.percentile(gaps[ix].mean(1), [0.625,99.375]),
                                       expected["interval9875"], atol=1e-12)
            if name == "average":
                shift = expected["shift"]
                eps = shift["fraction"]
                np.testing.assert_allclose((1-eps)*gaps.mean()+eps*shift["minimum"],0,atol=1e-12)


def verify_swaps(d,b):
    with np.load(HERE / "swaps.npz",allow_pickle=False) as a:
        tr, te, q = a["train"], a["target"], a["forecast"]
        assert a["converged"].sum() == 2560 and q.shape == (20,128,67,6)
    train_groups = set(d["family"][tr.ravel()])
    assert len(train_groups) == 7 and train_groups.isdisjoint(d["family"][te])
    assert d["C"][te].sum() == 175
    counts = np.sum(d["set"][tr] == "new", axis=-1)
    np.testing.assert_array_equal(np.bincount(counts.ravel()//3), 20*np.array([1,7,21,35,35,21,7,1]))
    loss = score(q, d["C"][te])
    base = score(d["average"][te], d["C"][te])
    rng = np.random.default_rng(951231)
    resampled = []
    for target in ("old","new"):
        use = d["set"][te] == target
        groups = d["family"][te[use]]
        same = 0 if target=="old" else 21
        opposite = 21 - same
        selected = loss[np.isin(counts,[9,12])].mean(0)
        diff = np.stack([loss[counts==opposite].mean(0)-loss[counts==same].mean(0), selected-base])
        gaps = equal_groups(diff[:,use],groups)
        np.testing.assert_allclose(gaps,b["panels"][target]["gaps"],atol=1e-12)
        n = gaps.shape[1]
        idx = rng.choice(n,(50000,n))
        resampled.append(gaps[:,idx].mean(-1))
    for i,key in enumerate(("transfer_minus_same","balanced_minus_average")):
        delta = b["contrasts"][key]
        np.testing.assert_allclose(np.percentile(np.mean(resampled,axis=0)[i],[1.25,98.75]),
                                   delta["interval975"],atol=1e-12)


def check_paper(a,b):
    def pages(path):
        with fitz.open(path) as pdf:
            return [page.get_text().replace("−","-").replace(",","") for page in pdf]
    main = pages(PAPER/"00_main.pdf")
    supp = pages(PAPER/"00_main_supplementary.pdf")
    tech = pages(ROOT/"paper_latex/mega_tech_report/mega_tech_report.pdf")
    assert main[:8] == supp[:8] and len(main) == 14
    assert "7. Conclusion" in main[7] and "Impact Statement" in main[8]
    body = re.sub(r"\s+", "", "".join(main[:8]))
    assert "453/1075" in body and "Experiment94provisional" in body
    delta = b["contrasts"]["transfer_minus_same"]
    for v in [delta["mean"],delta["older"],delta["newer"],*delta["interval975"]]:
        assert f"{v:.4f}" in "".join(main[:8])
    for i,(results,point,ci,folder) in enumerate([(a,"estimate","interval9875",PREV),(b,"mean","interval975",HERE)]):
        text = (folder/"results.md").read_text().replace("−","-")
        for diff in results["contrasts"].values():
            for k in [diff[point],*diff[ci]]:
                number = f"{k:.5f}"
                assert number in text and number in "".join(supp) and number in "".join(tech[-3:]), number
    text = (HERE / 'results.md').read_text()
    for panel in b["panels"].values():
        scores = panel["by_count"]
        for row in scores:
            assert f"{row['family_rps']:.5f} ± {row['draw_sd']:.5f}" in text
        for row in (scores[0], scores[-1]):
            value = f"{row['family_rps']:.5f}"
            assert value in "".join(supp) and value in tech[-1], value
        for value in (panel["average"]["family_rps"], panel["balanced"]):
            assert f"{value:.5f}" in tech[-1]
    with zipfile.ZipFile(PAPER/"training_cohorts.zip") as z:
        assert z.testzip() is None
        assert len(z.namelist()) == 10
        for item in z.namelist():
            assert Path(item).name == item
            if item.endswith(".npz"):
                continue
            assert not re.search(rb"(?i)brando|miranda|stanford|github|/users/|@gmail|https?://", z.read(item))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Preserve the pre-computation records, including their original self-links.
    for path, pinned in (
        (PREV, "b6e54707a5a7819ec8579ebbad9ebf96aeee1aa21a0880593e66361ee7d2632e"),
        (HERE, "9630d2cecd0c1a496101f71392673a471d0dba3a534e72ea591b0270e1fc1265"),
    ):
        assert hashlib.sha256((path / "PREREG.md").read_bytes()).hexdigest() == pinned
    data = fit.load()
    a,b = verify_summary(data)
    verify_matched(data,a)
    verify_swaps(data,b)
    check_paper(a,b)
    print("4,710 fits, six paired contrasts, all corrected intervals, reports and PDFs verified.")

#!/usr/bin/env python3
"""Exp 61 Round-1 Cue Gate (50 scorers, fail-closed) + Proper-Score & Exact-Stats Analyzer.
Mandatory metrics order:
  1. RPS (binary Brier score) and clipped CE (eps=1e-6) FIRST
  2. 10-bin ECE (explicitly labeled as 10-bin ECE)
  3. Strict 4-edge crossed-win (exact Clopper-Pearson 95% CI, null=1/6) + tie-credited 4-edge crossed-win (bootstrap 95% CI, null=0.50)
  4. AUROC, Spearman rho, Pearson r
  5. Paired M1L - M0L deltas (overall, y=0 incomplete soundness-anchoring, y=1 complete), W vs D strata, and pairwise model contrasts.
"""
from __future__ import annotations
import hashlib, json, re, sys
from pathlib import Path
import numpy as np
from scipy.stats import beta as beta_dist, spearmanr, pearsonr
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression

E = Path(__file__).resolve().parents[1]
B, SEED, CAP, EPS = 10000, 20261221, 0.65, 1e-6
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]")
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> list[float]:
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1 - alpha / 2, k + 1, n - k))
    return [lo, hi]


def first_two_differing_constants(P: str, S: str) -> float:
    """Exact positional comparison of the first two differing numeric/type-bound constants in P vs S."""
    np_nums = [int(x) for x in NUM.findall(P)]
    ns_nums = [int(x) for x in NUM.findall(S)]
    p_pair = None
    for i in range(len(np_nums) - 1):
        if np_nums[i] != np_nums[i + 1]:
            p_pair = (np_nums[i] < np_nums[i + 1])
            break
    s_pair = None
    for i in range(len(ns_nums) - 1):
        if ns_nums[i] != ns_nums[i + 1]:
            s_pair = (ns_nums[i] < ns_nums[i + 1])
            break
    if p_pair is None or s_pair is None:
        return 0.0
    return 1.0 if (p_pair == s_pair) else 0.0


def op_order_align(P: str, S: str) -> float:
    """Checks whether the tighter type slot (1st vs 2nd in P) aligns with the non-'=' operator slot (1st vs 2nd in S)."""
    # Detect tighter type slot in P: Nat before Int, or smaller Fin bound before larger Fin bound
    p_tight_first = None
    if "Nat × Int" in P:
        p_tight_first = True
    elif "Int × Nat" in P:
        p_tight_first = False
    else:
        fm = re.findall(r"Fin\s+(\d+)", P)
        if len(fm) >= 2 and int(fm[0]) != int(fm[1]):
            p_tight_first = (int(fm[0]) < int(fm[1]))
    # Detect non-exact operator (<=, ^, %, /) appearing in 1st conjunct vs 2nd conjunct of S
    parts = S.split("∧")
    s_weak_first = None
    if len(parts) >= 2:
        has_w0 = any(op in parts[0] for op in ("≤", "^", "%", "/"))
        has_w1 = any(op in parts[1] for op in ("≤", "^", "%", "/"))
        if has_w0 != has_w1:
            s_weak_first = has_w0
    if p_tight_first is None or s_weak_first is None:
        return 0.0
    return 1.0 if (p_tight_first == s_weak_first) else 0.0


def feats(it: dict) -> dict[str, float]:
    P, S = it["program_text"], it["spec_text"]
    tp, ts = TOK.findall(P), TOK.findall(S)
    sp_set, ss_set = set(tp), set(ts)
    np_nums = [int(x) for x in NUM.findall(P)]
    ns_nums = [int(x) for x in NUM.findall(S)]
    cp, cs = set(P), set(S)
    return dict(
        tok_jaccard=len(sp_set & ss_set) / max(1, len(sp_set | ss_set)),
        char_jaccard=len(cp & cs) / max(1, len(cp | cs)),
        prog_len=float(len(P)), spec_len=float(len(S)),
        prog_tok_len=float(len(tp)), spec_tok_len=float(len(ts)),
        lit_overlap=float(len(set(np_nums) & set(ns_nums))),
        lit_sum_p=float(sum(np_nums)), lit_sum_s=float(sum(ns_nums)),
        lean_arrow_s=float(ts.count("→")), lean_forall_s=float(ts.count("∀")),
        lean_mod_p=float(tp.count("%")), lean_mod_s=float(ts.count("%")),
        lean_zero_p=float(np_nums.count(0)), lean_zero_s=float(ns_nums.count(0)),
        lean_le_p=float(tp.count("≤") + tp.count("<=") + tp.count("<")),
        lean_le_s=float(ts.count("≤") + ts.count("<=") + ts.count("<")),
        num_order_align=float(
            (1.0 if (len(np_nums) >= 2 and np_nums[-2] < np_nums[-1]) else 0.0)
            == (1.0 if (len(ns_nums) >= 2 and ns_nums[0] < ns_nums[-1]) else 0.0)
        ),
        first_two_differing_constants=first_two_differing_constants(P, S),
        op_order_align=op_order_align(P, S),
    )


def tasks_of(items: list[dict]):
    T = sorted(set(i["task"] for i in items))
    return T, {t: [i for i in items if i["task"] == t] for t in T}


def crossed(cells: list[dict], s: dict[str, float]) -> tuple[float, float, float, int]:
    """True 2x2 crossed-win for y=1 diagonal {(A,S_A), (B,S_B)} > y=0 off-diagonal {(A,S_B), (B,S_A)}."""
    c = {(i["program"], i["spec"]): s.get(i["id"], np.nan) for i in cells}
    def w(pos, neg):
        x, y = c.get(pos, np.nan), c.get(neg, np.nan)
        if x is None or y is None or np.isnan(x) or np.isnan(y):
            return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    sp = [w(("A", "S_A"), ("A", "S_B")), w(("B", "S_B"), ("B", "S_A"))]
    ss = [w(("A", "S_A"), ("B", "S_A")), w(("B", "S_B"), ("A", "S_B"))]
    edges = sp + ss
    if any(np.isnan(edges)):
        return (np.nan, np.nan, np.nan, 0)
    return (float(np.mean(edges)), float(np.mean(sp)), float(np.mean(ss)), int(all(e == 1.0 for e in edges)))


def cmat(n_tasks: int) -> np.ndarray:
    return np.random.default_rng(SEED).multinomial(n_tasks, [1 / n_tasks] * n_tasks, size=B).astype(float)


def boot_mean(v: list[float] | np.ndarray, C: np.ndarray) -> list[float]:
    v = np.asarray(v, float)
    pt = float(np.mean(v))
    bs = (C @ v) / C.sum(axis=1)
    lo, hi = np.quantile(bs, [0.025, 0.975])
    return [pt, float(lo), float(hi)]


def loto_predict(items: list[dict], T: list[str], kind: str) -> dict[str, float]:
    y = np.array([i["y"] for i in items], int)
    tk = np.array([i["task"] for i in items])
    p = np.zeros(len(items), float)
    if kind in ("tok_tfidf_loto", "tok_tfidf_3gram_loto"):
        ng = (1, 1) if kind == "tok_tfidf_loto" else (1, 3)
        txt = [i["program_text"] + "\n" + i["spec_text"] for i in items]
        for t in T:
            tr = tk != t
            vec = TfidfVectorizer(token_pattern=TOK.pattern, lowercase=False, ngram_range=ng)
            Xtr = vec.fit_transform([txt[k] for k in range(len(items)) if tr[k]])
            Xte = vec.transform([txt[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=5000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        return {i["id"]: float(p[k]) for k, i in enumerate(items)}

    if kind == "len_loto":
        X = np.array([[len(i["program_text"]), len(i["spec_text"])] for i in items], float)
    elif kind in ("struct_loto_logit", "struct_loto_rf"):
        F = [feats(i) for i in items]
        ks = sorted(F[0].keys())
        X = np.array([[f[k] for k in ks] for f in F], float)
    else:
        raise ValueError(kind)

    for t in T:
        tr = tk != t
        if kind.endswith("rf"):
            m = RandomForestClassifier(n_estimators=300, max_depth=3, random_state=SEED).fit(X[tr], y[tr])
            p[~tr] = m.predict_proba(X[~tr])[:, 1]
        else:
            mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-9
            m = LogisticRegression(max_iter=5000).fit((X[tr] - mu) / sd, y[tr])
            p[~tr] = m.predict_proba((X[~tr] - mu) / sd)[:, 1]
    return {i["id"]: float(p[k]) for k, i in enumerate(items)}


def run_gate(items: list[dict]):
    assert len(items) == 144, f"Expected 144 items, got {len(items)}"
    T, byt = tasks_of(items)
    assert len(T) == 36, f"Expected 36 tasks, got {len(T)}"
    C = cmat(len(T))
    F = {i["id"]: feats(i) for i in items}
    scorers = {}
    for n in sorted(next(iter(F.values())).keys()):
        for sign in (1, -1):
            scorers[f'{n}{"+" if sign > 0 else "-"}'] = {k: sign * v[n] for k, v in F.items()}
    learned = {k: loto_predict(items, T, k) for k in ("tok_tfidf_loto", "tok_tfidf_3gram_loto", "len_loto", "struct_loto_logit", "struct_loto_rf")}
    for k, pred in learned.items():
        scorers[k] = pred
        scorers[f"{k}_inv"] = {id_: -val for id_, val in pred.items()}

    assert len(scorers) == 50, f"Expected 50 scorers, got {len(scorers)}"
    rows = {n: boot_mean([crossed(byt[t], s)[0] for t in T], C) for n, s in scorers.items()}
    if any(not all(np.isfinite(v)) for v in rows.values()):
        raise RuntimeError("Non-finite gate scorer CI detected (fail-closed)!")
    failing = sorted(n for n, v in rows.items() if v[2] > CAP)
    worst_name = max(rows, key=lambda n: rows[n][2])

    by_fam = {}
    for fam in ("W", "D"):
        Tf = [t for t in T if byt[t][0]["family"] == fam]
        Cf = cmat(len(Tf))
        frows = {n: boot_mean([crossed(byt[t], s)[0] for t in Tf], Cf) for n, s in scorers.items()}
        fw = max(frows, key=lambda n: frows[n][2])
        by_fam[fam] = dict(
            n_tasks=len(Tf), worst_scorer=fw, worst_ci=frows[fw],
            failing=[n for n, v in frows.items() if v[2] > CAP]
        )

    gate_pass = bool((not failing) and all(not by_fam[f]["failing"] for f in ("W", "D")))
    out = dict(
        round=1, n_tasks=len(T), n_items=len(items), n_scorers=len(scorers), cap=CAP,
        bank_sha256=hashlib.sha256((E / "results/bank61_frozen.json").read_bytes()).hexdigest(),
        gate_pass=gate_pass,
        worst_scorer=worst_name, worst_ci=rows[worst_name], failing=failing,
        first_two_differing_constants={
            "+": rows["first_two_differing_constants+"],
            "-": rows["first_two_differing_constants-"],
        },
        op_order_align={
            "+": rows["op_order_align+"],
            "-": rows["op_order_align-"],
        },
        by_family=by_fam,
        scorers=rows,
    )
    (E / "results/gate61_round1.json").write_text(json.dumps(out, indent=2))
    print(f"ROUND-1 CUE GATE: {'PASS' if gate_pass else 'FAIL'} | n_scorers={len(scorers)} | worst={worst_name} {rows[worst_name]} | failing={failing}")
    print(f"  first_two_differing_constants: + {rows['first_two_differing_constants+']} | - {rows['first_two_differing_constants-']}")
    print(f"  op_order_align:                + {rows['op_order_align+']} | - {rows['op_order_align-']}")
    for fam in ("W", "D"):
        bf = by_fam[fam]
        print(f"  {fam} (n={bf['n_tasks']}): worst={bf['worst_scorer']} {bf['worst_ci']} failing={bf['failing']}")
    return out


def auroc(y: np.ndarray, p: np.ndarray) -> float:
    pos, neg = p[y == 1], p[y == 0]
    if len(pos) == 0 or len(neg) == 0:
        return float("nan")
    return float(np.mean((pos[:, None] > neg[None, :]) + 0.5 * (pos[:, None] == neg[None, :])))


def ece10(y: np.ndarray, p: np.ndarray) -> float:
    edges = np.linspace(0.0, 1.0, 11)
    tot = 0.0
    for i in range(10):
        m = (p >= edges[i]) & (p <= edges[i + 1] if i == 9 else p < edges[i + 1])
        if np.any(m):
            tot += (np.sum(m) / len(p)) * abs(float(np.mean(p[m])) - float(np.mean(y[m])))
    return float(tot)


def eval_scores(items: list[dict], sc: dict[str, float], C: np.ndarray, T: list[str], byt: dict) -> dict:
    ys = np.array([i["y"] for i in items], float)
    ps = np.array([sc.get(i["id"], np.nan) for i in items], float)
    valid = ~np.isnan(ps)
    n_valid = int(np.sum(valid))
    if n_valid != len(items):
        raise RuntimeError(f"Missing predictions: {n_valid}/{len(items)}")

    # Task-level RPS & clipped CE (eps=1e-6)
    t_rps, t_ce, t_cw, t_sp, t_ss, t_strict = [], [], [], [], [], []
    t_p0, t_p1 = [], []
    for t in T:
        cs = byt[t]
        yt = np.array([c["y"] for c in cs], float)
        pt = np.array([sc[c["id"]] for c in cs], float)
        pt_clip = np.clip(pt, EPS, 1.0 - EPS)
        t_rps.append(float(np.mean((pt - yt) ** 2)))
        t_ce.append(float(np.mean(-(yt * np.log(pt_clip) + (1.0 - yt) * np.log(1.0 - pt_clip)))))
        cw, sp, ss, st = crossed(cs, sc)
        t_cw.append(cw); t_sp.append(sp); t_ss.append(ss); t_strict.append(st)
        t_p0.append(float(np.mean(pt[yt == 0])))
        t_p1.append(float(np.mean(pt[yt == 1])))

    k_strict = int(sum(t_strict))
    sp_r = float(spearmanr(ys, ps).statistic) if np.std(ps) > 0 else float("nan")
    pe_r = float(pearsonr(ys, ps).statistic) if np.std(ps) > 0 else float("nan")

    # Task-bootstrap AUROC and 10-bin ECE
    bs_auc, bs_ece = [], []
    t_idx = {t: k for k, t in enumerate(T)}
    cell_t = np.array([t_idx[i["task"]] for i in items])
    for b in range(B):
        w = C[b, cell_t]
        # fast weighted ECE10
        edges = np.linspace(0.0, 1.0, 11)
        tot = 0.0
        wsum = float(np.sum(w))
        for j in range(10):
            m = (ps >= edges[j]) & (ps <= edges[j + 1] if j == 9 else ps < edges[j + 1])
            wm = w[m]
            if np.sum(wm) > 0:
                tot += (float(np.sum(wm)) / wsum) * abs(float(np.sum(wm * ps[m]) / np.sum(wm)) - float(np.sum(wm * ys[m]) / np.sum(wm)))
        bs_ece.append(tot)
    ece_pt = ece10(ys, ps)
    ece_ci = [ece_pt, float(np.quantile(bs_ece, 0.025)), float(np.quantile(bs_ece, 0.975))]

    return dict(
        n_tasks=len(T), n_cells=len(items),
        rps=boot_mean(t_rps, C),
        clipped_ce=boot_mean(t_ce, C),
        ece_10bin=ece_ci,
        strict_crossed_win=dict(k=k_strict, n=len(T), rate=k_strict / len(T), cp95=clopper_pearson(k_strict, len(T))),
        crossed_win_tie05=boot_mean(t_cw, C),
        same_prog_win=boot_mean(t_sp, C),
        same_spec_win=boot_mean(t_ss, C),
        auroc=auroc(ys, ps),
        spearman=sp_r,
        pearson=pe_r,
        mean_p_all=float(np.mean(ps)),
        mean_p_y0=boot_mean(t_p0, C),
        mean_p_y1=boot_mean(t_p1, C),
        frac_p_half=float(np.mean(np.abs(ps - 0.5) < 0.05)),
        frac_p_hi90=float(np.mean(ps >= 0.9)),
        _t_rps=t_rps, _t_ce=t_ce, _t_cw=t_cw, _t_strict=t_strict, _t_p0=t_p0, _t_p1=t_p1,
    )


def strip_priv(d: dict) -> dict:
    return {k: v for k, v in d.items() if not k.startswith("_")}


def analyze_all():
    m1_items = json.loads((E / "results/bank61_frozen.json").read_text())
    m0_items = json.loads((E / "results/bank61_m0l.json").read_text())
    T, byt1 = tasks_of(m1_items)
    _, byt0 = tasks_of(m0_items)
    C = cmat(len(T))

    models = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
    summary = dict(n_tasks=len(T), n_cells=len(m1_items), eps=EPS, bootstrap_B=B, seed=SEED, models={}, pairwise_m1l={})
    raw_m1 = {}

    for mod in models:
        res_m = {}
        for arm, items, byt in (("m1l", m1_items, byt1), ("m0l", m0_items, byt0)):
            fp = E / f"results/preds61_{arm}_{mod}.jsonl"
            if not fp.exists():
                continue
            sc = {}
            for line in fp.read_text().splitlines():
                if not line.strip():
                    continue
                r = json.loads(line)
                if r.get("p") is not None:
                    sc[r["id"]] = float(r["p"])
            ev = eval_scores(items, sc, C, T, byt)
            # W vs D strata
            strata = {}
            for fam in ("W", "D"):
                Tf = [t for t in T if byt[t][0]["family"] == fam]
                Cf = cmat(len(Tf))
                itf = [i for i in items if i["family"] == fam]
                bytf = {t: byt[t] for t in Tf}
                strata[fam] = strip_priv(eval_scores(itf, sc, Cf, Tf, bytf))
            # Template breakdown (strict wins + RPS)
            by_tpl = {}
            for tpl in ("W1", "W2", "W3", "D1", "D2", "D3"):
                Tt = [t for t in T if byt[t][0]["template"] == tpl]
                Ct = cmat(len(Tt))
                itt = [i for i in items if i["template"] == tpl]
                bytt = {t: byt[t] for t in Tt}
                evt = eval_scores(itt, sc, Ct, Tt, bytt)
                by_tpl[tpl] = dict(
                    rps=evt["rps"][0], ce=evt["clipped_ce"][0],
                    strict_k=evt["strict_crossed_win"]["k"], strict_n=evt["strict_crossed_win"]["n"],
                    cw=evt["crossed_win_tie05"][0],
                    mean_p_y0=evt["mean_p_y0"][0], mean_p_y1=evt["mean_p_y1"][0],
                )
            ev["strata"] = strata
            ev["by_template"] = by_tpl
            res_m[arm] = ev

        if "m1l" in res_m and "m0l" in res_m:
            a1, a0 = res_m["m1l"], res_m["m0l"]
            res_m["paired_m1l_minus_m0l"] = dict(
                delta_rps=boot_mean(np.array(a1["_t_rps"]) - np.array(a0["_t_rps"]), C),
                delta_ce=boot_mean(np.array(a1["_t_ce"]) - np.array(a0["_t_ce"]), C),
                delta_cw=boot_mean(np.array(a1["_t_cw"]) - np.array(a0["_t_cw"]), C),
                delta_strict=boot_mean(np.array(a1["_t_strict"]) - np.array(a0["_t_strict"]), C),
                delta_p_y0_anchoring=boot_mean(np.array(a1["_t_p0"]) - np.array(a0["_t_p0"]), C),
                delta_p_y1=boot_mean(np.array(a1["_t_p1"]) - np.array(a0["_t_p1"]), C),
            )
            raw_m1[mod] = a1

        summary["models"][mod] = {
            k: (strip_priv(v) if k in ("m1l", "m0l") else v) for k, v in res_m.items()
        }

    # Pairwise M1L contrasts
    pairs = [("claude-opus-5-5", "gpt-6-astra"), ("claude-opus-5-5", "gpt-6.1-sol"), ("gpt-6-astra", "gpt-6.1-sol")]
    for mA, mB in pairs:
        if mA in raw_m1 and mB in raw_m1:
            a, b = raw_m1[mA], raw_m1[mB]
            summary["pairwise_m1l"][f"{mA}_minus_{mB}"] = dict(
                delta_rps=boot_mean(np.array(a["_t_rps"]) - np.array(b["_t_rps"]), C),
                delta_ce=boot_mean(np.array(a["_t_ce"]) - np.array(b["_t_ce"]), C),
                delta_cw=boot_mean(np.array(a["_t_cw"]) - np.array(b["_t_cw"]), C),
                delta_strict=boot_mean(np.array(a["_t_strict"]) - np.array(b["_t_strict"]), C),
            )

    (E / "results/summary61.json").write_text(json.dumps(summary, indent=2))
    print("WROTE results/summary61.json")
    for mod, d in summary["models"].items():
        for arm in ("m1l", "m0l"):
            if arm in d:
                r = d[arm]
                st = r["strict_crossed_win"]
                print(
                    f"{mod:16s} {arm.upper()} | RPS={r['rps'][0]:.4f} [{r['rps'][1]:.4f},{r['rps'][2]:.4f}] "
                    f"| CE={r['clipped_ce'][0]:.4f} [{r['clipped_ce'][1]:.4f},{r['clipped_ce'][2]:.4f}] "
                    f"| ECE10={r['ece_10bin'][0]:.4f} | Strict={st['k']}/{st['n']} ({st['rate']:.3f} CP95 [{st['cp95'][0]:.3f},{st['cp95'][1]:.3f}]) "
                    f"| CW={r['crossed_win_tie05'][0]:.4f} | rho={r['spearman']:.4f} | p(y=0)={r['mean_p_y0'][0]:.3f} p(y=1)={r['mean_p_y1'][0]:.3f}"
                )
        if "paired_m1l_minus_m0l" in d:
            pm = d["paired_m1l_minus_m0l"]
            print(
                f"  -> M1L-M0L: dRPS={pm['delta_rps'][0]:+.4f} [{pm['delta_rps'][1]:+.4f},{pm['delta_rps'][2]:+.4f}] "
                f"| dCE={pm['delta_ce'][0]:+.4f} [{pm['delta_ce'][1]:+.4f},{pm['delta_ce'][2]:+.4f}] "
                f"| dCW={pm['delta_cw'][0]:+.4f} | dP(y=0)={pm['delta_p_y0_anchoring'][0]:+.4f} [{pm['delta_p_y0_anchoring'][1]:+.4f},{pm['delta_p_y0_anchoring'][2]:+.4f}]"
            )


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "gate"
    if cmd == "gate":
        items = json.loads((E / "results/bank61_frozen.json").read_text())
        run_gate(items)
    elif cmd == "analyze":
        analyze_all()
    else:
        raise SystemExit(f"Unknown command: {cmd}")

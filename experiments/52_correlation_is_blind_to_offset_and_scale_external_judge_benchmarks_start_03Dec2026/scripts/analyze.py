"""TLDR: Exp 52 — compute Pearson, Spearman, mean bias (bootstrap CI), MSE, ICC(A,1), Lin's CCC and Bland-Altman limits for released LLM-judge vs human scores on SummEval/G-Eval-4, BiGGen-Bench human_eval and HANNA, plus an affine shift/scale demo; writes results/metrics.csv, results/summary.json."""
from __future__ import annotations
import ast, json, sys
from pathlib import Path
import numpy as np, pandas as pd
from scipy import stats

EXP = Path(__file__).resolve().parents[1]
DATA, RES = EXP / "data", EXP / "results"
B, SEED = 2000, 0


def icc_a1(h: np.ndarray, j: np.ndarray) -> float:
    """ICC(A,1): two-way, absolute agreement, single measure (McGraw & Wong 1996)."""
    Y = np.column_stack([h, j]); n, k = Y.shape
    gm = Y.mean(); rm = Y.mean(1); cm = Y.mean(0)
    msr = k * ((rm - gm) ** 2).sum() / (n - 1)
    msc = n * ((cm - gm) ** 2).sum() / (k - 1)
    sse = ((Y - rm[:, None] - cm[None, :] + gm) ** 2).sum()
    mse_ = sse / ((n - 1) * (k - 1))
    return float((msr - mse_) / (msr + (k - 1) * mse_ + k * (msc - mse_) / n))


def lin_ccc(h: np.ndarray, j: np.ndarray) -> float:
    sxy = np.mean((h - h.mean()) * (j - j.mean()))
    return float(2 * sxy / (h.var() + j.var() + (h.mean() - j.mean()) ** 2))


def metrics(h: np.ndarray, j: np.ndarray, rng: np.random.Generator) -> dict:
    d = j - h; n = len(h)
    idx = rng.integers(0, n, size=(B, n))
    boot = d[idx].mean(1)
    return dict(n=n, human_mean=h.mean(), judge_mean=j.mean(),
                pearson=stats.pearsonr(h, j)[0], spearman=stats.spearmanr(h, j)[0],
                bias=d.mean(), bias_lo=np.percentile(boot, 2.5), bias_hi=np.percentile(boot, 97.5),
                mse=np.mean(d ** 2), icc_a1=icc_a1(h, j), ccc=lin_ccc(h, j),
                loa_lo=d.mean() - 1.96 * d.std(ddof=1), loa_hi=d.mean() + 1.96 * d.std(ddof=1))


def load_geval():
    names = dict(coh="coherence", con="consistency", flu="fluency", rel="relevance")
    for k, dim in names.items():
        rows = json.loads((DATA / f"geval_gpt4_{k}_detailed.json").read_text())
        h, j = [], []
        for r in rows:
            sc = r["scores"] if isinstance(r["scores"], dict) else ast.literal_eval(r["scores"])
            vals = []
            for s in r["all_responses"]:
                try: vals.append(float(str(s).strip().split()[0].strip(".")))
                except (ValueError, IndexError): pass
            if vals:
                h.append(sc[dim]); j.append(np.mean(vals))
        yield "SummEval/G-Eval", dim, "GPT-4 (G-Eval, mean of 20)", np.array(h, float), np.array(j, float), dim == "fluency"


def load_biggen():
    df = pd.read_parquet(DATA / "biggen_human_eval.parquet")
    def num(v):
        s = str(v).strip()
        if s.startswith("["): return float(np.mean([float(t) for t in s.strip("[]").split()]))
        try: return float(s)
        except ValueError: return np.nan
    judges = {"gpt4_score": "GPT-4", "gpt4_04_turbo_score": "GPT-4-Turbo-04", "claude_score": "Claude (as released)",
              "prometheus_8x7b_score": "Prometheus-8x7B (mean of 5)", "prometheus_8x7b_bgb_score": "Prometheus-8x7B-BGB (mean of 5)"}
    h_all = df["human_score"].map(num)
    for col, name in judges.items():
        j = df[col].map(num); ok = h_all.notna() & j.notna() & (j > 0)
        yield "BiGGen-Bench human_eval", "overall (task rubric)", name, h_all[ok].to_numpy(float), j[ok].to_numpy(float), False


def load_hanna():
    df = pd.read_csv(DATA / "hanna_metric_scores_llm.csv")
    crit = dict(RE="Relevance", CH="Coherence", EM="Empathy", SU="Surprise", EG="Engagement", CX="Complexity")
    L = lambda c: np.concatenate([np.array(ast.literal_eval(v), float) for v in df[c]])
    for ab, full in crit.items():
        h = L(full)
        for judge in ["ChatGPT", "Llama-13B", "Mistral-7B", "Beluga-13B", "OrcaPlatypus"]:
            for p in [1, 2, 3, 4]:
                col = f"{judge} {ab} {p}"
                if col not in df: continue
                j = L(col); ok = ~np.isnan(h) & ~np.isnan(j)
                yield "HANNA", full.lower(), f"{judge} prompt {p}", h[ok], j[ok], not (judge == "ChatGPT" and p == 1)


def affine_demo(h, j):
    out = {}
    for tag, jj in [("orig", j), ("shift+1", j + 1), ("scale1.5", h.mean() + 1.5 * (j - h.mean()))]:
        out[tag] = dict(pearson=stats.pearsonr(h, jj)[0], spearman=stats.spearmanr(h, jj)[0],
                        bias=float(np.mean(jj - h)), ccc=lin_ccc(h, jj), icc_a1=icc_a1(h, jj))
    return out


def main():
    RES.mkdir(exist_ok=True); rng = np.random.default_rng(SEED); rows = []; demos = {}
    for loader in (load_geval, load_biggen, load_hanna):
        for bench, dim, judge, h, j, sens in loader():
            m = metrics(h, j, rng); m.update(benchmark=bench, dimension=dim, judge=judge, sensitivity_only=sens)
            m["affine_max_abs_dpearson"] = max(abs(stats.pearsonr(h, a + b * j)[0] - m["pearson"]) for a, b in [(1, 1), (-2, 3), (0.5, 0.2)])
            m["neg_scale_pearson"] = stats.pearsonr(h, 1 - 2 * j)[0]
            m["monotone_dspearman"] = abs(stats.spearmanr(h, np.exp(j))[0] - m["spearman"])
            rows.append(m); demos[f"{bench} | {dim} | {judge}"] = affine_demo(h, j)
    df = pd.DataFrame(rows)
    cols = ["benchmark", "dimension", "judge", "sensitivity_only", "n", "human_mean", "judge_mean", "pearson", "spearman",
            "bias", "bias_lo", "bias_hi", "mse", "icc_a1", "ccc", "loa_lo", "loa_hi", "affine_max_abs_dpearson",
            "neg_scale_pearson", "monotone_dspearman"]
    df[cols].to_csv(RES / "metrics.csv", index=False, float_format="%.4f")
    head = df[~df.sensitivity_only].copy()
    head["h1_pair"] = (head.pearson >= 0.5) & (head.bias.abs() >= 0.3) & ((head.bias_lo > 0) | (head.bias_hi < 0)) & (head.ccc <= head.pearson - 0.1)
    h1_benches = sorted(head[head.h1_pair].benchmark.unique())
    allp = df
    summary = dict(
        H0_max_abs_dpearson_affine=float(df.affine_max_abs_dpearson.max()),
        H0_neg_scale_flip_max_err=float((df.neg_scale_pearson + df.pearson).abs().max()),
        H0_max_abs_dspearman_monotone=float(df.monotone_dspearman.max()),
        H1_benchmarks_with_qualifying_pair=h1_benches, H1_supported=len(h1_benches) >= 2,
        H1_qualifying_pairs=head[head.h1_pair][["benchmark", "dimension", "judge", "pearson", "bias", "bias_lo", "bias_hi", "ccc", "icc_a1"]].round(3).to_dict("records"),
        H2_share_bias_ci_excludes_0_all_rows=float(((allp.bias_lo > 0) | (allp.bias_hi < 0)).mean()),
        H2_share_bias_ci_excludes_0_headline=float(((head.bias_lo > 0) | (head.bias_hi < 0)).mean()),
        H2_median_r_minus_ccc_headline=float((head.pearson - head.ccc).median()),
        n_rows=len(df), n_headline=len(head), affine_demos=demos)
    (RES / "summary.json").write_text(json.dumps(summary, indent=1, default=float))
    print(json.dumps({k: v for k, v in summary.items() if k != "affine_demos"}, indent=1, default=float))
    print(head[["benchmark", "dimension", "judge", "n", "pearson", "spearman", "bias", "bias_lo", "bias_hi", "icc_a1", "ccc"]].round(3).to_string())


if __name__ == "__main__":
    sys.exit(main())

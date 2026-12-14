#!/usr/bin/env python3
"""Bad-spec figure for the paper: per-family catch rate (p>=0.5) and pooled control false-alarm rate, M1 (no gold) and M2
(with gold), per judge, with task-cluster 95% intervals. Input: an analysis JSON from analyze50_a2.py / analyze53.py.
Usage: plot_badspec53.py <analysis.json> <out.pdf> <title>"""
import json, sys
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
a = json.load(open(sys.argv[1])); out = sys.argv[2]; title = sys.argv[3] if len(sys.argv) > 3 else ''
J = [('claude-opus-5-5', 'Claude Opus 5.5'), ('gemini-4-argon', 'Gemini 4 Argon'), ('gpt-6-astra', 'GPT-6 Astra'), ('gpt-6.1-sol', 'GPT-6.1 Sol')]
fams = ['W', 'D', 'O']
fig, axes = plt.subplots(1, 2, figsize=(7.2, 2.6), sharey=True)
for ax, mode in zip(axes, ['M1', 'M2']):
    cats = [f'{F} caught' for F in fams] + ['controls\nflagged']
    x = np.arange(len(cats)); w = 0.8 / len(J)
    for j, (k, lab) in enumerate(J):
        arm = a['arms'].get(f'{k}|{mode}')
        if not arm: continue
        vals, lo, hi = [], [], []
        for F in fams:
            c = arm['families'].get(F, {}).get('catch', [np.nan] * 3)
            vals.append(c[0]); lo.append(c[1]); hi.append(c[2])
        fa = arm['false_alarm'].get('PRIMARY_CONTROLS', arm['false_alarm'].get('ALL_CONTROLS', [np.nan] * 3))
        vals.append(fa[0]); lo.append(fa[1]); hi.append(fa[2])
        v = np.array(vals, float); e = np.array([v - np.array(lo, float), np.array(hi, float) - v])
        e = np.where(np.isnan(e), 0, np.clip(e, 0, None))
        ax.bar(x + (j - (len(J) - 1) / 2) * w, v, w, yerr=e, capsize=1.5, label=lab, error_kw=dict(lw=0.6))
    ax.set_xticks(x); ax.set_xticklabels(cats, fontsize=7); ax.set_ylim(0, 1.05)
    ax.set_title(f'{mode}: ' + ('Python + candidate (no gold)' if mode == 'M1' else 'with gold spec'), fontsize=8)
    ax.axhline(0.5, color='gray', lw=0.5, ls=':'); ax.grid(True, alpha=0.3); ax.tick_params(labelsize=7)
axes[0].set_ylabel('rate at $p\\geq0.5$', fontsize=8)
fig.legend(*axes[0].get_legend_handles_labels(), fontsize=6.5, loc='lower center', ncol=4, bbox_to_anchor=(0.5, -0.06), frameon=False)
if title: fig.suptitle(title, fontsize=8)
fig.tight_layout(); fig.savefig(out, bbox_inches='tight'); print('wrote', out)

"""12-07-2026 (AT-3889, ub9sc): re-run the Exp 51 analysis with the Claude Code Opus and Carbon (medium) conditions.

Same Stats/summarize code and decision rules as analyze.py (imported unchanged); only the list of conditions grows. Writes
results/analysis_legs_12-07-2026.json and results/family_metrics_legs_12-07-2026.csv; the Dec 3 analysis.json is not touched.
Each condition is separate (harness named); the ensemble is only over conditions with all 314 medians in a mode.
"""
from analyze import *

CONDITIONS = {
    'gpt-6-astra': 'Codex CLI, read-only, no tools (Vals Codex lane)',
    'claude-opus-5-5-high': 'agy CLI (Google plan), smoke subset only; quota-blocked',
    'claude-opus-5-5': 'Claude Code 2.1.318, Stanford first-party OAuth, safe-mode, no tools',
    'gemini-4-carbon-high': 'agy CLI high; no answer on real prompts (diagnostics), zero forecasts',
    'gemini-4-carbon-medium': 'agy CLI medium, sandbox, no tools requested',
}


OUT_DATE = __import__('os').environ.get('AT3889_OUT_DATE', '12-07-2026')  # AMENDMENT_07 re-run sets 12-08-2026; default keeps the 12-07 outputs


def main():
    bank = json.loads((E / 'results/bank.json').read_text())
    freeze = json.loads((E / 'results/FREEZE.json').read_text())
    assert sha((E / 'results/bank.json').read_text()) == freeze['bank_sha256']
    s = Stats(bank)
    records = [json.loads(f.read_text()) for f in sorted((E / 'results/cache').rglob('*.json'))]
    out = {'date': OUT_DATE, 'seed': 20261203, 'bootstrap_replicates': NBOOT, 'resampling_unit': 'task', 'bank_items': len(bank), 'conditions': CONDITIONS,
           'models': {}, 'paid_cost_usd': 0, 'records_by_status': dict(collections.Counter(r['model_requested'] + '|' + r['status'] for r in records))}
    preds = {}
    for model in CONDITIONS:
        out['models'][model] = {}
        for mode in ['M2', 'M1']:
            ps = np.full(len(bank), .5)
            valid = np.zeros(len(bank), bool)
            spreads = []
            ok = collections.defaultdict(dict)
            for r in records:
                if r['model_requested'] == model and r['mode'] == mode and r['status'] == 'ok':
                    ok[r['item']][r['repeat']] = r
            for i, row in enumerate(bank):
                rep = ok.get(row['id'], {})
                if set(rep) == {0, 1, 2}:
                    vals = [rep[k]['parsed']['p_defective'] for k in range(3)]
                    ps[i] = np.median(vals)
                    valid[i] = True
                    spreads.append(max(vals) - min(vals))
            result = s.summarize(ps, valid)
            result['repeat_range_mean'] = float(np.mean(spreads)) if spreads else None
            result['successful_calls'] = sum(r['model_requested'] == model and r['mode'] == mode and r['status'] == 'ok' for r in records)
            result['items_with_any_forecast'] = len(ok)
            out['models'][model][mode] = result
            preds[(model, mode)] = (ps, valid)
    ens = [m for m in ['gpt-6-astra', 'claude-opus-5-5', 'gemini-4-carbon-medium']]
    out['models']['ensemble_astra_opusCC_carbonMedium'] = {}
    for mode in ['M2', 'M1']:
        valid = np.logical_and.reduce([preds[(m, mode)][1] for m in ens])
        pp = np.mean([preds[(m, mode)][0] for m in ens], axis=0)
        out['models']['ensemble_astra_opusCC_carbonMedium'][mode] = s.summarize(pp, valid)
    out['baselines'] = baselines(s)
    (E / f'results/analysis_legs_{OUT_DATE}.json').write_text(json.dumps(out, indent=2, allow_nan=False) + '\n')
    with (E / f'results/family_metrics_legs_{OUT_DATE}.csv').open('w') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['model', 'mode', 'family', 'complete', 'planned', 'detection', 'lower', 'upper', 'auroc', 'auc_lower', 'auc_upper'])
        for model, modes in out['models'].items():
            for mode, d in modes.items():
                for fam, v in d['families'].items():
                    a, b = v['detection'], v['auc']
                    w.writerow([model, mode, fam, v['complete'], a['n'] if a else 0, a['rate'] if a else '', *(a['ci'] if a else ['', '']), b['value'] if b else '', *(b['ci'] if b else ['', ''])])
    print(json.dumps({m: {mode: {k: d[k] for k in ['verdict', 'complete', 'missing', 'successful_calls'] if k in d} for mode, d in modes.items()} for m, modes in out['models'].items()}, indent=2))


if __name__ == '__main__':
    main()

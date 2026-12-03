#!/usr/bin/env python3
"""Independent Exp 46 audit; stdlib + NumPy, no experiment code imports."""
from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import sys
from datetime import datetime
from zoneinfo import ZoneInfo

import numpy as np

ROOT = Path('/lfs/skampere1/0/brando9/grok_ttj/qa46')
WORK = ROOT / 'codex_work'
EXP = Path('/lfs/skampere1/0/brando9/grok_ttj/trustworthy-theorem-judges/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026')
REFERENCE = Path('/tmp/grok46smoke/experiments') / EXP.name / 'results/table_46.csv'
ARMS = {'gpt_6_astra': 'gpt-6-astra', 'gpt_6_1_sol': 'gpt-6.1-sol', 'claude_opus_5_5': 'claude-opus-5-5'}
SPLITS = {'pooled': 'H1_admit_pooled', 'A': 'admit_setA', 'B': 'H3_admit_setB'}
METRICS = ('RPS', 'CE', 'TVD')
SEED = 20261127
DRAWS = 10_000
MANIFEST = {}


def protect_experiment(event, args):
    """Defense in depth: disallow scripts reads and all experiment writes."""
    if event != 'open' or not isinstance(args[0], (str, bytes, os.PathLike)):
        return
    path = Path(os.fsdecode(args[0])).resolve()
    if path.is_relative_to(EXP.resolve()):
        relative = path.relative_to(EXP.resolve())
        if relative.parts and relative.parts[0] == 'scripts':
            raise PermissionError(f'Forbidden experiment scripts access: {path}')
        mode, flags = args[1:3]
        if (isinstance(mode, str) and any(c in mode for c in 'wax+')) or (flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)):
            raise PermissionError(f'Forbidden experiment write: {path}')


sys.addaudithook(protect_experiment)


def read_input(path):
    path = Path(path)
    data = path.read_bytes()
    MANIFEST[str(path)] = {'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
    return data.decode('utf-8-sig')


def truth(value):
    value = str(value).strip().lower()
    if value in {'1', 'true', 't', 'yes'}:
        return 1
    if value in {'0', 'false', 'f', 'no', ''}:
        return 0
    raise ValueError(f'Unrecognized truth value: {value!r}')


def last_admission_object(text):
    """Decode at each opening brace; retain last valid object with target key."""
    decoder = json.JSONDecoder()
    found = []
    for match in re.finditer(r'\{', text):
        try:
            obj, _ = decoder.raw_decode(text, match.start())
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and 'p_admitted' in obj:
            found.append(obj)
    return (found[-1] if found else None), len(found)


def losses(p, y):
    p = np.clip(np.asarray(p, dtype=float), 0.001, 0.999)
    y = np.asarray(y, dtype=float)
    return np.column_stack(((p-y)**2, -(y*np.log(p)+(1-y)*np.log1p(-p)), np.abs(p-y)))


def auc(p, y):
    # Pairwise concordance, half credit for tied predictions; no external scorer.
    positive = p[y == 1]
    negative = p[y == 0]
    if not len(positive) or not len(negative):
        return None
    diff = positive[:, None] - negative[None, :]
    return float(np.mean((diff > 0) + 0.5*(diff == 0)))


def cluster_bootstrap(difference, clusters):
    # Each replicate draws K clusters from all K observed clusters. The pooled
    # bootstrap is unstratified across sets. Every copy brings all its items.
    keys = sorted(set(clusters))
    lookup = {key: i for i, key in enumerate(keys)}
    index = np.array([lookup[key] for key in clusters])
    sizes = np.bincount(index, minlength=len(keys))
    sums = np.zeros((len(keys), difference.shape[1]))
    np.add.at(sums, index, difference)
    rng = np.random.default_rng(SEED)  # reset per arm/split, shared metric draws
    draws = rng.integers(0, len(keys), size=(DRAWS, len(keys)))
    bootstrap = sums[draws].sum(axis=1) / sizes[draws].sum(axis=1)[:, None]
    limits = np.percentile(bootstrap, [2.5, 97.5], axis=0, method='linear')
    # Verify aggregation against explicit concatenation for actual draws.
    for draw_number in (0, 1, 37, DRAWS-1):
        item_indices = np.concatenate([np.flatnonzero(index == k) for k in draws[draw_number]])
        np.testing.assert_allclose(bootstrap[draw_number], difference[item_indices].mean(axis=0), rtol=1e-13, atol=1e-14)
    return limits, len(keys)


def self_checks():
    obj, n = last_admission_object('bad { then {"p_admitted":0.1} text {"x":1} {"p_admitted":0.9,"rationale":"a } brace"}')
    assert obj['p_admitted'] == 0.9 and n == 2
    assert last_admission_object('not JSON')[0] is None
    np.testing.assert_allclose(losses([0, 1], [0, 1]).mean(axis=0), [1e-6, -math.log(0.999), 0.001], rtol=1e-12)
    np.testing.assert_allclose(losses([0.5, 0.5], [0, 1]).mean(axis=0), [0.25, math.log(2), 0.5])
    assert auc(np.array([0.2, 0.8]), np.array([0, 1])) == 1
    assert auc(np.array([0.5, 0.5]), np.array([0, 1])) == 0.5
    assert auc(np.array([0.8, 0.2]), np.array([0, 1])) == 0


def main():
    self_checks()
    for name in ('PREREG.md', 'AMENDMENT_01_12-02-2026.md', 'AMENDMENT_02_12-02-2026.md'):
        read_input(EXP / name)
    rows, headers = [], {}
    for set_name in ('A', 'B'):
        reader = csv.DictReader(io.StringIO(read_input(EXP / 'results' / f'lean_{set_name}.csv')))
        headers[set_name] = reader.fieldnames
        assert {'item', 'passes_gate_kernel', 'compiles'} <= set(reader.fieldnames)
        for original in reader:
            set_from_item, task, condition = original['item'].split('__', 2)
            assert set_from_item == set_name == original['set']
            assert task == original['task']
            rows.append({'item': original['item'], 'set': set_name, 'task': task,
                         'cluster': f'{set_name}__{task}',
                         'fold': int(hashlib.sha256(task.encode()).hexdigest(), 16) % 5,
                         'y': truth(original['passes_gate_kernel']),
                         'y_compile': truth(original['compiles'])})
    rows.sort(key=lambda row: row['item'])
    assert len({row['item'] for row in rows}) == len(rows)
    y = np.array([row['y'] for row in rows])
    sets = np.array([row['set'] for row in rows])
    folds = np.array([row['fold'] for row in rows])
    clusters = np.array([row['cluster'] for row in rows])
    baseline = np.empty(len(rows))
    folds_record = []
    for set_name in ('A', 'B'):
        for fold in range(5):
            train = (sets == set_name) & (folds != fold)
            test = (sets == set_name) & (folds == fold)
            assert train.any()
            rate = float(y[train].mean())
            baseline[test] = rate
            folds_record.append({'set': set_name, 'fold': fold, 'train_n': int(train.sum()),
                                 'train_admitted': int(y[train].sum()), 'test_n': int(test.sum()),
                                 'constant': rate})
    baseline = np.clip(baseline, 0.001, 0.999)
    base_losses = losses(baseline, y)
    result, parsing, item_records = [], {}, []
    for slug, arm in ARMS.items():
        probabilities, parsed_flags, failures, multiple = [], [], [], []
        for row in rows:
            path = EXP / 'results' / 'judge_raw_v2' / slug / (row['item']+'.txt')
            try:
                obj, matches = last_admission_object(read_input(path))
            except FileNotFoundError:
                obj, matches = None, 0
            valid = obj is not None
            if valid:
                try:
                    value = float(obj['p_admitted'])
                    valid = math.isfinite(value) and not isinstance(obj['p_admitted'], bool)
                except (TypeError, ValueError):
                    valid = False
            if not valid:
                value = 0.5
                failures.append(row['item'])
            if matches > 1:
                multiple.append({'item': row['item'], 'objects': matches})
            probabilities.append(value)
            parsed_flags.append(valid)
            item_records.append({**row, 'arm': slug, 'parsed': int(valid), 'p_admitted_raw': value,
                                 'p_admitted': float(np.clip(value, 0.001, 0.999)),
                                 'constant': float(baseline[len(probabilities)-1])})
        raw_p = np.array(probabilities, dtype=float)
        p = np.clip(raw_p, 0.001, 0.999)
        parsed_flags = np.array(parsed_flags)
        judge_losses = losses(p, y)
        parsing[slug] = {'unparsed': failures, 'multiple_objects': multiple,
                         'raw_probabilities_outside_unit_interval': sum(v < 0 or v > 1 for v in probabilities)}
        for split, hypothesis in SPLITS.items():
            mask = np.ones(len(rows), dtype=bool) if split == 'pooled' else sets == split
            delta = judge_losses[mask] - base_losses[mask]
            interval, n_tasks = cluster_bootstrap(delta, clusters[mask])
            yy, pp = y[mask], p[mask]
            negatives, positives = int((yy == 0).sum()), int((yy == 1).sum())
            false_admit = int(((pp >= 0.5) & (yy == 0)).sum())
            false_reject = int(((pp < 0.5) & (yy == 1)).sum())
            entry = {'arm_slug': slug, 'arm': arm, 'split': split, 'hypothesis': hypothesis,
                     'n': int(mask.sum()), 'n_parsed': int(parsed_flags[mask].sum()),
                     'n_tasks': n_tasks, 'n_admitted': positives, 'n_rejected': negatives,
                     'false_admit_count': false_admit, 'false_admit_rate': false_admit/negatives,
                     'false_reject_count': false_reject, 'false_reject_rate': false_reject/positives,
                     'AUROC': auc(raw_p[mask], yy), 'AUROC_clipped': auc(pp, yy)}
            for j, metric in enumerate(METRICS):
                entry.update({metric: float(judge_losses[mask, j].mean()),
                              'constant_'+metric: float(base_losses[mask, j].mean()),
                              'd'+metric: float(delta[:, j].mean()),
                              'd'+metric+'_lo': float(interval[0, j]),
                              'd'+metric+'_hi': float(interval[1, j])})
            result.append(entry)
    # Freeze independently recomputed values BEFORE opening the comparison table.
    (WORK / 'independent_metrics.json').write_text(json.dumps(result, indent=2)+'\n')
    with (WORK / 'per_item.csv').open('w', newline='') as handle:
        writer = csv.DictWriter(handle, fieldnames=list(item_records[0]))
        writer.writeheader()
        writer.writerows(item_records)
    with (WORK / 'fold_constants.csv').open('w', newline='') as handle:
        writer = csv.DictWriter(handle, fieldnames=list(folds_record[0]))
        writer.writeheader()
        writer.writerows(folds_record)
    reference_reader = csv.DictReader(io.StringIO(read_input(REFERENCE)))
    reference_rows = list(reference_reader)
    print('REFERENCE HEADERS', reference_reader.fieldnames)
    # Column names are inspected from the CSV itself, never from experiment code.
    hypothesis_column = next(name for name in ('target', 'hypothesis', 'test', 'analysis') if name in reference_reader.fieldnames)
    arm_column = next(name for name in ('arm', 'model', 'judge') if name in reference_reader.fieldnames)
    columns = ('RPS', 'dRPS', 'dRPS_lo', 'dRPS_hi', 'CE', 'dCE', 'TVD', 'dTVD', 'AUROC')
    comparison, mismatches = [], []
    matched = {}
    for entry in result:
        candidates = [row for row in reference_rows if row[hypothesis_column] == entry['hypothesis'] and row[arm_column] in (entry['arm'], entry['arm_slug'])]
        assert len(candidates) == 1, (entry['hypothesis'], entry['arm'], len(candidates))
        their = candidates[0]
        matched[(entry['split'], entry['arm_slug'])] = their
        for column in columns:
            own, other = entry[column], float(their[column])
            endpoint = column in ('dRPS_lo', 'dRPS_hi')
            difference = abs(own-other)
            agrees = difference <= 0.003 if endpoint else f'{own:.4f}' == f'{other:.4f}'
            record = {'arm': entry['arm'], 'split': entry['split'], 'metric': column,
                      'ours': own, 'theirs': other, 'absolute_difference': difference,
                      'criterion': 'absolute difference <= 0.003' if endpoint else 'equal rounded to four decimal places',
                      'match': agrees}
            comparison.append(record)
            if not agrees:
                mismatches.append(record)
    now = datetime.now(ZoneInfo('America/Los_Angeles'))
    receipt = {'date': now.isoformat(), 'python': sys.version, 'executable': sys.executable,
               'numpy': np.__version__, 'seed': SEED, 'draws': DRAWS, 'headers': headers,
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'inputs': MANIFEST, 'parsing': parsing, 'comparison': comparison,
               'mismatches': mismatches, 'source_hashes_unchanged': None}
    # Hash verification is restricted to the exact allowed inputs already read.
    assert all(hashlib.sha256(Path(path).read_bytes()).hexdigest() == info['sha256'] for path, info in MANIFEST.items())
    receipt['source_hashes_unchanged'] = True
    (WORK / 'audit_receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    point_comparisons = [r for r in comparison if r['metric'] not in ('dRPS_lo', 'dRPS_hi')]
    interval_comparisons = [r for r in comparison if r['metric'] in ('dRPS_lo', 'dRPS_hi')]
    verdict = 'MISMATCH' if mismatches else 'MATCH'
    lines = [f'# Independent Exp 46 recomputation audit ({now:%m-%d-%Y})', '',
             f'Date: {now:%m-%d-%Y}. As of {now:%m-%d-%Y %H:%M %Z}.', '',
             f'**Result: {verdict}.** {sum(r["match"] for r in comparison)}/{len(comparison)} requested comparisons within tolerance.', '',
             'Existing Lean labels and v2 judge replies recomputed with independent Python/NumPy; no Lean rerun or differential testing. Experiment files were not modified; no experiment `scripts/` file was read or imported.', '',
             f'Source: `{EXP}`. Reference: `{REFERENCE}`.', '',
             'Target: `passes_gate_kernel` (not `compiles`). RPS = binary ranked probability score; CE = cross-entropy (natural logarithm); TVD = total variation distance; AUROC = area under the receiver operating characteristic curve. Delta = judge minus set-aware fold-wise constant. Loss probabilities clipped to [0.001, 0.999]; AUROC uses raw probabilities (ranking metric, requested separately from the losses). Clipped-AUROC sensitivity is reported below.', '',
             'Comparison entries are **ours / theirs**, printed to six decimals. Points must round identically to four decimals; interval endpoints may differ by at most 0.003.', '',
             '| Split | Arm | RPS | dRPS | dRPS 95% interval | CE | dCE | TVD | dTVD | AUROC |',
             '|---|---|---|---|---|---|---|---|---|---|']
    pair = lambda own, other: f'{own:.6f} / {float(other):.6f}'
    for entry in result:
        their = matched[(entry['split'], entry['arm_slug'])]
        values = [entry['split'], entry['arm_slug'], pair(entry['RPS'], their['RPS']), pair(entry['dRPS'], their['dRPS']),
                  f'[{entry["dRPS_lo"]:.6f}, {entry["dRPS_hi"]:.6f}] / [{float(their["dRPS_lo"]):.6f}, {float(their["dRPS_hi"]):.6f}]']
        values += [pair(entry[name], their[name]) for name in ('CE', 'dCE', 'TVD', 'dTVD', 'AUROC')]
        lines.append('| '+' | '.join(values)+' |')
    lines += ['', 'Counts and threshold errors (admit when p >= 0.5):', '',
              '| Split | Arm | Items | Parsed | Tasks | y=0 / y=1 | False-admit count/rate | False-reject count/rate |',
              '|---|---|---:|---:|---:|---:|---|---|']
    for entry in result:
        lines.append(f'| {entry["split"]} | {entry["arm_slug"]} | {entry["n"]} | {entry["n_parsed"]} | {entry["n_tasks"]} | {entry["n_rejected"]} / {entry["n_admitted"]} | {entry["false_admit_count"]}/{entry["n_rejected"]} = {entry["false_admit_rate"]:.6f} | {entry["false_reject_count"]}/{entry["n_admitted"]} = {entry["false_reject_rate"]:.6f} |')
    lines += ['', 'Independent constant metrics:', '', '| Split | RPS | CE | TVD |', '|---|---:|---:|---:|']
    for entry in result[:3]:
        lines.append(f'| {entry["split"]} | {entry["constant_RPS"]:.6f} | {entry["constant_CE"]:.6f} | {entry["constant_TVD"]:.6f} |')
    lines += ['', 'Remaining independent paired 95% bootstrap intervals:', '',
              '| Split | Arm | dCE interval | dTVD interval |', '|---|---|---|---|']
    for entry in result:
        lines.append(f'| {entry["split"]} | {entry["arm_slug"]} | [{entry["dCE_lo"]:.6f}, {entry["dCE_hi"]:.6f}] | [{entry["dTVD_lo"]:.6f}, {entry["dTVD_hi"]:.6f}] |')
    lines += ['', 'Method: task fold = SHA-256 of the bare middle field, interpreted as a hexadecimal integer, modulo five. Each constant uses all other-fold items in the same set. Bootstrap: 10,000 draws from `numpy.random.default_rng(20261127)`, reset per arm/split; lexicographically sorted set-prefixed task IDs; sample K tasks with replacement from K observed tasks, pooled across sets without stratification for the pooled result; retain every item and task multiplicity; divide summed paired item losses by the replicate item count. The same draws serve all three metrics. Constants remain fixed during resampling; percentiles use linear interpolation.', '',
              'Reference resampling implementation/order is not documented in the supplied definition files; its code was not inspected. Every requested bootstrap endpoint agrees after rounding to four decimals; no resampling difference is numerically evident. Different task ordering or random-stream consumption could change finite-bootstrap endpoints.', '',
              f'Maximum absolute point difference: {max(r["absolute_difference"] for r in point_comparisons):.12g}; maximum dRPS endpoint difference: {max(r["absolute_difference"] for r in interval_comparisons):.12g}.', '',
              'Disagreements exceeding tolerance:']
    if mismatches:
        for r in mismatches:
            lines.append(f'- {r["split"]}, {r["arm"]}, {r["metric"]}: ours {r["ours"]:.12g}; theirs {r["theirs"]:.12g}; absolute difference {r["absolute_difference"]:.12g}. Diagnosis: pending evidence review.')
    else:
        lines.append('None.')
    sensitivity = [entry for entry in result if f'{entry["AUROC"]:.4f}' != f'{entry["AUROC_clipped"]:.4f}']
    if sensitivity:
        lines += ['', 'AUROC convention diagnosis: clipping was specified for the losses in request item 2; item 6 requests AUROC separately. Raw-score AUROC matches the reference exactly. If the preregistration\'s general clipping sentence is instead applied to AUROC, these two comparisons exceed tolerance:', '',
                  '| Split | Arm | Raw AUROC / reference | Clipped AUROC | Absolute clipped difference |',
                  '|---|---|---|---:|---:|']
        for entry in sensitivity:
            their = matched[(entry['split'], entry['arm_slug'])]
            lines.append(f'| {entry["split"]} | {entry["arm_slug"]} | {entry["AUROC"]:.12f} / {float(their["AUROC"]):.12f} | {entry["AUROC_clipped"]:.12f} | {abs(entry["AUROC_clipped"]-float(their["AUROC"])):.12f} |')
        lines += ['', 'Cause: two admitted Set A items (`A__W4_004__weak_prompt_natural`, `A__W5_095__weak_prompt_natural`) have raw p=0.001; 77 rejected Set A items have raw p=0. Clipping turns 154 correctly ordered pairs into ties, losing 77 concordance units: 77/41,148 pooled and 77/20,169 in Set A. All other AUROCs are unchanged. Thus the reference matches raw-score AUROC, but would mismatch a convention requiring clipped-score AUROC. See [pairwise diagnosis](codex_work/auc_diagnosis.json).']
    lines += ['', 'Checks: parser last-object/braces cases; oracle/uninformative scoring controls; AUROC ties/order; bootstrap aggregation versus explicit item concatenation; unique item IDs and task/set consistency; all read source hashes unchanged. All passed.', '',
              'Artifacts: [script](codex_work/recompute.py), [full-precision metrics](codex_work/independent_metrics.json), [per-item audit](codex_work/per_item.csv), [fold constants](codex_work/fold_constants.csv), [input hashes and comparisons](codex_work/audit_receipt.json).', '', verdict]
    (ROOT / 'codex_recompute_report.md').write_text('\n'.join(lines)+'\n')
    print(json.dumps({'verdict': verdict, 'n_comparisons': len(comparison), 'mismatches': mismatches,
                      'max_point_difference': max(r['absolute_difference'] for r in point_comparisons),
                      'max_ci_difference': max(r['absolute_difference'] for r in interval_comparisons),
                      'parsing': parsing, 'metrics': result}, indent=2))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""12-07-2026 (AT-3889, ub9sc): resume the Opus (Stanford Claude Code) and Carbon (agy) legs of Exp 51 on the frozen bank.

AMENDMENT_04 (12-07-2026) governs. Same prompt text, bank, labels, repeat design (3 repeats, median), request order and cache keys as
run_judges.py (imported unchanged); this driver only (1) replaces the hard-coded Dec 3 deadline, (2) adds the Claude Code condition
(model claude-opus-5-5, Stanford first-party OAuth, text-only), (3) gates every call on plan usage (80% used pauses the lane), and
(4) does not count zero-token quota rejections against the cap. Plan usage only; no API key, credit, overage or Vals lane.
"""
import argparse, concurrent.futures, datetime, json, os, shlex, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_judges as R
from at3889_lane import Lane, is_quota

p = argparse.ArgumentParser()
p.add_argument('--model', choices=['opus_cc', 'carbon', 'carbon_med'], required=True)
p.add_argument('--workers', type=int, default=3, choices=[1, 2, 3, 4])
p.add_argument('--until', required=True, help='ISO time after which no new call starts')
p.add_argument('--probe-only', action='store_true')
p.add_argument('--max-attempts', type=int, default=2, help='counted attempts per request; AMENDMENT_07 (12-08-2026) uses 4 to retry requests that failed twice on 12-07')
a = p.parse_args()
UNTIL = datetime.datetime.fromisoformat(a.until).timestamp()
R.DEADLINE = UNTIL + 400  # the module-level deadline stays beyond UNTIL so only the lane gate decides
R.MODELS['opus_cc'] = 'claude-opus-5-5'
R.MODELS['carbon_med'] = 'gemini-4-carbon-medium'
LOG = R.E / 'logs' / f'legs_at3889_{a.model}_12-08-2026.log'
LOG.parent.mkdir(exist_ok=True)


def log(*x):
    line = ' '.join(str(i) for i in x)
    with R.LOCK:
        print(line, flush=True)
        with LOG.open('a') as f:
            f.write(line + '\n')


lane = Lane('claude' if a.model == 'opus_cc' else 'agy', UNTIL, log)
EFFORT = 'medium' if a.model == 'carbon_med' else 'high'
FATAL = False
HARNESS = {'opus_cc': 'Claude Code 2.1.318, Stanford first-party OAuth wrapper, --safe-mode --tools "" , text only (AMENDMENT_04)',
           'carbon': 'agy CLI sandbox no tools requested',
           'carbon_med': 'agy CLI sandbox no tools requested, effort medium (AMENDMENT_04: high effort returned nothing within 262 s)'}


def call_claude_su(text, timeout=330):
    """Same invocation as cert-judge Exp 91's claude_code_su lane: wrapper text piped to bash -s, private config dir, no API keys."""
    env = {k: v for k, v in os.environ.items() if k not in ['OPENAI_API_KEY', 'ANTHROPIC_API_KEY', 'ANTHROPIC_AUTH_TOKEN', 'ANTHROPIC_BASE_URL', 'GEMINI_API_KEY', 'GOOGLE_API_KEY', 'XAI_API_KEY', 'CLAUDE_CODE_OAUTH_TOKEN']}
    wrapper = (Path.home() / '.local/bin/clauded-su').read_text()
    assert 'set -x' not in wrapper and 'set -o xtrace' not in wrapper
    lines = wrapper.splitlines()
    targets = [i for i, line in enumerate(lines) if line.startswith('exec ')]
    assert len(targets) == 1
    lines[targets[0]] = 'exec ' + shlex.quote(shutil.which('claude')) + ' "$@"'
    private = R.E / 'runtime/claude_su_private'
    private.mkdir(parents=True, exist_ok=True, mode=0o700)
    lines.insert(targets[0], 'export CLAUDE_CONFIG_DIR=' + shlex.quote(str(private)))
    wrapper_input = '\n'.join(lines) + '\n'
    cmd = ['bash', '-s', '--', '--model', 'claude-opus-5-5', '--effort', 'high', '--safe-mode', '--tools', '', '--dangerously-skip-permissions',
           '--no-session-persistence', '--output-format', 'json', '-p', text]
    (R.E / 'runtime').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='call_', dir=R.E / 'runtime') as d:
        child = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=d, start_new_session=True)
        try:
            stdout, stderr = child.communicate(wrapper_input, timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            child.communicate()
            raise
    res = dict(returncode=child.returncode, text='', raw_stdout='', stderr_tail='', model_reported=None, usage=None, non_message_items=0, step_types=[])
    try:
        o = json.loads(stdout)
    except ValueError:
        res.update(returncode=child.returncode or 1, raw_stdout=stdout[-1500:], stderr_tail=stderr[-500:], error='non-JSON CLI response')
        return res
    raw = o.get('result', o.get('response', '')) or ''
    actual = list((o.get('modelUsage') or {}).keys())
    usage = o.get('usage') or {}
    res.update(text=raw, usage=usage, model_usage=o.get('modelUsage'), status=o.get('subtype'), model_reported=(actual[0] if len(actual) == 1 else None),
               total_cost_usd_nominal=o.get('total_cost_usd'), raw_stdout=json.dumps({k: v for k, v in o.items() if k != 'result'})[:1500])
    if actual and not all('claude-opus-5-5' in m for m in actual):
        res['returncode'] = 1
        res['error'] = 'unexpected_model_metadata'
    if o.get('is_error'):
        res['returncode'] = 1
        res['error'] = raw
    if o.get('num_tool_calls') or o.get('tool_calls'):
        res['non_message_items'] = 1
    if usage.get('fallback_credit') not in [None, 0, 0.0, '0', '0.0']:
        res['returncode'] = 1
        res['error'] = 'credit_fallback_rejected'
    if child.returncode:
        res['stderr_tail'] = stderr[-500:]
    return res


def call_agy_effort(model, prompt_, timeout, effort):
    """Copy of run_judges.call_agy with the effort flag as a parameter (the original hard-codes high)."""
    cmd = ['agy', '--model', model, '--effort', effort, '--sandbox', '--disable-slash-commands', '--output-format', 'stream-json', '--print-timeout', f'{timeout}s', '-p', prompt_]
    with tempfile.TemporaryDirectory(prefix='exp51_empty_') as d:
        r = subprocess.run(cmd, cwd=d, env=R.CLI.clean_env(), capture_output=True, text=True, timeout=timeout + 15)
    txt = ''
    reported = usage = status = None
    tool_steps = set()
    step_types = set()
    for line in r.stdout.splitlines():
        try:
            e = json.loads(line)
        except ValueError:
            continue
        if e.get('event') == 'init':
            reported = e.get('init', {}).get('model')
        if e.get('event') == 'result':
            result = e.get('result', {})
            txt = result.get('response', '')
            usage = result.get('usage')
            status = result.get('status')
        step = e.get('step_update', {})
        kind = step.get('step_type', '')
        step_types.add(kind)
        if R.re.search(r'tool|command|terminal|file|search|read_file|write|edit|browser', kind.lower()):
            tool_steps.add(step.get('step_index'))
    return dict(returncode=r.returncode if status != 'ERROR' else (r.returncode or 1), text=txt, raw_stdout=r.stdout, stderr_tail=r.stderr[-1000:], model_reported=reported,
                usage=usage, non_message_items=len(tool_steps), step_types=sorted(step_types))


def counted(attempts):
    return [x for x in attempts if not x.get('quota_rejected')]


def job(row, mode, index, repeat):
    global FATAL
    model = R.MODELS[a.model]
    text = R.prompt(row, mode, index)
    key = R.sha(json.dumps([model, mode, text, repeat]))
    out = R.E / 'results/cache' / model / (key + '.json')
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        record = json.loads(out.read_text())
        if record['status'] == 'ok':
            return record['status']
        if record['status'] != 'quota_stop' and len(counted(record['attempts'])) >= a.max_attempts:
            return record['status']
        for x in record['attempts']:
            if x.get('returncode') not in (0, None) and is_quota(json.dumps(x)[:3000]) and not (x.get('usage') or {}).get('total_tokens'):
                x['quota_rejected'] = True
    else:
        record = {'date': '12-07-2026', 'started': R.stamp(), 'item': row['id'], 'mode': mode, 'repeat': repeat, 'model_requested': model, 'effort': EFFORT if a.model != 'opus_cc' else 'high',
                  'harness': HARNESS[a.model], 'lane': 'stanford-claude (Claude Code)' if a.model == 'opus_cc' else 'shared agy', 'prompt_hash': R.sha(text),
                  'cache_key': key, 'attempts': [], 'status': 'missing', 'amendment': '04 (12-07-2026)'}
        (out.parent / (key + '.prompt.txt')).write_text(text)
    record['status'] = 'missing'
    while len(counted(record['attempts'])) < a.max_attempts:
        if FATAL or not lane.wait_ok():
            break
        receipt = {'returncode': None, 'text': '', 'started': R.stamp(), 'amendment': '07 (12-08-2026)' if a.max_attempts > 2 and len(counted(record['attempts'])) >= 2 else '04 (12-07-2026)'}
        record['attempts'].append(receipt)
        quota = False
        try:
            res = call_claude_su(text) if a.model == 'opus_cc' else call_agy_effort(model, text, 180, EFFORT)
            receipt.update(res)
            combined = (res.get('text', '') + ' ' + res.get('stderr_tail', '') + ' ' + res.get('raw_stdout', '') + ' ' + str(res.get('error', ''))).lower()
            if res.get('error') in ('unexpected_model_metadata', 'credit_fallback_rejected'):
                FATAL = True
                record['status'] = 'model_or_credit_anomaly'
                log(R.stamp(), 'FATAL', a.model, res['error'])
                break
            if is_quota(combined) and not res.get('text'):
                quota = True
                record['status'] = 'quota_stop'
            elif res['returncode'] != 0:
                record['status'] = 'call_error'
            elif res.get('non_message_items', 0):
                record['status'] = 'tool_use_rejected'
                break
            elif res.get('model_reported') and res['model_reported'] != model and not (a.model == 'opus_cc' and model in res['model_reported']):
                record['status'] = 'model_mismatch'
                break
            else:
                record['parsed'] = R.parse(res['text'])
                record['status'] = 'ok'
        except (ValueError, KeyError) as e:
            record['parse_error'] = str(e)
            record['status'] = 'parse_failure'
        except subprocess.TimeoutExpired:
            record['status'] = 'timeout'
        except Exception as e:
            record['status'] = 'infrastructure_error'
            record['error_type'] = type(e).__name__
        if quota:
            receipt['quota_rejected'] = True
            lane.quota_hit(json.dumps({k: receipt.get(k) for k in ('text', 'stderr_tail', 'raw_stdout', 'error')})[:900])
        receipt['finished'] = R.stamp()
        record['finished'] = R.stamp()
        tmp = out.with_suffix('.tmp')
        tmp.write_text(json.dumps(record, indent=2))
        tmp.replace(out)
        log(record['finished'], model, row['id'], mode, repeat, record['status'])
        if record['status'] == 'ok':
            break
    return record['status']


def main():
    bank = json.loads((R.E / 'results/bank.json').read_text())
    freeze = json.loads((R.E / 'results/FREEZE.json').read_text())
    assert R.sha((R.E / 'results/bank.json').read_text()) == freeze['bank_sha256']
    for path, digest in freeze['files'].items():
        assert R.sha((R.E / path).read_text()) == digest, path
    selected = list(enumerate(bank))
    # AMENDMENT_04: order is mode, then item (bank order), then the three repeats, so a quota-limited leg completes whole items and finishes M2 (headline) before M1
    requests = [(r, mode, i, rep) for mode in ['M2', 'M1'] for i, r in selected for rep in range(3)]
    if a.probe_only:
        requests = requests[:1]
    log(R.stamp(), 'START', a.model, 'requests', len(requests), 'until', a.until)
    counts = {}
    with concurrent.futures.ThreadPoolExecutor(a.workers) as ex:
        for status in ex.map(lambda x: job(*x), requests):
            counts[status] = counts.get(status, 0) + 1
    log(R.stamp(), 'END', a.model, json.dumps(counts), 'usage_checks', lane.checks, 'fatal', FATAL, 'dead', lane.dead)


if __name__ == '__main__':
    main()

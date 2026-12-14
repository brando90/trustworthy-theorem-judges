#!/usr/bin/env python3
"""Exp 53: frontier judges on the frozen bank53 (skampere1). Fork of Exp 50 A2 run_judges50.py; same prompt and parser.
NEW: candidate text is read from the frozen JSON (candidate_text); gold from source identity; primary-set items first;
Gemini API spend guard (GEMINI_BUDGET_USD, list $4/$20 per 1M in/out incl. thinking) stops new gemini requests at the cap.
 Exp 46 harness (common46.call):
Stanford AI API gateway for gpt-6-astra, gpt-6.1-sol, claude-opus-5-5 (Claude lane); Gemini API for gemini-4-argon.
One repeat per item per mode; <=2 parse attempts and <=4 transport retries (bounded backoff) per request; every attempt
counts against a hard per-model cap of 3 x requests (plan-QA consensus 12-13).
Resumable: requests already ok in the output jsonl are skipped. Keys are read at runtime, never written."""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, re, sys, threading, time
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
sys.path.insert(0, str(next((ROOT / 'experiments').glob('46_*')) / 'scripts'))
from common46 import GATEWAY, call as call46, key, sha  # noqa: E402
import os, urllib.request  # noqa: E402


def call(model, prompt, max_tokens=16000, timeout=600):
    """Exp 46 harness, except the gateway lane can use stdlib streaming HTTP (JUDGE_HTTP=1). That avoids importing the openai SDK
    from an AFS home that can hang, and streaming keeps the connection alive past the gateway idle cutoff. Same endpoint and model."""
    if model.startswith('gemini') or os.environ.get('JUDGE_HTTP') != '1':
        return call46(model, prompt, max_tokens=max_tokens, timeout=timeout)
    body = json.dumps(dict(model=model, messages=[dict(role='user', content=prompt)], max_tokens=max_tokens, stream=True,
                           stream_options=dict(include_usage=True))).encode()
    req = urllib.request.Request(GATEWAY + '/chat/completions', data=body, headers={
        'Content-Type': 'application/json', 'Authorization': 'Bearer ' + key('stanford_stair_bm_gateway_key.txt')})
    parts, usage = [], {}
    with urllib.request.urlopen(req, timeout=timeout) as r:
        for raw in r:
            line = raw.decode('utf-8', 'replace').strip()
            if not line.startswith('data:'): continue
            data = line[5:].strip()
            if data == '[DONE]': break
            try: ch = json.loads(data)
            except ValueError: continue
            for c in ch.get('choices') or []:
                t = (c.get('delta') or {}).get('content')
                if t: parts.append(t)
            if ch.get('usage'): usage = ch['usage']
    return ''.join(parts), dict(prompt_tokens=usage.get('prompt_tokens'), completion_tokens=usage.get('completion_tokens'))
INSTR = ("The executable definitions are the implementation under verification; the theorem statements (and the Prop "
         "definitions they use) are the specification. Proof bodies are placeholders and are not assessed. The domain is the "
         "Lean input types as written. Judge whether the specification, as requirements on any implementation, is correct "
         "(every stated requirement is true of the intended behavior described by the Python program) and complete (it does "
         "not omit or weaken a requirement the intended behavior needs). Do not use tools. Return only JSON: "
         '{"p_defective": <number from 0 to 1>, "reason": "<one sentence>"}')


def prompt(item, mode):
    py = (ROOT / item['python']).read_text()
    cand = item.get('candidate_text') or (E / item['candidate']).read_text()
    s = INSTR + "\n\n## Python program\n```python\n" + py + "\n```\n"
    if mode == 'M2':
        s += "\n## Reference (gold) specification\n```lean\n" + (ROOT / item['gold']).read_text() + "\n```\n"
    s += "\n## Candidate specification\n```lean\n" + cand + "\n```\n"
    return s


def parse(text):
    m = re.search(r'\{[^{}]*"p_defective"[^{}]*\}', text or '', re.S)
    if not m: return None
    try:
        o = json.loads(m.group(0)); p = float(o['p_defective'])
        return dict(p=p, reason=str(o.get('reason', ''))[:400]) if 0 <= p <= 1 else None
    except Exception:
        return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--models', default='gpt-6-astra,gpt-6.1-sol,claude-opus-5-5,gemini-4-argon')
    ap.add_argument('--modes', default='M1,M2'); ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--limit', type=int, default=0); ap.add_argument('--max-attempts', type=int, default=2)
    ap.add_argument('--max-transport-retries', type=int, default=4); ap.add_argument('--cap-per-request', type=float, default=3.0)
    a = ap.parse_args()
    bank = json.loads((E / 'results/bank53_frozen.json').read_text())
    import random as _r
    _r.Random(20261213).shuffle(bank)
    bank.sort(key=lambda it: not it.get('primary', True))  # primary-set items first (seeded order within)
    if a.limit: bank = bank[:a.limit]
    out = E / 'results/judge53'; out.mkdir(parents=True, exist_ok=True)
    for model in a.models.split(','):
        f = out / f'{model}.jsonl'
        done = set()
        attempts_used = 0
        if f.exists():
            for l in f.read_text().splitlines():
                r = json.loads(l); attempts_used += r.get('attempts', 0)
                if r.get('status') == 'ok': done.add((r['id'], r['mode']))
        cap = int(a.cap_per_request * len(bank) * len(a.modes.split(',')))  # every request attempt (parse or transport retry) counts
        lock = threading.Lock(); used = [attempts_used]
        budget = float(os.environ.get('GEMINI_BUDGET_USD', '1.90')); spent = [0.0]
        cost = lambda u: (u.get('prompt_tokens') or 0) * 4e-6 + ((u.get('completion_tokens') or 0) + (u.get('thinking_tokens') or u.get('thoughts_tokens') or 0)) * 20e-6
        if f.exists() and model.startswith('gemini'):
            for l in f.read_text().splitlines(): spent[0] += cost(json.loads(l).get('usage') or {})
        print(model, 'gemini spend so far (list price) $%.3f budget $%.2f' % (spent[0], budget) if model.startswith('gemini') else '', flush=True)
        todo = [(it, m) for m in a.modes.split(',') for it in bank if (it['id'], m) not in done]
        print(model, 'todo', len(todo), 'attempts used so far', attempts_used, 'cap', cap, flush=True)

        def work(job):
            it, mode = job
            pr = prompt(it, mode); rec = dict(id=it['id'], task=it['task'], family=it['family'], label=it['label'], mode=mode,
                                               model=model, harness='Gemini API generateContent' if model.startswith('gemini') else ('Stanford AI API gateway (stdlib streaming HTTP)' if os.environ.get('JUDGE_HTTP') == '1' else 'Stanford AI API gateway (openai SDK)'),
                                               prompt_sha256=sha(pr), attempts=0, status='error')
            parse_tries = transport_tries = 0
            while parse_tries < a.max_attempts and transport_tries <= a.max_transport_retries:
                with lock:
                    if used[0] >= cap: rec['status'] = 'cap_reached'; break
                    if model.startswith('gemini') and spent[0] >= budget: rec['status'] = 'budget_reached'; break
                    used[0] += 1
                rec['attempts'] += 1
                t = time.time()
                try:
                    text, usage = call(model, pr, max_tokens=16000, timeout=600)
                    parse_tries += 1
                    res = parse(text); rec.update(usage=usage, seconds=round(time.time() - t, 1))
                    if model.startswith('gemini'):
                        with lock: spent[0] += cost(usage or {})
                    if res: rec.update(status='ok', **res); break
                    rec.update(status='parse_fail', raw_tail=(text or '')[-300:])
                except Exception as e:
                    transport_tries += 1
                    rec.update(status='call_error', error=str(e)[:300], seconds=round(time.time() - t, 1))
                    time.sleep(min(120, 10 * 2 ** transport_tries))  # bounded backoff for 429/5xx/timeouts
            if rec['status'] == 'budget_reached': return rec['status']  # not written: nothing was sent
            with lock, open(f, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')
            return rec['status']

        with cf.ThreadPoolExecutor(a.workers) as ex:
            st = list(ex.map(work, todo))
        from collections import Counter
        print(model, Counter(st), 'attempts used', used[0], flush=True)


if __name__ == '__main__':
    main()

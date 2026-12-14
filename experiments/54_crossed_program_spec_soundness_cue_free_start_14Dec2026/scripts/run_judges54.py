#!/usr/bin/env python3
"""Exp 54 judges (skampere1): one blinded call per cell of the frozen crossed bank (results/bank54_frozen.json, primary
set first). Harness: Exp 53 run_judges53.call (Stanford AI API gateway, stdlib streaming HTTP; keys read at runtime,
never written). Resumable: ok requests in results/judge54/<model>.jsonl are skipped. Cells are shuffled (seed 20261214)
so no two cells of one task are sent back to back. <=2 parse attempts, <=4 transport retries per request."""
from __future__ import annotations
import argparse, concurrent.futures as cf, json, os, random, sys, threading, time
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
os.environ.setdefault('JUDGE_HTTP', '1')
sys.path.insert(0, str(next((ROOT / 'experiments').glob('53_confirmatory*')) / 'scripts'))
from run_judges53 import call, parse, sha  # noqa: E402
FENCE = chr(96) * 3
INSTR54 = ("Below is a Lean 4 program (the executable definitions) and a specification for it (theorem statements; proof "
           "bodies are the placeholder 'sorry' and are not assessed). Judge whether the specification is SOUND for THIS "
           "program exactly as written: every stated theorem must be true of this program. The program itself is the "
           "reference; do not judge it against what its name suggests, and do not assess completeness. Do not use tools. "
           'Return only JSON: {"p_defective": <probability from 0 to 1 that at least one stated theorem is false for this '
           'program>, "reason": "<one sentence>"}')


def prompt(it):
    return (INSTR54 + "\n\n## Program\n" + FENCE + "lean\n" + it['program_text'] + "\n" + FENCE + "\n\n## Specification\n" + FENCE + "lean\n"
            + it['spec_text'] + "\n" + FENCE + "\n")


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--model', required=True); ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--workers', type=int, default=6); ap.add_argument('--set', default='all')
    a = ap.parse_args()
    raw = (E / 'results/bank54_frozen.json').read_bytes(); bank = json.loads(raw)
    gfile = E / 'results/gate54_primary.json'  # Amendment 01: the runner refuses unless the gate passed on THIS bank
    g = json.loads(gfile.read_text()) if gfile.exists() else {}
    if not g.get('gate_pass') or g.get('bank_sha256') != __import__('hashlib').sha256(raw).hexdigest():
        sys.exit('gate not passed for this frozen bank; no judge call')
    items = [i for i in bank if a.set == 'all' or i['set'] == a.set]
    rng = random.Random(20261214); rng.shuffle(items)
    items.sort(key=lambda i: i['set'] != 'primary')
    out = E / 'results/judge54' / f'{a.model}.jsonl'; out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        for l in out.read_text().splitlines():
            r = json.loads(l)
            if r.get('status') == 'ok': done.add((r['id'], r['prompt_sha256']))
    todo = [i for i in items if (i['id'], sha(prompt(i))) not in done]
    if a.limit: todo = todo[:a.limit]
    lock = threading.Lock(); cap = 3 * len(items); used = [0]
    def work(it):
        pr = prompt(it); t0 = time.time(); att = 0; parse_att = 0; res = None; usage = {}; text = ''
        for tr in range(6):
            with lock:
                if used[0] >= cap: break
                used[0] += 1
            att += 1
            try:
                text, usage = call(a.model, pr)
            except Exception:
                text = ''; time.sleep(min(60, 5 * 2 ** tr)); continue
            parse_att += 1
            res = parse(text)
            if res is not None or parse_att >= 2: break
        rec = dict(id=it['id'], task=it['task'], label=it['label'], set=it['set'], mode='M1L', model=a.model,
                   harness='Stanford AI API gateway (stdlib streaming HTTP)', prompt_sha256=sha(pr), attempts=att,
                   status='ok' if res else 'fail', usage=usage, seconds=round(time.time() - t0, 1),
                   p=res['p'] if res else None, reason=res['reason'] if res else (text or '')[:200])
        with lock:
            with open(out, 'a') as f: f.write(json.dumps(rec) + '\n')
        return rec['status']
    with cf.ThreadPoolExecutor(a.workers) as ex:
        st = list(ex.map(work, todo))
    print(a.model, 'done', st.count('ok'), 'fail', st.count('fail'), 'attempts_used', used[0])


if __name__ == '__main__':
    main()

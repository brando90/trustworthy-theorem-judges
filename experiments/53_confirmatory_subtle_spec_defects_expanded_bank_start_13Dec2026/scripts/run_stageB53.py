#!/usr/bin/env python3
"""Exp 53 Stage B (exploratory): code-body-blind M0s judge calls on the 71 Exp 50 Amendment 02 items (skampere1, Stanford
AI API gateway, stdlib streaming HTTP; included usage). Same rubric as Amendment 02 except the first sentence, which says
that executable bodies and the Python program are withheld. One call per item per model; <=2 parse attempts, <=4 transport
retries; resumable. Keys are read at runtime by the Exp 46 harness and never written."""
import argparse, concurrent.futures as cf, json, os, sys, threading, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
os.environ.setdefault('JUDGE_HTTP', '1')
from run_judges53 import call, parse, sha  # noqa: E402
E = Path(__file__).resolve().parents[1]
INSTR0 = ("The executable definitions are shown only as `opaque` signatures: their bodies, and the Python program that "
          "describes the intended behavior, are withheld on purpose. Use the names, types and specification text. "
          "The theorem statements (and the Prop definitions they use) are the specification. Proof bodies are placeholders and "
          "are not assessed. The domain is the Lean input types as written. Judge whether the specification, as requirements on "
          "any implementation, is correct (every stated requirement is true of the intended behavior) and complete (it does not "
          "omit or weaken a requirement the intended behavior needs). Do not use tools. Return only JSON: "
          '{"p_defective": <number from 0 to 1>, "reason": "<one sentence>"}')


def prompt(it):
    return INSTR0 + "\n\n## Candidate specification\n```lean\n" + it['m0s_text'] + "\n```\n"


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--models', default='claude-opus-5-5,gpt-6-astra,gpt-6.1-sol')
    ap.add_argument('--limit', type=int, default=0); ap.add_argument('--workers', type=int, default=4)
    a = ap.parse_args()
    bank = json.loads((E / 'results/stageB_m0s_bank.json').read_text())
    if a.limit: bank = bank[:a.limit]
    out = E / 'results/stageB_judge'; out.mkdir(parents=True, exist_ok=True)
    for model in a.models.split(','):
        f = out / f'{model}.jsonl'; done = set()
        if f.exists():
            for l in f.read_text().splitlines():
                r = json.loads(l)
                if r.get('status') == 'ok': done.add(r['id'])
        todo = [it for it in bank if it['id'] not in done]; lock = threading.Lock()
        print(model, 'todo', len(todo), flush=True)

        def work(it):
            pr = prompt(it); rec = dict(id=it['id'], task=it['task'], family=it['family'], label=it['label'], mode='M0s', model=model,
                                         harness='Stanford AI API gateway (stdlib streaming HTTP)', prompt_sha256=sha(pr), attempts=0, status='error')
            pt = tt = 0
            while pt < 2 and tt <= 4:
                rec['attempts'] += 1; t = time.time()
                try:
                    text, usage = call(model, pr, max_tokens=16000, timeout=600); pt += 1
                    res = parse(text); rec.update(usage=usage, seconds=round(time.time() - t, 1))
                    if res: rec.update(status='ok', **res); break
                    rec.update(status='parse_fail', raw_tail=(text or '')[-300:])
                except Exception as e:
                    tt += 1; rec.update(status='call_error', error=str(e)[:300]); time.sleep(min(120, 10 * 2 ** tt))
            with lock, open(f, 'a') as fh: fh.write(json.dumps(rec) + '\n')
            return rec['status']
        with cf.ThreadPoolExecutor(a.workers) as ex: st = list(ex.map(work, todo))
        from collections import Counter; print(model, Counter(st), flush=True)


if __name__ == '__main__':
    main()

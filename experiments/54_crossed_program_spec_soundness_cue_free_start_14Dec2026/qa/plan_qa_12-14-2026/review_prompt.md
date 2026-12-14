Hey, Brando here. Plan review for my bot's overnight Exp 54 on brando90/trustworthy-theorem-judges (main, commit bc5eb3d), BEFORE the bank is frozen and before any judge call. Be a tough top-venue reviewer; keep it under 900 words so it finishes.

Context: Exp 51, Exp 50 Amendment 02 and Exp 53 all used single-site spec-defect families (weakened / over-strong / dropped) with an edit-matched control, and program-free parsers solve them within task (Exp 53: W 1.000, O 1.000, D 0.983). So none of that can show a judge checks a spec AGAINST ITS PROGRAM. Both of you (Cursor grok-4.7-high and agy gemini-4-carbon) asked last round for a crossed 2x2 with: (1) spec edit not echoing the program edit + aligner gate <= 0.65, (2) no revealing docstrings/tests, (3) all four within-task edges, one blinded call per cell, (4) kernel-proved controls, (5) soundness only.

What the bot built (PREREG + scripts below): two single-site Lean mutants P_A, P_B of the same canonical program (neither is the original), specs S_A/S_B = shared example obligations + one discriminating example obligation whose value is computed by running each mutant (and neither value equals the canonical value; equal repr length). Cells (A,S_A),(B,S_B) controls; (A,S_B),(B,S_A) defects. Program shown = Lean executable defs only (no Python, no comments). Labels by Lean decide/rfl (tier 1) or native_decide (tier 2). Gate before any judge: >= 30 tier-1 tasks; spec-only/program-only and 5 aligners crossed win in [0.35, 0.65]. Primary judge claude-opus-5-5 (Stanford gateway); secondary gpt-6-astra, gpt-6.1-sol. No Gemini API (budget).

Tell me, concretely:
(1) Is this design actually cue-free for a judge that does NOT execute/reason about the program? Name any two-text shortcut (program x spec) that would still beat 0.65 — e.g. mutation-direction x value-direction, literal echo, "spec value looks like the program constant", the shared obligations leaking which program is which — and whether the gate rows catch it. Suggest additional aligner rows if needed.
(2) Is the claim honest and still worth having? It reduces to "does the judge notice a concrete input/output obligation that is false for this program" — basically mental execution on one example. Is that a meaningful soundness test for a formal-spec judge, and how should I word it in the paper so I don't overclaim?
(3) Label validity: any way a "control" is actually false or a "defect" actually true (e.g. Pre violated at the discriminating input, native_decide trust, repr not round-tripping as a Lean term, Int/Nat coercions, String/Char escapes)?
(4) Stats/decision rule: is the CONFIRMED / REFUTED / INCONCLUSIVE rule sensible (crossed win LB > 0.5 AND paired judge - best aligner LB > 0 AND dRPS UB < 0; REFUTED if win UB <= 0.60)? Is the constant 0.5 the right proper-score baseline? Anything about the aligner LOTO logistic that leaks?
(5) Bugs in the scripts that would change labels, the gate, or the numbers.
End with GO / GO-WITH-FIXES / NO-GO and up to 6 one-line must-fixes in priority order.

=== PREREG.md ===
# Exp 54 PREREG: cue-free crossed 2×2 (program × spec) test of program–spec soundness judgment

Written 12-14-2026 01:00 PT, **before** the bank is built and before any judge call. Owner: Trustworthy AI Judges For VB (AGI) Grok Bot (claimed in agent-sync, `assistants/experiment-claims.md`).

## Why

Exp 51, Exp 50 Amendment 02 and Exp 53 used single-site defect families (W/O/D) paired with an edited control. Program-free parsers solve them within task (Exp 53 frozen bank: W 1.000, O 1.000, D 0.983). So matched-pair "detection" there cannot show that a judge checks a spec **against its program**. Both Exp 53 plan reviewers named the crossed design as the next step (`../53_*/DESIGN_V2.md`), with these must-fixes:
1. the spec edit must not echo the program edit (no shared mutated token), with an aligner gate ≤ 0.65;
2. no task-revealing docstrings or tests in what the judge sees;
3. use all four within-task edges, one blinded call per cell;
4. every control proved in the kernel;
5. soundness only, completeness descriptive.

## Claim tested (narrow)

**Program–spec soundness on concrete obligations:** given a Lean program and a Lean specification, does the judge notice when the specification states something false about *this* program? Completeness is not tested.

## Design

For each task (Exp 53 source list, easy/humaneval/realcode; 9 tasks that are topic duplicates of cs_set excluded up front; see `scripts/gen54.py` `EXCLUDE`):
- **Programs.** P_A and P_B are two **single-site mutants of the same canonical program** C. Operators: integer literal ±1, comparison flips (< ↔ ≤, > ↔ ≥), && ↔ ||, + ↔ −, * → +, == ↔ !=, char literal +1. Neither program is the original, so "which one looks right" carries no signal. Same-site pairs (e.g. k+1 vs k−1) are preferred, otherwise different sites. The program shown is the Lean executable definitions only, with comments, docstrings, `#eval`s and examples stripped. No Python is shown, because the Python cannot be mutated consistently; this is a deviation from the Exp 50 M1 mode.
- **Specs.** S_X = gold `Pre` (if any) plus 3–4 obligations `theorem obligation_k : f args = v := by sorry` on gold example inputs:
  - ≥ 2 shared obligations where A and B agree, so they are identical in S_A and S_B;
  - one discriminating obligation at input a, where A(a) ≠ B(a);
  - neither A(a) nor B(a) equals the canonical C(a), so neither spec states the "natural" value;
  - repr(A(a)) and repr(B(a)) have equal length;
  - same order and same position in S_A and S_B. S_A and S_B differ only in the one value token, and that value is computed, not copied from the program edit.
- **Cells:** (P_A,S_A) and (P_B,S_B) are controls; (P_A,S_B) and (P_B,S_A) are defects. **Every program text and every spec text appears once as a defect and once as a control**, so any feature of the program alone or of the spec alone has crossed win exactly 0.5 by construction.
- **Labels (Lean, CPU, skampere1, Lean 4.22 + Mathlib cache):**
  - a control needs every obligation proved on its program;
  - a defect needs the negation of the discriminating obligation proved on its program, plus the shared obligations proved;
  - tactics are tried in order: tier 1 = kernel `decide` or `rfl`; tier 2 = `native_decide`.
  - **Primary set** = tasks whose four cells are all verified at tier 1. Tasks with any tier-2 cell are a sensitivity set.

## Cue gate (must pass on the frozen, verified primary set BEFORE any judge call)

The crossed win of a scorer s on a task is the **unweighted mean of the four within-task edges**: same program A (s(A,S_B) > s(A,S_A)), same program B, same spec S_A (s(B,S_A) > s(A,S_A)), and same spec S_B; ties count ½. It is aggregated as the task-weighted mean.

| ID | baseline (no model) | pass rule |
|---|---|---|
| G1 | primary tasks with all 4 cells tier-1 verified | ≥ 30 |
| G2 | spec-only and program-only scorers: length, token count, value magnitude, mutation operator, LOTO token-bag logistic | crossed win ∈ [0.35, 0.65] (0.5 expected by construction; checks the code) |
| G3a | aligner, literal overlap: number of spec literal tokens (numbers, chars, strings) present in the program, with ±1 and < / ≤ normalisation | ∈ [0.35, 0.65] |
| G3b | aligner, token Jaccard between spec and program | ∈ [0.35, 0.65] |
| G3c | aligner, numeric proximity: min \|v − k\| between the discriminating value and any program integer literal | ∈ [0.35, 0.65] |
| G3d | aligner, LOTO logistic regression on G3a–c plus their products with spec/program features | ∈ [0.35, 0.65] |
| G3e | aligner, mutation-direction: sign(program literal sum − task-free reference 0) × sign(discriminating value) | ∈ [0.35, 0.65] |

- **If any gate row fails:** one redesign is allowed (selection rules only, e.g. drop the offending operator class or require different-site pairs). The redesign is recorded as an amendment, re-frozen and re-gated.
- **If it fails again: STOP.** No judge call; the gate failure is the finding.

## Judges and harness

- Mode **M1L**: Lean program + spec, no gold, no Python. One call per cell. Cell order is shuffled (seed 20261214) and each call is independent, so the judge never sees two cells of one task together.
- **Primary:** `claude-opus-5-5` via the Stanford AI API gateway (stdlib streaming HTTP, included usage).
- **Secondary:** `gpt-6-astra` and `gpt-6.1-sol` via the same gateway.
- **No Gemini API** (Argon) unless total Gemini spend stays ≤ $2; $1.53 has already been spent, and 4N Argon calls would exceed it, so Argon is not run.
- Fallback if a gateway model is blocked: Claude Code / Codex CLI / agy / open-weight on SNAP. The substitution is logged and that model becomes secondary.
- Prompt: `scripts/run_judges54.py` `INSTR54` (frozen with this PREREG). Output JSON `{"p_defective": p, "reason": ...}`. ≤ 2 parse attempts and ≤ 4 transport retries.

## Analysis (frozen in `scripts/analyze54.py` before any call)

Reported in this order:
1. **ΔRPS** (binary RPS = Brier) and **ΔCE** (clip [0.01, 0.99]) vs the constant 0.5 (the leave-one-task-out base rate is exactly 0.5 by design), and vs the G3d aligner's LOTO probabilities. TVD does not apply to binary labels.
2. **Crossed win** (primary metric), by edge type (same-program / same-spec), and the paired (judge − best aligner) crossed win.
3. AUROC; Spearman and Pearson (point-biserial) of p with the label.

- **Bootstrap:** paired task-cluster, B = 10,000, seed 20261214, 95% percentile intervals.

### Decision rule (primary model claude-opus-5-5, primary set)

- **CONFIRMED:** crossed win CI lower bound > 0.5, **and** paired (judge − best gate aligner) crossed win CI lower bound > 0, **and** ΔRPS vs constant CI upper bound < 0.
- **REFUTED:** crossed win CI upper bound ≤ 0.60, i.e. at most a weak agreement check.
- **INCONCLUSIVE:** otherwise.

Secondary models get the same labels, descriptively. Nothing here tests completeness or a gold-free deployment setting with Python.

## Rules

- SNAP CPU only (skampere1/2/3), else Brando's Mac; no Sherlock, FarmShare, Cursor cloud or Llama 4.
- Keys are read at runtime and never written.
- Commit to main under this folder.
- Plan QA: Cursor CLI `grok-4.7-high` + agy `gemini-4-carbon` high. Go with the consensus.


=== scripts/gen54.py ===
#!/usr/bin/env python3
"""Exp 54 (12-14-2026): crossed 2x2 (program x spec) bank generator + Lean labeler. CPU only (skampere1). No model call.

For each VeriBench task (Exp 53 source list, easy/humaneval/realcode):
  1. program = the executable Lean definitions of the implementation section (comments/docstrings/examples stripped;
     the *Imp twin section and everything from 'def Pre' on are not part of the program).
  2. single-site mutants: integer literal k -> k+1 / k-1, comparison flips (< <-> <=, > <-> >=), && <-> ||.
  3. 'eval': compile the canonical program C and every mutant (one file each, import Mathlib, timeout) and #eval the
     main function on every gold example input (example : f args = v).
  4. 'build': choose two mutants A, B and inputs: one discriminating input a with A(a) != B(a), C(a) not in {A(a), B(a)}
     (neither spec states the canonical value), repr(A(a)) and repr(B(a)) of equal length; >= 2 shared inputs with
     A = B. Spec S_X = Pre (copied from gold if present) + example obligations (theorem ex_i : f a_i = X(a_i)), same
     order and same position for the discriminating obligation in S_A and S_B. Cells: (A,S_A) control, (B,S_B) control,
     (A,S_B) defect, (B,S_A) defect. Each program text and each spec text appears once as defect and once as control.
  5. 'label': every cell checked in Lean: controls must prove every obligation (kernel 'decide', else 'rfl'; else
     'native_decide' -> tier 2), defects must prove the negation of the discriminating obligation the same way.
Usage: gen54.py eval <task> | gen54.py build | gen54.py label <task>
"""
from __future__ import annotations
import hashlib, itertools, json, os, random, re, subprocess, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E53 = next((ROOT / 'experiments').glob('53_confirmatory*'))
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
CACHE = Path(os.environ.get('LEAN_CACHE', '/lfs/skampere1/0/brando9/vb90_grading/lean_project/.lake'))
ENV = os.environ.copy()
ENV['LEAN_PATH'] = str(E51 / 'runtime') + ':' + ':'.join(str(p) for p in [CACHE / 'build/lib/lean', *sorted((CACHE / 'packages').glob('*/.lake/build/lib/lean'))])
LEAN = os.environ.get('LEAN_BIN', '/lfs/skampere1/0/brando9/.elan/bin/lean')
SEED = 20261214
WORK = E / 'work'
OUT = E / 'results'
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
# cs_set topic near-duplicates (Exp 53 results QA): excluded up front
EXCLUDE = {'easy__16_MyFactorial', 'easy__20_MySumDigits', 'easy__19_MyPower', 'humaneval__humaneval_15_string_sequence',
           'humaneval__humaneval_31_is_prime', 'humaneval__humaneval_35_max_element', 'easy__6_myMaxList',
           'realcode__21_shlex_quote', 'humaneval__humaneval_29_filter_by_prefix'}
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|abbrev|instance|structure|inductive|theorem|lemma|example|mutual|end|namespace|open|section|#eval|#check|set_option|variable|deriving|attribute)\b')


def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2; continue
        if depth and s.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if s.startswith('"', i):  # string literal
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
            out.append(s[i:j + 1]); i = j + 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        out.append(s[i]); i += 1
    return re.sub(r'\n\s*\n+', '\n\n', ''.join(out))


def decls(src):
    """top-level declarations (col-0 keyword starts a new one)"""
    blocks, cur = [], []
    for line in src.split('\n'):
        if line and not line[0].isspace() and DECL.match(line) and cur:
            blocks.append('\n'.join(cur).rstrip()); cur = []
        cur.append(line)
    if cur: blocks.append('\n'.join(cur).rstrip())
    return [b for b in blocks if b.strip()]


def program_of(task_meta):
    src = (E53 / task_meta['src']).read_text() if (E53 / task_meta['src']).exists() else Path(task_meta['src']).read_text()
    s = strip_comments(src)
    ns = re.search(r'^namespace\s+(\S+)', s, re.M)
    main, imps = task_meta['impl'][0], set(task_meta['impl'][1:])
    prog, examples, pre = [], [], None
    seen_example = False
    for b in decls(s):
        head = b.split('\n')[0]
        if head.startswith('example'):
            seen_example = True
            m = re.match(r'example\s*:\s*' + re.escape(main) + r'\s+(.+?)\s*=\s*(.+?)\s*:=\s*by\b', ' '.join(b.split()))
            if m and '¬' not in b: examples.append(dict(args=m.group(1).strip(), gold=m.group(2).strip()))
            continue
        if re.match(r'def\s+Pre\b', head): pre = pre or b; continue
        if seen_example or pre: continue
        if re.match(r'(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|abbrev|instance|structure|inductive|mutual)\b', head):
            name = re.match(r'.*?(?:def|abbrev|structure|inductive)\s+(\S+)', head)
            if name and name.group(1) in imps: continue
            if ': Prop' in b.split(':=')[0]: continue
            prog.append(b)
    return dict(ns=ns.group(1) if ns else None, main=main, prog='\n\n'.join(prog), examples=examples, pre=pre)


LIT = re.compile(r'(?<![\w.\u0080-\uffff])(\d+)(?![\w.])')
OPS = [(' < ', ' ≤ '), (' ≤ ', ' < '), (' <= ', ' < '), (' > ', ' ≥ '), (' ≥ ', ' > '), (' >= ', ' > '), (' && ', ' || '), (' || ', ' && '),
       (' + ', ' - '), (' - ', ' + '), (' * ', ' + '), (' == ', ' != '), (' != ', ' == ')]
CHR = re.compile(r"'(.)'")


def mutants(prog):
    out = []
    # do not mutate inside string literals or the signature line of a def
    lines = prog.split('\n')
    in_proof = False
    for k, l in enumerate(lines):
        masked = re.sub(r'"(?:\\.|[^"\\])*"', lambda m: ' ' * len(m.group(0)), l)
        if re.match(r'^\s*(termination_by|decreasing_by)\b', masked): in_proof = True; continue
        if re.match(r'^\S', masked): in_proof = False
        if in_proof: continue
        if re.match(r'^\S', masked):  # declaration head: only the body after ':='
            off = masked.find(':=')
            if off < 0: continue
            off += 2
        elif re.match(r'^\s*\|', masked):  # pattern-match line: only mutate right of =>
            off = masked.find('=>')
            if off < 0: continue
        else:
            off = 0
        if re.search(r'\bby\b', masked[off:]): masked = masked[:off] + masked[off:].split(' by ')[0]
        for m in LIT.finditer(masked):
            if m.start() < off: continue
            v = int(m.group(1))
            for nv, tag in ((v + 1, 'lit+1'), (v - 1, 'lit-1')):
                if nv < 0: continue
                out.append(dict(line=k, col=m.start(), op=tag, before=m.group(1), after=str(nv), text='\n'.join(lines[:k] + [l[:m.start()] + str(nv) + l[m.end():]] + lines[k + 1:])))
        for m in CHR.finditer(l):
            if m.start() < off: continue
            ch = m.group(1); nc = chr(ord(ch) + 1) if ch not in ("'", '\\') else None
            if nc and nc not in ("'", '\\'):
                out.append(dict(line=k, col=m.start(), op='char+1', before=ch, after=nc, text='\n'.join(lines[:k] + [l[:m.start()] + "'" + nc + "'" + l[m.end():]] + lines[k + 1:])))
        for a, b in OPS:
            for m in re.finditer(re.escape(a), masked):
                if m.start() < off: continue
                out.append(dict(line=k, col=m.start(), op=f'{a.strip()}->{b.strip()}', before=a.strip(), after=b.strip(), text='\n'.join(lines[:k] + [l[:m.start()] + b + l[m.end():]] + lines[k + 1:])))
    return out


def run_lean(path, timeout=240):
    try:
        p = subprocess.run([LEAN, str(path)], capture_output=True, text=True, env=ENV, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 'timeout', ''


def wrap(ns, body):
    return f'import Mathlib\nset_option maxRecDepth 4000\nset_option maxHeartbeats 400000\nnamespace {ns}\n\n{body}\n\nend {ns}\n'


def do_eval(task):
    meta = next(t for t in json.loads((E53 / 'results/source_tasks53.json').read_text()) if t['task'] == task)
    pg = program_of(meta)
    d = WORK / task; d.mkdir(parents=True, exist_ok=True)
    res = dict(task=task, ns=pg['ns'], main=pg['main'], n_examples=len(pg['examples']), variants=[])
    if not pg['ns'] or len(pg['examples']) < 3 or not pg['prog']:
        res['status'] = 'skip_parse'; (d / 'eval.json').write_text(json.dumps(res, indent=1)); return
    muts = mutants(pg['prog'])
    rng = random.Random(SEED + int(sha(task)[:6], 16)); rng.shuffle(muts)
    muts = muts[:int(os.environ.get('MAXMUT', '14'))]
    variants = [dict(id='C', op='canonical', text=pg['prog'])] + [dict(id=f'M{i}', **m) for i, m in enumerate(muts)]
    for v in variants:
        evals = '\n'.join(f'#eval IO.println ("@@{j}|" ++ toString (repr ({pg["main"]} {e["args"]})))' for j, e in enumerate(pg['examples']))
        f = d / f'{v["id"]}.lean'; f.write_text(wrap(pg['ns'], v['text'] + '\n\n' + evals))
        rc, out = run_lean(f, timeout=int(os.environ.get('EVAL_TIMEOUT', '180')))
        vals = {}
        for line in out.split('\n'):
            m = re.match(r'@@(\d+)\|(.*)$', line)
            if m: vals[int(m.group(1))] = m.group(2)
        v2 = {k: v[k] for k in v if k != 'text'}
        v2.update(rc=rc, ok=(rc == 0 and len(vals) == len(pg['examples'])), vals=vals, text_sha=sha(v['text']))
        res['variants'].append(v2)
        if v['id'] == 'C' and not v2['ok']:
            res['status'] = 'canonical_failed'; res['err'] = out[-800:]; break
    else:
        res['status'] = 'ok'
    res['program'] = pg; (d / 'eval.json').write_text(json.dumps(res, indent=1))


def lean_term(r):
    r = r.strip()
    return f'({r})' if r.startswith('-') else r


def do_build():
    tasks, items, log = [], [], []
    for f in sorted(WORK.glob('*/eval.json')):
        r = json.loads(f.read_text())
        if r.get('status') != 'ok': log.append((r['task'], r.get('status'))); continue
        pg = r['program']; ex = pg['examples']; C = r['variants'][0]['vals']
        ok = [v for v in r['variants'][1:] if v['ok'] and v['vals'] != C]
        rng = random.Random(SEED + int(sha(r['task'])[:6], 16))
        cands = []
        for A, B in itertools.combinations(ok, 2):
            if A['vals'] == B['vals']: continue
            disc = [j for j in map(str, range(len(ex))) if A['vals'][j] != B['vals'][j] and C[j] not in (A['vals'][j], B['vals'][j])
                    and len(A['vals'][j]) == len(B['vals'][j])]
            shared = [j for j in map(str, range(len(ex))) if A['vals'][j] == B['vals'][j]]
            if disc and len(shared) >= 2:
                same_site = (A['line'], A['col']) == (B['line'], B['col'])
                cands.append((0 if same_site else 1, A['id'], B['id'], disc, shared))
        if not cands: log.append((r['task'], 'no_pair')); continue
        cands.sort(key=lambda c: (c[0], c[1], c[2]))
        best = [c for c in cands if c[0] == cands[0][0]]
        _, aid, bid, disc, shared = rng.choice(best)
        A = next(v for v in r['variants'] if v['id'] == aid); B = next(v for v in r['variants'] if v['id'] == bid)
        j = rng.choice(disc); sh = rng.sample(shared, min(3, len(shared)))
        order = sh + [j]; rng.shuffle(order)
        texts = {}
        for v in (A, B):
            mtxt = (WORK / r['task'] / f'{v["id"]}.lean').read_text()
            texts[v['id']] = mtxt.split(f'namespace {pg["ns"]}\n\n', 1)[1].split('\n\n#eval', 1)[0].rstrip()
        def spec(v):
            lines = []
            if pg['pre']: lines.append(pg['pre'].strip())
            for k, o in enumerate(order):
                lines.append(f'theorem obligation_{k + 1} : {pg["main"]} {ex[int(o)]["args"]} = {lean_term(v["vals"][o])} := by sorry')
            return '\n\n'.join(lines)
        specs = {'S_' + A['id']: spec(A), 'S_' + B['id']: spec(B)}
        quad = []
        for pv in (A, B):
            for sv in (A, B):
                quad.append(dict(id=f'{r["task"]}__P{pv["id"]}_S{sv["id"]}', task=r['task'], program=pv['id'], spec='S_' + sv['id'],
                                 label=int(pv['id'] != sv['id']), program_text=texts[pv['id']], spec_text=specs['S_' + sv['id']],
                                 ns=pg['ns'], main=pg['main'], disc_obligation=order.index(j) + 1,
                                 disc_args=ex[int(j)]['args'], disc_val_prog=pv['vals'][j], disc_val_spec=sv['vals'][j],
                                 canonical_val=C[j], mut_prog=dict(op=pv['op'], before=pv.get('before'), after=pv.get('after')),
                                 same_site=(A['line'], A['col']) == (B['line'], B['col'])))
        items += quad; tasks.append(r['task'])
    OUT.mkdir(exist_ok=True)
    (OUT / 'bank54_proposals.json').write_text(json.dumps(items, indent=1))
    (OUT / 'build54_log.json').write_text(json.dumps(dict(tasks=tasks, skipped=log), indent=1))
    print('tasks', len(tasks), 'items', len(items), 'skipped', len(log))


def do_label(task):
    items = [i for i in json.loads((OUT / 'bank54_proposals.json').read_text()) if i['task'] == task]
    d = WORK / task; res = []
    for it in items:
        obls = re.findall(r'theorem (obligation_\d+) : (.+?) := by sorry', it['spec_text'])
        best_tier = 0; ok_all = True; detail = []
        for k, (nm, st) in enumerate(obls):
            want_true = not (it['label'] == 1 and k + 1 == it['disc_obligation'])
            goal = st if want_true else f'¬ ({st})'
            got = None
            for tier, tac in ((1, 'decide'), (1, 'rfl'), (2, 'native_decide')):
                if tac == 'rfl' and not want_true: continue
                f = d / f'lab_{it["program"]}_{it["spec"]}_{k}_{tac}.lean'
                f.write_text(wrap(it['ns'], it['program_text'] + f'\n\nexample : {goal} := by {tac}\n'))
                rc, out = run_lean(f, timeout=200)
                if rc == 0 and 'sorry' not in out and 'error' not in out: got = tier; break
            detail.append(dict(obligation=nm, want_true=want_true, tier=got))
            if got is None: ok_all = False
            else: best_tier = max(best_tier, got)
        res.append(dict(id=it['id'], label=it['label'], verified=ok_all, tier=best_tier if ok_all else None, detail=detail))
    (d / 'label.json').write_text(json.dumps(res, indent=1))


def do_freeze():
    items = json.loads((OUT / 'bank54_proposals.json').read_text()); lab = {}
    for f in WORK.glob('*/label.json'):
        for r in json.loads(f.read_text()): lab[r['id']] = r
    byt = {}
    for it in items: byt.setdefault(it['task'], []).append(it)
    frozen, stats = [], dict(primary=0, sensitivity=0, dropped=0)
    for t, cells in sorted(byt.items()):
        ls = [lab.get(c['id']) for c in cells]
        if len(cells) != 4 or any(l is None or not l['verified'] for l in ls): stats['dropped'] += 1; continue
        st = 'primary' if all(l['tier'] == 1 for l in ls) else 'sensitivity'
        stats[st] += 1
        for c, l in zip(cells, ls): frozen.append(dict(c, set=st, lean_tier=l['tier']))
    (OUT / 'bank54_frozen.json').write_text(json.dumps(frozen, indent=1) + '\n')
    (OUT / 'freeze54_stats.json').write_text(json.dumps(stats, indent=1) + '\n'); print(stats)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'freeze': do_freeze()
    if cmd == 'eval': do_eval(sys.argv[2])
    elif cmd == 'build': do_build()
    elif cmd == 'label': do_label(sys.argv[2])


=== scripts/analyze54.py ===
#!/usr/bin/env python3
"""Exp 54 analysis, frozen before any judge call. 'gate': cue gate on the frozen primary set (no model).
'judges': proper scores first (dRPS, dCE vs constant 0.5 and vs the G3d aligner), then crossed win (4 within-task
edges, unweighted, ties 1/2), edge types, paired judge - best aligner, AUROC, Spearman/Pearson.
Bootstrap: task-cluster, B=10,000, seed 20261214, 95% percentile."""
from __future__ import annotations
import json, re, sys, zlib
from pathlib import Path
import numpy as np
E = Path(__file__).resolve().parents[1]
B, SEED = 10000, 20261214
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|[^\sA-Za-z_0-9]")
NUM = re.compile(r'(?<![\w.])\d+(?![\w.])')


def lits(s):
    return set(NUM.findall(s)) | set(re.findall(r"'.'", s)) | set(re.findall(r'"(?:\\.|[^"\\])*"', s))


def norm_lits(s):
    out = set()
    for x in lits(s):
        out.add(x)
        if x.isdigit(): out |= {str(int(x) + 1), str(max(0, int(x) - 1))}
    return out


def numval(v):
    try: return float(v.strip('()'))
    except ValueError: return float(len(v))


def disc_value(it):
    return re.findall(r'theorem obligation_\d+ : .+? = (.+?) := by sorry', it['spec_text'])[it['disc_obligation'] - 1]


def feats(it):
    P, S = it['program_text'], it['spec_text']
    disc = disc_value(it)
    pl = [int(x) for x in NUM.findall(P)] or [0]
    tp, ts = set(TOK.findall(P)), set(TOK.findall(S))
    m = it['mut_prog']; d = 1 if m['op'] in ('lit+1', 'char+1') else -1 if m['op'] == 'lit-1' else 0
    return dict(
        spec_len=len(S), spec_tok=len(TOK.findall(S)), val_mag=numval(disc), prog_len=len(P), prog_tok=len(TOK.findall(P)),
        prog_op=zlib.crc32(m['op'].encode()) % 97,
        g3a=len(lits(S) & norm_lits(P)) + (1 if (' < ' in P and ' ≤ ' in S) or (' ≤ ' in P and ' < ' in S) else 0),
        g3b=len(tp & ts) / max(1, len(tp | ts)),
        g3c=-min(abs(numval(disc) - k) for k in pl),
        g3e=d * numval(disc))


def tasks_of(items):
    T = sorted(set(i['task'] for i in items)); return T, {t: [i for i in items if i['task'] == t] for t in T}


def crossed(cells, s):
    """4 cells of one task; s: id -> score (higher = more defective). Returns (win over 4 edges, same-program, same-spec)."""
    c = {(i['program'], i['spec']): s.get(i['id'], np.nan) for i in cells}
    A, Bp = sorted(set(i['program'] for i in cells))
    SA, SB = 'S_' + A, 'S_' + Bp
    def w(d, ctl):
        x, y = c[d], c[ctl]
        if np.isnan(x) or np.isnan(y): return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    sp = [w((A, SB), (A, SA)), w((Bp, SA), (Bp, SB))]
    ss = [w((Bp, SA), (A, SA)), w((A, SB), (Bp, SB))]
    f = lambda v: np.nan if all(np.isnan(v)) else float(np.nanmean(v))
    return (float(np.mean(sp + ss)) if not any(np.isnan(sp + ss)) else np.nan, f(sp), f(ss))


def cmat(T):
    return np.random.default_rng(SEED).multinomial(T, [1 / T] * T, size=B).astype(float)


def boot_mean(v, C):
    v = np.asarray(v, float); has = ~np.isnan(v); vv = np.where(has, v, 0)
    pt = vv.sum() / has.sum()
    with np.errstate(all='ignore'): bs = (C @ vv) / (C @ has.astype(float))
    bs = bs[~np.isnan(bs)]
    return [round(float(pt), 4), round(float(np.quantile(bs, .025)), 4), round(float(np.quantile(bs, .975)), 4)]


def loto_logit(items, T):
    from sklearn.linear_model import LogisticRegression
    keys = ['g3a', 'g3b', 'g3c', 'g3e']; ctx = ['spec_len', 'val_mag', 'prog_len']
    rows = []
    for i in items:
        f = feats(i); rows.append([f[k] for k in keys + ctx] + [f[a] * f[b] for a in keys for b in ctx])
    X = np.array(rows, float); X = (X - X.mean(0)) / (X.std(0) + 1e-9)
    y = np.array([i['label'] for i in items]); tk = np.array([i['task'] for i in items]); p = np.zeros(len(items))
    for t in T:
        tr = tk != t
        p[~tr] = LogisticRegression(C=1.0, max_iter=5000).fit(X[tr], y[tr]).predict_proba(X[~tr])[:, 1]
    return {i['id']: float(p[k]) for k, i in enumerate(items)}


def gate(items):
    T, byt = tasks_of(items); C = cmat(len(T)); out = dict(n_tasks=len(T), n_items=len(items), rows={})
    F = {i['id']: feats(i) for i in items}
    for name in ['spec_len', 'spec_tok', 'val_mag', 'prog_len', 'prog_tok', 'prog_op', 'g3a', 'g3b', 'g3c', 'g3e']:
        for sign in (1, -1):
            s = {k: sign * v[name] for k, v in F.items()}
            out['rows'][f'{name}{"+" if sign > 0 else "-"}'] = boot_mean([crossed(byt[t], s)[0] for t in T], C)
    base = loto_logit(items, T)
    out['rows']['g3d_logit'] = boot_mean([crossed(byt[t], base)[0] for t in T], C)
    out['G1_pass'] = len(T) >= 30
    worst = max(max(v[0], 1 - v[0]) for v in out['rows'].values())
    out['worst_max_w_1mw'] = round(worst, 4)
    out['G2_G3_pass'] = worst <= 0.65
    out['gate_pass'] = bool(out['G1_pass'] and out['G2_G3_pass'])
    return out, base


def proper(p, y, q):
    pc, qc = np.clip(p, .01, .99), np.clip(q, .01, .99)
    rps = (p - y) ** 2 - (q - y) ** 2
    ce = -(y * np.log(pc) + (1 - y) * np.log(1 - pc)) + (y * np.log(qc) + (1 - y) * np.log(1 - qc))
    return rps, ce


def auroc(p, y):
    pos, neg = p[y == 1], p[y == 0]
    return float(np.mean([(a > b) + .5 * (a == b) for a in pos for b in neg]))


def judges(items, models):
    from scipy.stats import spearmanr, pearsonr
    T, byt = tasks_of(items); C = cmat(len(T)); ti = {t: k for k, t in enumerate(T)}
    _, base = gate(items)
    F = {i['id']: feats(i) for i in items}
    al = {n: {k: v[n] for k, v in F.items()} for n in ['g3a', 'g3b', 'g3c', 'g3e']}
    al.update({n + '_neg': {k: -v[n] for k, v in F.items()} for n in ['g3a', 'g3b', 'g3c', 'g3e']})
    al['g3d'] = base
    alw = {n: [crossed(byt[t], s)[0] for t in T] for n, s in al.items()}
    best = max(alw, key=lambda n: np.nanmean(alw[n]))
    out = dict(n_tasks=len(T), n_items=len(items), B=B, best_aligner=best, aligner_win={n: boot_mean(v, C) for n, v in alw.items()}, models={})
    y = np.array([i['label'] for i in items], float); tix = np.array([ti[i['task']] for i in items])
    def ratio(v, ok):
        s = np.zeros(len(T)); n = np.zeros(len(T)); np.add.at(s, tix, np.where(ok, v, 0)); np.add.at(n, tix, ok.astype(float))
        pt = s.sum() / n.sum()
        with np.errstate(all='ignore'): bs = (C @ s) / (C @ n)
        bs = bs[~np.isnan(bs)]; return [round(float(pt), 4), round(float(np.quantile(bs, .025)), 4), round(float(np.quantile(bs, .975)), 4)]
    for m in models:
        f = E / 'results/judge54' / f'{m}.jsonl'
        if not f.exists(): continue
        P = {}
        for l in f.read_text().splitlines():
            r = json.loads(l)
            if r.get('status') == 'ok': P[r['id']] = r['p']
        p = np.array([P.get(i['id'], np.nan) for i in items]); ok = ~np.isnan(p)
        if ok.sum() == 0: continue
        q0 = np.full(len(items), .5); qa = np.array([base[i['id']] for i in items])
        r0, c0 = proper(np.nan_to_num(p), y, q0); ra, ca = proper(np.nan_to_num(p), y, qa)
        cw = [crossed(byt[t], P) for t in T]; win = [c[0] for c in cw]
        edges_tied = []
        for t in T:
            vals = [P.get(i['id']) for i in byt[t]]
            if None not in vals: edges_tied.append(len(set(vals)) == 1)
        res = dict(harness='Stanford AI API gateway (stdlib streaming HTTP)', mode='M1L', n_ok=int(ok.sum()), missing=int((~ok).sum()),
                   dRPS_vs_constant=ratio(r0, ok), dCE_vs_constant=ratio(c0, ok), dRPS_vs_aligner=ratio(ra, ok), dCE_vs_aligner=ratio(ca, ok),
                   crossed_win=boot_mean(win, C), win_same_program=boot_mean([c[1] for c in cw], C), win_same_spec=boot_mean([c[2] for c in cw], C),
                   paired_win_minus_best_aligner=boot_mean([a - b for a, b in zip(win, alw[best])], C),
                   auroc=round(auroc(p[ok], y[ok]), 4), spearman=round(float(spearmanr(p[ok], y[ok])[0]), 4), pearson=round(float(pearsonr(p[ok], y[ok])[0]), 4),
                   catch=f'{int(((p >= .5) & (y == 1) & ok).sum())}/{int(((y == 1) & ok).sum())}',
                   false_alarm=ratio(((p >= .5) & (y == 0)).astype(float), ok & (y == 0)),
                   tasks_all4_tied=f'{sum(edges_tied)}/{len(edges_tied)}')
        lo_w, hi_w = res['crossed_win'][1], res['crossed_win'][2]
        if lo_w > .5 and res['paired_win_minus_best_aligner'][1] > 0 and res['dRPS_vs_constant'][2] < 0: lab = 'CONFIRMED'
        elif hi_w <= .60: lab = 'REFUTED'
        else: lab = 'INCONCLUSIVE'
        res['label'] = lab
        out['models'][m] = res
    return out


if __name__ == '__main__':
    bank = json.loads((E / 'results/bank54_frozen.json').read_text())
    which = sys.argv[2] if len(sys.argv) > 2 else 'primary'
    items = [i for i in bank if which == 'all' or i['set'] == which]
    if sys.argv[1] == 'gate':
        g, _ = gate(items); (E / f'results/gate54_{which}.json').write_text(json.dumps(g, indent=1) + '\n'); print(json.dumps(g, indent=1))
    else:
        o = judges(items, ['claude-opus-5-5', 'gpt-6-astra', 'gpt-6.1-sol'] + sys.argv[3:])
        (E / f'results/analysis54_{which}.json').write_text(json.dumps(o, indent=1) + '\n'); print(json.dumps(o, indent=1)[:8000])


=== scripts/run_judges54.py (prompt part) ===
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




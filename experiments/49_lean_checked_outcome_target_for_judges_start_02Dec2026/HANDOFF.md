# 12-02-2026: Experiment 49 handoff — second Lean target remains unvalidated

As of 12-02-2026 22:37 PST. Owner: Brando Miranda; launched by ub9sc (ultimate_brando9). Executor: Codex, personal-codex lane on skampere1, configured gpt-6-astra / ultra. No other experiment was started and no other agent was launched.

## What ran and where

- Repository: https://github.com/brando90/trustworthy-theorem-judges, fresh existing continuation clone at `/lfs/skampere1/0/brando9/at3859/work_TTJ49/ttj`, branch main. The origin was verified. Experiment number **49** was free and retained; no renumbering. Exp 44 was absent on main at the initial inventory. The dirty cert-judge checkout was never used. The separate at3760 TTJ checkout and work_E80 cert-judge clone were read only.
- Preregistration pushed at `6e1d18a` before outcome scoring and before reading Grok experiment 46's contents. The manually typed time in its header was corrected in AMENDMENTS.md; the immutable file is unchanged. The actual preregistration commit time is 12-02-2026 22:14:21 PST.
- Independent Python/NumPy/SciPy CPU analysis; no model calls. Six complete cached frontier configurations: H2 Astra/Opus, H3 Astra, H4 Astra/Opus/Argon. Their source hashes and 316-rating item histograms are in the input receipts. No names or per-rater records were exported.
- Lean 4.22.0 / Mathlib revision `79e94a093aff4a60fb1b1f92d9681e407124c2ca`, 120 seconds/file, at most four checker processes. Native checks: 100 planned, 99 resolved, 1 timeout; ordinary compile 86/99, clean compile 1/99. Extra checks: 40 existing GPT-6 Astra / Terminus 2 outputs from 40 additional Tiny256 tasks; ordinary compile 40/40, clean compile 0/40. These are compiler results, not specification-entailment proofs. No differential testing was run.
- All long compiler steps ran via setsid/nohup with logs. The one compiler timeout is item017. No GPU used. No new generated solver files. No Llama 4, no API credentials loaded, no API calls, 0 input/output tokens billed and **$0.00** total incremental cost (cap $60).
- Semantic inventory: 51 saved accepted positive truth pairs / 51 tasks in VeriBench 171; 50 tasks outside the native rated set, zero matching native candidate hashes, zero negative natural labels. Core614 and Tiny256 historical acceptance receipts and six-family constructed controls are inventoried separately and are not promoted to natural semantic truth.
- Main scoring code was committed before scoring; fresh-directory rerun reproduces summary.json and predictions.json byte-for-byte. The separate ordinary-compilation exploratory diagnostic was declared after the primary result, then committed before its computation, and also reproduces byte-for-byte.

## Literal outcome and limitations

G0 **NOT SUPPORTED**; operational H1 **INCONCLUSIVE**; operational H2 **NOT SUPPORTED**. Semantic H1/H2 **INCONCLUSIVE**. The primary train and test target has no clean positives, so all binary models use the preregistered constant fallback. The target cannot rank judges. The expanded judge evaluation has zero extra forecast tasks and is underpowered; the inventory itself has more than 40 additional saved positive semantic tasks. No finding here establishes that the behavioral cert judge is correct or incorrect.

The post-hoc ordinary-compilation diagnostic also has RPS intervals crossing zero for the human-target gain and validation-selected frontier gain. It does not replace the primary verdict. The human rubric measures statements; the clean gate rejects whole files containing native_decide, including tests. A vacuous theorem passes the gate. This is not an axiom-closure or exact-specification checker.

## Unfinished work and independent review after December 7

The planned enlarged semantic judge comparison could not be run: a trustworthy semantic target matched to the human panel and a balanced natural positive/negative extension were not found. G0 failed, so the preregistered spending gate stopped new frontier calls. No ratings or outcomes were fabricated. Do not restart by treating unproved, timeout, or unsupported cases as semantic negatives.

Independent mega review remains for **Gemini Carbon high, Claude, Codex xhigh, and Grok**, after December 7 as requested. Suggested review harnesses: their existing included-plan clients, preserving those requested effort levels; review is not launched by this experiment. Claims to attack:

1. Candidate/reference/forecast joins, including H3 demonstration exposure and H4 historical harness mixture.
2. Whether clean compilation is a useful target at all: native_decide exclusions, source-gate limitations versus transitive axiom checks, and vacuous/irrelevant theorem acceptance.
3. The incomplete native panel (item017), complete-case assumptions, and the task-bootstrap treatment of unequal task sizes.
4. RPS's irreducible human-disagreement term, probability normalization, constant fallback, and why the primary rank interval is undefined rather than zero.
5. The 51 semantic source receipts: exact candidate hashes, declared adapters, private-theorem scope, all-positive selection, and absence of a native human join. These certificates were not replayed by this agent.
6. Post-hoc status of ordinary-compilation results and whether any wording improperly promotes them to confirmation.
7. Cached versus incremental inference cost; independent confirmation that no new call occurred.

## Checks and artifacts

17 targeted deterministic tests and 82 repository tests passed. The generated mega report built with pdflatex, and its experiment-49 pages were rendered and read. The separate unchanged paper build stopped because latexmk is unavailable; it is not claimed to have passed. Full numerical/source checks are in results/verification.json and logs/.

All data needed to rerun the headline scores are committed. Extra solver source bytes are re-extractable from pinned VeriBench Git objects; local copies are in `../runtime_49_extra/`. Extra compiler stdout remains local in `../runtime_49_extra_logs/` because the historical source inventory permits aggregate exports; the public long-step log retains every item/status, and receipts retain stdout hashes. Native public-packet diagnostics are in logs/lean/. The temporary PDF renderer dependencies and preview images are outside the repo and are not experiment evidence.

Grok Exp 46 had no results.md at the comparison snapshot `86b13bc`. Its design and run log were inspected only after our results.md existed. Its explicit admission forecasts and newly generated/constructed files differ from this human-panel transfer test; no verdict agreement is asserted. No Grok file was edited.

No external document, email, issue, branch, pull request, or message was created. Stop after committing and pushing results.md. Status: `/lfs/skampere1/0/brando9/at3859/STATUS_TTJ49.txt`.

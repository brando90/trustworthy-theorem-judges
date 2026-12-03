import sys, json; sys.path.insert(0,"trustworthy-theorem-judges/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/scripts")
from common46 import call
pre=open("trustworthy-theorem-judges/experiments/46_validate_frontier_judges_against_lean_checked_admission_on_veribench_files_start_02Dec2026/PREREG.md").read()
q="""You are an independent, critical reviewer of a pre-registered experiment for a PhD thesis on trustworthy LLM judges for VeriBench (Lean 4 formalization benchmark). Read the PREREG below. Answer in plain precise English, at most 400 words:
1. Is the design sound for its stated question? Name the single biggest threat to validity.
2. Is the Lean-checked target (compile + kernel axiom audit) a meaningful second validation target for a VeriBench judge, given that the human FSC rubric scores statement coverage only? Yes/no and why.
3. Are the decision rules (H1 delta-RPS and delta-CE CI upper bounds < 0 vs a set-aware fold-wise constant; H2 false-admit CI upper <= 0.05 and false-reject CI upper <= 0.10) reasonable? Too lenient or too strict?
4. One concrete change you would make that does NOT require re-running judge calls (analysis or reporting only).
End with VERDICT: SOUND / SOUND-WITH-CAVEATS / UNSOUND.

PREREG:
"""+pre
out=[]
for m in ["gpt-6.1-sol","claude-opus-5-5","gemini-4-argon","Kimi K3"]:
    for a in range(4):
        try:
            t,u=call(m,q,max_tokens=8000); break
        except Exception as e:
            t="ERROR "+str(e)[:200]; import time; time.sleep(30*(a+1))
    out.append("## Reviewer: "+m+" (API; Stanford gateway or Gemini API)\n\n"+t.strip()+"\n")
    print(m, len(t), flush=True)
open("design_review_46.md","w").write("\n".join(out))

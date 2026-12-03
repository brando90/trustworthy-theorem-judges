"""Fix the item lists before any model call. Writes results/set_a_items.jsonl and results/set_b_tasks.json."""
import csv, json, random, sys
from common46 import V1, HERE
man = json.load(open(V1 / "inputs/tiny256_manifest.json"))
sample = man["llm_sample"]
(HERE / "results").mkdir(exist_ok=True)
with open(HERE / "results/set_a_items.jsonl", "w") as f:
    for t in sample:
        for p in sorted((V1 / "candidates" / t).glob("*.lean")):
            f.write(json.dumps(dict(item=f"A__{t}__{p.stem}", set="A", task=t, condition=p.stem,
                                    candidate=str(p.relative_to(HERE.parents[1].parent)))) + "\n")
gold_ok = {r["task"] for r in csv.DictReader(open(V1 / "results/gate_tiny256.csv"))
           if r["condition"] == "faithful_gold_copy" and r["passes_gate"] == "1"}
elig = sorted(t for t in gold_ok if t not in sample and (V1 / "inputs/tiny256" / t / "source.py").exists())
b = sorted(random.Random(20261202).sample(elig, 80))
json.dump(dict(rule="random.Random(20261202).sample(eligible, 80)", n_eligible=len(elig), tasks=b),
          open(HERE / "results/set_b_tasks.json", "w"), indent=1)
print(len(open(HERE / "results/set_a_items.jsonl").readlines()), "set A items;", len(elig), "eligible;", len(b), "set B tasks")

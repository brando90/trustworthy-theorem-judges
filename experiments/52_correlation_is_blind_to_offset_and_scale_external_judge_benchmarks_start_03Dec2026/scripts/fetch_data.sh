#!/usr/bin/env bash
# TLDR: Download the three released human+judge score files used by Exp 52 into data/ (gitignored), pinned to commits/revisions, and print sha256.
set -euo pipefail
D="$(cd "$(dirname "$0")/.." && pwd)/data"; mkdir -p "$D"; cd "$D"
GEVAL_SHA=${GEVAL_SHA:-6f84404ce4503d2ba0cde0293c5d402ecf2976a8}; HANNA_SHA=${HANNA_SHA:-282f27536a5d05ad4ce14298abcd70c45668fed2}; BGB_REV=${BGB_REV:-f34b56e0b3e5ce86687796c319c4fbc06f5e7b7e}
for d in coh con flu rel; do
  curl -sSfL -o "geval_gpt4_${d}_detailed.json" "https://raw.githubusercontent.com/nlpyang/geval/${GEVAL_SHA}/results/gpt4_${d}_detailed.json"
done
curl -sSfL -o hanna_metric_scores_llm.csv "https://raw.githubusercontent.com/dig-team/hanna-benchmark-asg/${HANNA_SHA}/hanna_metric_scores_llm.csv"
curl -sSfL -o biggen_human_eval.parquet "https://huggingface.co/datasets/prometheus-eval/BiGGen-Bench-Results/resolve/${BGB_REV}/data/human_eval-00000-of-00001.parquet"
sha256sum * | tee SHA256SUMS

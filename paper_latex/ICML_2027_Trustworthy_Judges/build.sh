#!/bin/bash
# Build both PDFs and fail closed on stale outputs, TeX errors, or layout/reference warnings.
set -euo pipefail
cd "$(dirname "$0")"
for job in 00_main 00_main_supplementary; do
  rm -f "${job}.pdf"
  pdflatex -interaction=nonstopmode -halt-on-error "$job.tex" >"${job}.build0.log" 2>&1
  bibtex "$job" >"${job}.bib.log" 2>&1
  pdflatex -interaction=nonstopmode -halt-on-error "$job.tex" >"${job}.build.log" 2>&1
  pdflatex -interaction=nonstopmode -halt-on-error "$job.tex" >"${job}.build.log" 2>&1
  echo "===== $job"
  if grep -n -E '^!|Undefined|undefined|Overfull|duplicate destination' "${job}.build.log"; then
    echo "Final LaTeX log check failed for ${job}." >&2
    exit 1
  fi
  if grep -n -i -E 'warning|error' "${job}.bib.log"; then
    echo "BibTeX log check failed for ${job}." >&2
    exit 1
  fi
  pdfinfo "$job.pdf" | grep -E '^(Pages|File size):'
done

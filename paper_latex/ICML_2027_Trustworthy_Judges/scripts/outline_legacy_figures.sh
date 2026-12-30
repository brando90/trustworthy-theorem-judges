#!/usr/bin/env bash
# Replace Type 3 glyphs with vector paths in the existing plots. Optional after replotting.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
for plot in figures/*.pdf; do
  pdffonts "$plot" > "$tmp/fonts"
  if grep -q 'Type 3' "$tmp/fonts"; then
    gs -q -dSAFER -dNOPAUSE -dBATCH -sDEVICE=pdfwrite -dNoOutputFonts \
       -dAutoRotatePages=/None -sOutputFile="$tmp/out.pdf" "$plot"
    pdffonts "$tmp/out.pdf" > "$tmp/after"
    if grep -q 'Type 3' "$tmp/after"; then
      echo "Residual Type 3 font in $plot" >&2
      exit 1
    fi
    mv "$tmp/out.pdf" "$plot"
  fi
done

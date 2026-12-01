# Trustworthy Judges of Formal Specification Coverage — PhD Defense Slides (11-29-2026)

17-slide Stanford PhD-defense-style presentation (**12 main slides + 5 backup summary slides**) covering the anonymous ICML 2027 draft (`paper_latex/ICML_2027_Trustworthy_Judges/`) and verified follow-up experiments (`Exps. 22, 25, 26, cert-judge Exp. 67, 27, 28, 29, 30, 31, 32, 33`) at baseline source commit `ca7e98f`.

## Deliverables

| File | Purpose |
| --- | --- |
| [trustworthy-theorem-judges-slides.pptx](trustworthy-theorem-judges-slides.pptx) | Native 16:9 PowerPoint deck (17 slides + revision-pinned speaker notes) |
| [trustworthy-theorem-judges-slides.pptx.pdf](trustworthy-theorem-judges-slides.pptx.pdf) | LibreOffice-rendered PDF companion kept in sync via `sync_slide_decks.py` |
| [trustworthy-theorem-judges-slides.pptx.md](trustworthy-theorem-judges-slides.pptx.md) | Auto-generated slide-by-slide Markdown outline + speaker notes |
| [trustworthy-theorem-judges-slides.sha256.json](trustworthy-theorem-judges-slides.sha256.json) | SHA-256 digests, byte counts, QA check record, and Google Slides status |
| [scripts/make_figures.py](scripts/make_figures.py) | 300-DPI crimson/charcoal/slate custom matplotlib figure generator |
| [scripts/build_slides.py](scripts/build_slides.py) | Reproducible `python-pptx` deck generator |

## Slide Map

| Slides | Section | Core Topic |
| --- | --- | --- |
| `1` | Title | Toward a Trustworthy Judge of Formal Specification Coverage (`11-29-2026`) |
| `2–3` | Motivation & Setup | Proof check ≠ spec coverage; Target A/B/C separation; proper scoring rules vs. correlation |
| `4–5` | Correlation Failure | Exp. 22 (`ρ=0.83` vs. Test RPS `0.195 vs. 0.184`, `55%` bias MSE) & Exp. 25 pooling trap + `0/24` earlier panel |
| `6–7` | Proper-Loss Calibration | Exp. 27 held-out `F8` (`0.075 vs. 0.110`, *promising*), Exps. 28–30 (`candidate-fsc-v1` `0.0684 vs. 0.1186`, `m=23` task power) |
| `8–10` | Diagnosis & Method | Exp. 32 center compression (`r=-0.596`), Exp. 31 Slim prover replay + Exp. 175 checks, Exp. 33 six-pillar gate |
| `11–12` | Synthesis & Roadmap | Established vs. open/falsified verdicts; Phase 0–3 path to PhD defense (`12-10-2026`) & ICML (`01-22-2027`) |
| `13–17` | Backup Summary (`1/5`–`5/5`) | Main takeaways, 3 backing-result slides, exact `.bib` related work & novelty split |

## Rebuild & Verify

```bash
uv run --with matplotlib --with numpy python3 slides/icml27_phd_defense_style/scripts/make_figures.py
uv run --with python-pptx python3 slides/icml27_phd_defense_style/scripts/build_slides.py
python3 ~/agents-config/scripts/sync_slide_decks.py slides/icml27_phd_defense_style/trustworthy-theorem-judges-slides.pptx
python3 ~/agents-config/scripts/sync_slide_decks.py --check
python3 -B scripts/check_project.py
```

## Google Slides Publication Status

- Mid-QA Google Slides version (17 slides, 5 backup): https://docs.google.com/presentation/d/1TaYVENQK3KBjwPGHGYFrZNckVd0abY6YV81G3Sg2alc/edit (text outline and checksums in [`../phd_defense_midqa_backup5/`](../phd_defense_midqa_backup5/README.md)).
- The `gdrive auth login` upload of this python-pptx build is still pending.

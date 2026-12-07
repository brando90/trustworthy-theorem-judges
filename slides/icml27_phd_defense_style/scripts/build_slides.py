#!/usr/bin/env python3
"""Build 17-slide Stanford PhD-defense-style deck (12 main + 5 backup) for brando90/trustworthy-theorem-judges."""

from __future__ import annotations

import argparse
from pathlib import Path
from pptx import Presentation
from pptx.dml.color import RGBColor
from pptx.enum.shapes import MSO_SHAPE
from pptx.enum.text import MSO_ANCHOR, PP_ALIGN
from pptx.oxml.ns import qn
from pptx.oxml import parse_xml
from pptx.util import Inches, Pt

DECK_DIR = Path(__file__).resolve().parents[1]
ASSETS = DECK_DIR / "assets"
OUT_PPTX = DECK_DIR / "trustworthy-theorem-judges-slides.pptx"

COMMIT = "ca7e98f"
DATE_STR = "11-29-2026"
REPO_BLOB = f"https://github.com/brando90/trustworthy-theorem-judges/blob/{COMMIT}"

# Stanford PhD defense palette matching sibling judges-dont-need-psychometrics-or-corr deck
C_WHITE = RGBColor(0xFF, 0xFF, 0xFF)
C_TITLE = RGBColor(0x85, 0x20, 0x0C)
C_CRIMSON = RGBColor(0x8C, 0x15, 0x15)
C_DARK = RGBColor(0x11, 0x11, 0x11)
C_CHARCOAL = RGBColor(0x2E, 0x2D, 0x29)
C_SUB = RGBColor(0x59, 0x59, 0x59)
C_MUTED = RGBColor(0x5F, 0x63, 0x68)
C_BLUSH = RGBColor(0xFD, 0xEA, 0xEA)
C_CARD = RGBColor(0xF8, 0xF9, 0xFA)
C_CARD_ALT = RGBColor(0xF1, 0xF3, 0xF5)
C_BORDER = RGBColor(0xD4, 0xD4, 0xD8)
C_ROW_ALT = RGBColor(0xF8, 0xF9, 0xFA)

FONT_NAME = "Arial"


def new_prs() -> Presentation:
    prs = Presentation()
    prs.slide_width = Inches(10.0)
    prs.slide_height = Inches(5.625)
    return prs


def blank_slide(prs: Presentation):
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    bg = slide.background.fill
    bg.solid()
    bg.fore_color.rgb = C_WHITE
    return slide


def set_notes(slide, text: str) -> None:
    notes_slide = slide.notes_slide
    tf = notes_slide.notes_text_frame
    tf.text = text.strip()


def _no_shadow(sh) -> None:
    sh.shadow.inherit = False
    el = sh._element
    spPr = el.spPr
    for child in list(spPr):
        if child.tag.endswith("effectLst") or child.tag.endswith("effectDag"):
            spPr.remove(child)
    spPr.append(parse_xml('<a:effectLst xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main"/>'))
    style = el.find(qn("p:style"))
    if style is not None:
        eff_ref = style.find(qn("a:effectRef"))
        if eff_ref is not None:
            eff_ref.set("idx", "0")


def add_rect_text(
    slide,
    left: float,
    top: float,
    width: float,
    height: float,
    lines: list[tuple[str, float, bool, RGBColor]] | str,
    *,
    fill: RGBColor | None = None,
    border: RGBColor | None = None,
    border_pt: float = 0.75,
    rounded: bool = False,
    align=PP_ALIGN.LEFT,
    valign=MSO_ANCHOR.TOP,
    margin_lr: float = 0.10,
    margin_tb: float = 0.06,
    font_size: float = 11.0,
    bold: bool = False,
    color: RGBColor = C_DARK,
    space_after_pt: float = 3.0,
):
    if fill is None and border is None and not rounded:
        sh = slide.shapes.add_textbox(Inches(left), Inches(top), Inches(width), Inches(height))
    else:
        shape_type = MSO_SHAPE.ROUNDED_RECTANGLE if rounded else MSO_SHAPE.RECTANGLE
        sh = slide.shapes.add_shape(shape_type, Inches(left), Inches(top), Inches(width), Inches(height))
        _no_shadow(sh)
        if rounded:
            try:
                sh.adjustments[0] = 0.08
            except Exception:
                pass
        if fill is not None:
            sh.fill.solid()
            sh.fill.fore_color.rgb = fill
        else:
            sh.fill.background()
        if border is not None:
            sh.line.color.rgb = border
            sh.line.width = Pt(border_pt)
        else:
            sh.line.fill.background()

    tf = sh.text_frame
    tf.word_wrap = True
    tf.vertical_anchor = valign
    tf.margin_left = Inches(margin_lr)
    tf.margin_right = Inches(margin_lr)
    tf.margin_top = Inches(margin_tb)
    tf.margin_bottom = Inches(margin_tb)

    if isinstance(lines, str):
        items = [(lines, font_size, bold, color)]
    else:
        items = lines

    for idx, (txt, sz, is_b, col) in enumerate(items):
        p = tf.paragraphs[0] if idx == 0 else tf.add_paragraph()
        p.alignment = align
        p.space_after = Pt(space_after_pt if idx < len(items) - 1 else 0.0)
        run = p.add_run()
        run.text = txt
        run.font.name = FONT_NAME
        run.font.size = Pt(sz)
        run.font.bold = is_b
        run.font.color.rgb = col
    return sh


def add_rich_card(
    slide,
    left: float,
    top: float,
    width: float,
    height: float,
    title: str,
    bullets: list[tuple[str, str]],
    *,
    accent: bool = False,
    title_size: float = 12.5,
    body_size: float = 10.2,
    bottom_note: str | None = None,
    bottom_size: float = 10.5,
):
    fill = C_BLUSH if accent else C_CARD
    border = C_CRIMSON if accent else C_BORDER
    border_pt = 1.0 if accent else 0.75
    sh = slide.shapes.add_shape(
        MSO_SHAPE.ROUNDED_RECTANGLE, Inches(left), Inches(top), Inches(width), Inches(height)
    )
    _no_shadow(sh)
    try:
        sh.adjustments[0] = 0.06
    except Exception:
        pass
    sh.fill.solid()
    sh.fill.fore_color.rgb = fill
    sh.line.color.rgb = border
    sh.line.width = Pt(border_pt)

    tf = sh.text_frame
    tf.word_wrap = True
    tf.vertical_anchor = MSO_ANCHOR.TOP
    tf.margin_left = Inches(0.14)
    tf.margin_right = Inches(0.14)
    tf.margin_top = Inches(0.10)
    tf.margin_bottom = Inches(0.08)

    p0 = tf.paragraphs[0]
    p0.space_after = Pt(5.0)
    r0 = p0.add_run()
    r0.text = title
    r0.font.name = FONT_NAME
    r0.font.size = Pt(title_size)
    r0.font.bold = True
    r0.font.color.rgb = C_CRIMSON if accent else C_CRIMSON

    for idx, (lead, rest) in enumerate(bullets):
        p = tf.add_paragraph()
        p.space_after = Pt(4.0 if (idx < len(bullets) - 1 or bottom_note) else 0.0)
        if lead:
            rl = p.add_run()
            rl.text = lead + " "
            rl.font.name = FONT_NAME
            rl.font.size = Pt(body_size)
            rl.font.bold = True
            rl.font.color.rgb = C_DARK
        rr = p.add_run()
        rr.text = rest
        rr.font.name = FONT_NAME
        rr.font.size = Pt(body_size)
        rr.font.bold = False
        rr.font.color.rgb = C_CHARCOAL

    if bottom_note:
        pb = tf.add_paragraph()
        pb.space_before = Pt(3.0)
        pb.space_after = Pt(0.0)
        rb = pb.add_run()
        rb.text = bottom_note
        rb.font.name = FONT_NAME
        rb.font.size = Pt(bottom_size)
        rb.font.bold = True
        rb.font.color.rgb = C_CRIMSON
    return sh


def add_chrome(
    slide,
    page_num: int,
    tag: str,
    headline: str,
    subtitle: str,
    takeaway: str,
    footer: str,
    *,
    pill_width: float = 2.50,
    takeaway_top: float = 4.52,
    headline_size: float = 20.5,
):
    # Top-right rounded corner pill
    pill_left = 9.66 - pill_width
    pill = slide.shapes.add_shape(
        MSO_SHAPE.ROUNDED_RECTANGLE, Inches(pill_left), Inches(0.10), Inches(pill_width), Inches(0.24)
    )
    _no_shadow(pill)
    try:
        pill.adjustments[0] = 0.25
    except Exception:
        pass
    pill.fill.solid()
    pill.fill.fore_color.rgb = C_CRIMSON
    pill.line.fill.background()
    tfp = pill.text_frame
    tfp.word_wrap = False
    tfp.vertical_anchor = MSO_ANCHOR.MIDDLE
    tfp.margin_left = Inches(0.05)
    tfp.margin_right = Inches(0.05)
    tfp.margin_top = Inches(0.01)
    tfp.margin_bottom = Inches(0.01)
    pp = tfp.paragraphs[0]
    pp.alignment = PP_ALIGN.CENTER
    rp = pp.add_run()
    rp.text = tag
    rp.font.name = FONT_NAME
    rp.font.size = Pt(9.0)
    rp.font.bold = True
    rp.font.color.rgb = C_WHITE

    # Headline (up to 2 lines), placed below pill bottom (0.34 in)
    add_rect_text(
        slide, 0.33, 0.36, 9.33, 0.78,
        [(headline, headline_size, True, C_DARK)],
        margin_lr=0.0, margin_tb=0.0, space_after_pt=0.0,
    )
    # Subtitle
    add_rect_text(
        slide, 0.33, 1.14, 9.33, 0.34,
        [(subtitle, 12.0, False, C_SUB)],
        margin_lr=0.0, margin_tb=0.0, space_after_pt=0.0,
    )
    # Takeaway
    if takeaway:
        add_rect_text(
            slide, 0.33, takeaway_top, 9.33, 0.44,
            [(takeaway, 13.5, True, C_CRIMSON)],
            margin_lr=0.0, margin_tb=0.0, valign=MSO_ANCHOR.MIDDLE, space_after_pt=0.0,
        )
    # Footer + Page number
    add_rect_text(
        slide, 0.33, 5.08, 8.95, 0.40,
        [(footer, 8.5, False, C_MUTED)],
        margin_lr=0.0, margin_tb=0.0, valign=MSO_ANCHOR.BOTTOM, space_after_pt=0.0,
    )
    add_rect_text(
        slide, 9.36, 5.12, 0.48, 0.36,
        [(str(page_num), 9.5, False, C_MUTED)],
        align=PP_ALIGN.RIGHT, valign=MSO_ANCHOR.BOTTOM, margin_lr=0.0, margin_tb=0.0,
    )


def _set_cell_borders(cell, top_hex="E2E8F0", bot_hex="E2E8F0", sz="6"):
    tcPr = cell._tc.get_or_add_tcPr()
    for tag in ("a:lnL", "a:lnR", "a:lnT", "a:lnB"):
        for existing in tcPr.findall(qn(tag)):
            tcPr.remove(existing)
    for tag, col in (("a:lnT", top_hex), ("a:lnB", bot_hex)):
        ln = parse_xml(
            f'<{tag} xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" w="{int(sz)*1270}">'
            f'<a:solidFill><a:srgbClr val="{col}"/></a:solidFill></{tag}>'
        )
        tcPr.append(ln)
    for tag in ("a:lnL", "a:lnR"):
        ln = parse_xml(
            f'<{tag} xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main"><a:noFill/></{tag}>'
        )
        tcPr.append(ln)


def add_clean_table(
    slide,
    left: float,
    top: float,
    width: float,
    height: float,
    headers: list[str],
    rows: list[list[str]],
    col_widths: list[float],
    *,
    font_size: float = 9.5,
    header_size: float = 9.5,
    highlight_rows: set[int] | None = None,
    bold_col0: bool = True,
):
    n_rows = 1 + len(rows)
    n_cols = len(headers)
    shape = slide.shapes.add_table(n_rows, n_cols, Inches(left), Inches(top), Inches(width), Inches(height))
    table = shape.table
    for j, w in enumerate(col_widths):
        table.columns[j].width = Inches(w)

    # Header row
    for j, h in enumerate(headers):
        cell = table.cell(0, j)
        cell.fill.solid()
        cell.fill.fore_color.rgb = C_CRIMSON
        cell.vertical_anchor = MSO_ANCHOR.MIDDLE
        cell.margin_left = Inches(0.08)
        cell.margin_right = Inches(0.08)
        cell.margin_top = Inches(0.04)
        cell.margin_bottom = Inches(0.04)
        _set_cell_borders(cell, "8C1515", "8C1515", "8")
        p = cell.text_frame.paragraphs[0]
        p.alignment = PP_ALIGN.LEFT if j == 0 else PP_ALIGN.CENTER
        r = p.add_run()
        r.text = h
        r.font.name = FONT_NAME
        r.font.size = Pt(header_size)
        r.font.bold = True
        r.font.color.rgb = C_WHITE

    hl = highlight_rows or set()
    for i, row in enumerate(rows):
        is_hl = i in hl
        bg = C_BLUSH if is_hl else (C_WHITE if i % 2 == 0 else C_ROW_ALT)
        for j, val in enumerate(row):
            cell = table.cell(i + 1, j)
            cell.fill.solid()
            cell.fill.fore_color.rgb = bg
            cell.vertical_anchor = MSO_ANCHOR.MIDDLE
            cell.margin_left = Inches(0.08)
            cell.margin_right = Inches(0.08)
            cell.margin_top = Inches(0.04)
            cell.margin_bottom = Inches(0.04)
            _set_cell_borders(cell, "E5E7EB", "E5E7EB", "6")
            p = cell.text_frame.paragraphs[0]
            p.alignment = PP_ALIGN.LEFT if j == 0 else PP_ALIGN.CENTER
            r = p.add_run()
            r.text = val
            r.font.name = FONT_NAME
            r.font.size = Pt(font_size)
            r.font.bold = (j == 0 and bold_col0) or is_hl
            r.font.color.rgb = C_CRIMSON if (is_hl and j > 0) else C_DARK
    return shape


# ------------------------------------------------------------------ Slides 1-17

def build_slide_01(prs: Presentation):
    s = blank_slide(prs)
    # Logos matching sibling deck proportions
    s.shapes.add_picture(str(ASSETS / "logo_media_3.png"), Inches(0.00), Inches(0.12), Inches(0.75), Inches(0.75))
    s.shapes.add_picture(str(ASSETS / "logo_media_2.png"), Inches(0.75), Inches(0.12), Inches(4.20), Inches(0.81))
    s.shapes.add_picture(str(ASSETS / "logo_media_1.png"), Inches(8.88), Inches(0.00), Inches(1.12), Inches(1.12))

    add_rect_text(
        s, 0.35, 1.05, 9.30, 1.85,
        [
            ("Toward a Trustworthy Judge of", 34.0, True, C_TITLE),
            ("Formal Specification Coverage", 34.0, True, C_TITLE),
            ("Proper Losses, Prover Triangulation & Why Beating the Constant Is Not Enough", 16.0, True, C_CHARCOAL),
        ],
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.MIDDLE, space_after_pt=6.0,
    )

    add_rect_text(
        s, 0.35, 3.05, 9.30, 0.95,
        [
            ("Brando Miranda, Sanmi Koyejo", 21.0, True, C_SUB),
            ("Stanford University · November 29, 2026", 17.5, False, C_SUB),
        ],
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.MIDDLE, space_after_pt=4.0,
    )

    add_rect_text(
        s, 0.35, 4.18, 9.30, 0.42,
        [("ICML 2027 draft & Experiments 22–33 · Formal specification coverage in Lean 4", 15.0, True, C_CRIMSON)],
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.MIDDLE,
    )

    add_rect_text(
        s, 0.70, 5.02, 8.60, 0.38,
        [("github.com/brando90/trustworthy-theorem-judges · Snapshot ca7e98f (11-29-2026)", 10.0, False, C_MUTED)],
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.BOTTOM,
    )
    add_rect_text(
        s, 9.36, 5.12, 0.48, 0.36,
        [("1", 9.5, False, C_MUTED)],
        align=PP_ALIGN.RIGHT, valign=MSO_ANCHOR.BOTTOM, margin_lr=0.0, margin_tb=0.0,
    )

    set_notes(s, f"""Date: {DATE_STR}. Repository: brando90/trustworthy-theorem-judges (commit {COMMIT}).
Paper working title in 00_main.tex: "Does the Judge Beat the Constant? Evaluating LLM Judges of Formal Specification Coverage with Proper Scores" (anonymous unsubmitted ICML 2027 draft; abstract due Jan 14, 2027; full paper due Jan 22, 2027). Proposed replacement title recorded in README_11-24-2026.md: "A Trustworthy Judge of Formal Specification Coverage: The Constant Bar Is Not Enough".
Authors displayed on slide: Brando Miranda and Sanmi Koyejo (Stanford University); confirm final author roster before submission.
Core definitions: LLM = large language model; FSC = formal specification coverage (evaluating whether a candidate Lean 4 formalization captures all obligations of a Python specification and reference formalization); no differential testing (no DT) applies to the primary judge-evaluation experiments unless explicitly noted.
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/00_main.tex
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/README_11-24-2026.md
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/README.md""")


def build_slide_02(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 2, "THE PROBLEM",
        "Lean checks proofs, not specification coverage;\ncorrelation hides judges worse than the constant",
        "Trivial specs (True) verify with zero error; ranking items well misses leniency and distribution shape.",
        "High correlation can certify a judge worse than predicting the training-set marginal.",
        "Exp. 22 (75 old art, 25 tasks, 195 ratings, 10/5/10): RPS = ranked probability score; CE = cross-entropy; MSE = mean squared error; no DT (differential testing). · ca7e98f.",
    )

    # Left card (crimson highlight)
    sh1 = add_rect_text(
        s, 0.33, 1.56, 4.50, 2.74,
        [
            ("Correlation-selected frontier judge (Test)", 13.0, True, C_DARK),
            ("ρ = 0.83", 38.0, True, C_CRIMSON),
            ("Spearman rank correlation · Test RPS 0.195 [0.125, 0.267] vs. 0.184 constant\nTest CE 8.31 vs. 1.81 · Ordinary test RPS 0.223 vs. 0.178", 10.6, False, C_CHARCOAL),
        ],
        fill=C_BLUSH, border=C_CRIMSON, border_pt=1.0, rounded=True,
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.MIDDLE, margin_lr=0.16, space_after_pt=8.0,
    )
    sh1.adjustments[0] = 0.08

    # Right card (neutral)
    sh2 = add_rect_text(
        s, 5.16, 1.56, 4.50, 2.74,
        [
            ("Share of Test MSE unseen by correlation", 13.0, True, C_DARK),
            ("57%", 38.0, True, C_CHARCOAL),
            ("55% leniency bias² (+0.18 on [0,1]: 0.653 vs. 0.472) + 2% scale\nOrdinary test: 74% unseen (58% bias² + 16% scale)", 10.8, False, C_CHARCOAL),
        ],
        fill=C_CARD, border=C_BORDER, border_pt=0.75, rounded=True,
        align=PP_ALIGN.CENTER, valign=MSO_ANCHOR.MIDDLE, margin_lr=0.16, space_after_pt=8.0,
    )
    sh2.adjustments[0] = 0.08

    set_notes(s, f"""Problem statement (Abstract, Introduction, Exp. 22, no DT):
In Lean 4 autoformalization benchmarks such as VeriBench, the Lean kernel checks whether a proof proves the stated theorem, not whether the stated theorem faithfully captures the Python source specification.
Evaluating an LLM (large language model) judge of formal specification coverage (FSC) by rank correlation alone is insufficient:
In Exp. 22 (75 artifacts, 25 tasks, 195 expert ratings; 10 train / 5 validation / 10 test task split; GPT-6 Sol + Claude Opus 5.5 under prompt H2, 3 calls each), the judge selected for high correlations (Train/Val/Test Spearman = 0.64 / 0.88 / 0.83; Test Pearson = 0.86) achieved Test ranked probability score (RPS, [0, 1], lower is better) = 0.195 [0.125, 0.267] against 0.184 for the training-task constant (paired difference +0.012 [-0.090, +0.109]).
On the 24 ordinary test artifacts (excluding 2 tasks with placeholder references; 8 tasks, 66 ratings), Test RPS is 0.223 [0.141, 0.297] vs. 0.178 constant, and Spearman drops to 0.65 [-0.17, +0.92].
Test cross-entropy (CE) is 8.31 vs. 1.81 constant (floor-dependent). Test total variation distance (TVD) is 0.628 vs. 0.665 (paired -0.037 [-0.209, +0.126]).
MSE = mean squared error on [0, 1] normalized score. Leniency bias (+0.18: 0.653 vs. 0.472) accounts for 55% of Test MSE (58% on ordinary test), and scale mismatch accounts for 2% (16% ordinary), totaling 57% unseen on all Test items and 74% unseen on ordinary Test items (leaving 43% and 26% visible to correlation).
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/01_abstract.tex
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L7-L56""")


def build_slide_03(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 3, "SETUP & TARGETS",
        "Separate three distinct evaluation targets and score\nforecasts against a cohort-aware constant baseline",
        "Target A predicts 0–5 human ratings via proper scores; Target B checks Lean entailment; Target C predicts prover acceptance.",
        "Correlation is reported only after RPS, CE, and TVD against the constant baseline.",
        "10,000 task-cluster bootstrap draws for primary Target A studies (2,000 for earlier panel). Constant = training marginal (set-aware when pooled). · ca7e98f.",
    )

    # Top 3 pipeline boxes
    add_rich_card(
        s, 0.33, 1.50, 2.95, 1.38,
        "Target A · Human ratings (0–5)",
        [("", "Conditional 6-class distribution q(0..5) from rubric + independent human pool."),
         ("", "Owned by trustworthy-theorem-judges.")],
        accent=True, title_size=11.5, body_size=9.8,
    )
    add_rich_card(
        s, 3.52, 1.50, 2.95, 1.38,
        "Target B · Kernel entailment",
        [("", "3-valued Lean 4 certificate: {Proved, Refuted by countermodel, Unresolved}."),
         ("", "Owned by brando90/veribench.")],
        accent=False, title_size=11.5, body_size=9.8,
    )
    add_rich_card(
        s, 6.71, 1.50, 2.95, 1.38,
        "Target C · Prover acceptance",
        [("", "Binary Pr(accept | budget B) scored by Brier loss (0/100 natural runs pending)."),
         ("", "Separate from Targets A and B.")],
        accent=False, title_size=11.5, body_size=9.8,
    )

    # Bottom 3-row metric table
    add_clean_table(
        s, 0.33, 3.00, 9.33, 1.42,
        ["Scoring ruler (Target A)", "What it rewards (lower loss = better)", "What it can or cannot catch"],
        [
            ["Ranked probability score (RPS, primary)", "Cumulative squared error on ordinal 0–5 bins", "Strictly proper; sensitive to bias, spread & order"],
            ["Cross-entropy (CE) & TVD (secondary)", "Log-score tail mass & ½ L1 distance to human bin distribution", "TVD = total variation distance (invariant to order)"],
            ["Spearman ρ & Pearson r (secondary)", "Rank order or linear association of mean scores", "Blind to additive shift (+0.18) and positive rescaling"],
        ],
        [2.95, 3.30, 3.08],
        font_size=9.0, header_size=9.5, highlight_rows={0},
    )

    set_notes(s, f"""Three-target separation & Target A scoring definitions:
- Target A (Human FSC rating distribution): Predict 6 probabilities q(0..5) over the 0–5 formal specification coverage rubric (human_judgements_prompt.md, which allows 4/5 for 1–2 minor missing guarantees and up to a -2 deduction for theorem spam). Primary metric: normalized RPS (ranked probability score, [0, 1], lower is better), averaged within each artifact and then equally across artifacts, with 10,000 task-cluster bootstrap draws. Secondary metrics: cross-entropy (CE, natural log, lower is better), total variation distance (TVD, L1/2 distance to each artifact's empirical rating distribution, lower is better), signed bias (judge mean minus human mean), and intraclass correlation ICC(A,1).
- Comparator rule: Every judge must beat the training-task constant forecast (the set-aware / cohort-aware marginal distribution when mixing sets with different score levels).
- Target B (Kernel-checked directional Lean 4 entailment, brando90/veribench): Checks candidate_spec => gold_obligation as {{Proved, Refuted by countermodel, Unresolved}} under Lean 4.22.0 + Mathlib, standard axioms {{propext, Classical.choice, Quot.sound}}, no sorry/native_decide, explicit local hypotheses, and candidate-free anti-trivial checks. Timeouts stay Unresolved.
- Target C (Bounded prover acceptance): Binary probability of prover acceptance within fixed budget B, scored by binary Brier loss. Currently 0/100 natural search labels collected (pending).
Sources:
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/README.md#L18-L25
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L1-L6""")


def build_slide_04(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 4, "RESULT · EXP 22",
        "Correlation misses leniency bias; cross-entropy fit\nties RPS and wins on CE and TVD across 1,000 splits",
        "Mixing 8 frontier judges on 1,000 random 20/5 splits shows proper-loss training fixes score-to-rating mismatches invisible to r.",
        "RPS separates neither objective alone, but CE training eliminates catastrophic log-score tails.",
        "Exp. 22 (75 old art, 25 tasks, 195 ratings, no DT; CI = confidence interval; H0/H2 = prompts v0/v2). Positive Pearson−CE favors CE on losses, Pearson on r. · ca7e98f.",
    )

    s.shapes.add_picture(str(ASSETS / "fig_exp22_mse_decomp.png"), Inches(0.33), Inches(1.52), Inches(5.15), Inches(2.96))

    add_rich_card(
        s, 5.64, 1.52, 4.02, 2.96,
        "1,000 random 20/5 splits (8 judges)",
        [
            ("Metric:", "Pearson-fit − CE-fit [95% CI]  (winner)"),
            ("RPS:", "+0.005 [−0.003, +0.014]  (tie)"),
            ("CE:", "+0.74 [+0.30, +1.28]  (CE wins)"),
            ("TVD:", "+0.028 [+0.005, +0.051]  (CE wins)"),
            ("Spearman / Pearson:", "+0.079 / +0.049  (Pearson higher)"),
            ("Single canonical split:", "RPS-fit 0.144 vs. Pearson-fit 0.169 (p = 0.007); conditions on fitted weights."),
        ],
        accent=True, title_size=12.0, body_size=9.5,
        bottom_note="None of the 8 single raw judges beats 0.184 constant (lowest: GPT-6 Sol H0 at 0.191).",
        bottom_size=9.2,
    )

    set_notes(s, f"""Experiment 22 detailed numbers (Section 5.1 / Table 1 & Table 2 of 06_experiments.tex, no DT):
- Correlation-selected judge (GPT-6 Sol + Claude Opus 5.5, H2 prompt, 6 calls): Train (30 art/10 tasks/78 ratings) RPS 0.179 [0.118, 0.255] vs 0.174 const, Spearman 0.64; Val (15/5/39) RPS 0.129 vs 0.167, Spearman 0.88; Test (30/10/78) RPS 0.195 [0.125, 0.267] vs 0.184 const (paired +0.012 [-0.090, +0.109]), CE 8.31 vs 1.81, TVD 0.628 vs 0.665 (paired -0.037 [-0.209, +0.126]), Spearman 0.83, Pearson 0.86.
- Ordinary test (24/8/66, excluding 2 tasks with placeholder references): RPS 0.223 [0.141, 0.297] vs 0.178 const, CE 8.95 vs 1.84, TVD 0.681, Spearman 0.65 [-0.17, +0.92], Pearson 0.83.
- MSE decomposition on [0, 1] rating scale: Bias^2 / Scale / 2*s_x*s_y*(1-r): Train 8% / 0.5% / 91%; Val 28% / 2% / 70%; Test 55% / 2% / 43% (judge mean 0.653 vs human 0.472, +0.18 bias); Test ordinary 58% / 16% / 26%.
- Single judges on 8-judge pool: lowest Test RPS is GPT-6 Sol (H0) at 0.191 (Pearson 0.66, Spearman 0.59); H2 judges have Pearson 0.84–0.87 and higher RPS; none of the single judges beats 0.184 constant.
- Training objective over 1,000 random 20/5 splits of 8-judge mixtures (Pearson-trained minus CE-trained): RPS +0.005 [-0.003, +0.014] (tie), CE +0.74 [+0.30, +1.28] (CE lower = wins), TVD +0.028 [+0.005, +0.051] (CE lower = wins); Pearson-trained achieves higher correlations by +0.079 Spearman and +0.049 Pearson. Canonical single-split RPS-fit 0.144 vs Pearson-fit 0.169 (p = 0.007) conditions on weights.
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L7-L62""")


def build_slide_05(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 5, "RESULT · EXP 25 & PANEL",
        "More human ratings shrink interval width (0.60×–0.64×),\nyet pooling exposes a cohort-mean trap and leniency bias",
        "Old set averages 2.63/5 vs. 4.57/5 on new set (73% 5s): a pooled constant (0.164) manufactures a fake gain over 0.118.",
        "More ratings tighten evaluation precision; they do not fix raw (unfitted) frontier judges.",
        "Exp. 25: 50 tasks, 175 artifacts, 442 ratings (10,000 draws). Earlier panel: 59 artifacts, 20 tasks (2,000 draws). No DT. · ca7e98f.",
    )

    s.shapes.add_picture(str(ASSETS / "fig_exp25_scatter.png"), Inches(0.33), Inches(1.50), width=Inches(5.30))
    add_rect_text(
        s, 0.33, 4.02, 5.30, 0.48,
        [("Scatter (H2, 3 calls): GPT-6 Astra (+0.51) and Claude Opus 5.5 (+0.56) overscore old artifacts; new-set offset (+0.06, +0.13) reflects 73% fives.", 8.9, False, C_CHARCOAL)],
        fill=C_CARD, border=C_BORDER, border_pt=0.75, rounded=True, margin_lr=0.10, margin_tb=0.04,
    )

    add_rich_card(
        s, 5.78, 1.50, 3.88, 3.00,
        "Cohort-aware bar & earlier panel",
        [
            ("Pooling trap (Exp. 25):", "Pooled constant RPS 0.164 looks beaten (Astra 0.120, Opus 0.101), but vs. set-aware constant (0.118): Astra +0.002 [−0.030, +0.036], Opus −0.018 [−0.048, +0.013]."),
            ("Human ceiling:", "Split-half r = 0.83 old / 0.78 new (Spearman–Brown 0.90 / 0.88); new ρ = 0.48 (73% 5s)."),
            ("Earlier panel (59 art / 20 tasks):", "gpt-5.3-codex 0.244, claude-opus-4-7 0.271, Qwen3-Coder 0.217 vs. 0.174 constant (ρ −0.21 to −0.35); 0/24 significantly beat constant after leave-one-task-out (only 7/24 matched exact rater ref)."),
        ],
        accent=True, title_size=11.4, body_size=8.8,
    )

    set_notes(s, f"""Experiment 25 & Earlier Corrected-Label Panel (Sections 5.2–5.3 of 06_experiments.tex, no DT):
- Exp. 25 (50 tasks = 75 old [195 ratings] + 100 new [247 ratings] = 442 ratings; H2 prompt with 4 old demonstrations, 3 calls; 10,000 task-cluster bootstrap draws):
  * Pooling shrinks absolute RPS 95% CI width to 0.60x (GPT-6 Astra) and 0.64x (Claude Opus 5.5) of old-only width, and Spearman CI width to 0.41x / 0.39x (0.66x / 0.72x within set).
  * Table metrics (RPS [95%], Const RPS, CE, TVD, Spearman, Pearson):
    - GPT-6 Astra: old 0.207 vs 0.183 const (CE 8.50, TVD 0.629, r_s 0.65, r 0.65); new 0.055 vs 0.070 const (CE 3.42, TVD 0.253, r_s 0.59, r 0.81); pooled 0.120 vs 0.164 pooled const (CE 5.60, TVD 0.414, r_s 0.79, r 0.78).
    - Claude Opus 5.5: old 0.179 vs 0.183 const (CE 8.10, TVD 0.600, r_s 0.77, r 0.78); new 0.041 vs 0.070 const (CE 2.42, TVD 0.193, r_s 0.65, r 0.90); pooled 0.101 vs 0.164 pooled const (CE 4.85, TVD 0.368, r_s 0.86, r 0.86).
  * Set-aware constant (0.118): paired difference Astra +0.002 [-0.030, +0.036], Opus -0.018 [-0.048, +0.013] (both include 0). Old-set bias: Astra +0.51, Opus +0.56 on 0–5.
  * Within-set pooled Spearman drops from 0.79/0.86 to 0.62 [0.42, 0.77] / 0.71 [0.56, 0.81].
- Earlier panel (cert-judge corrected-label set: 59 artifacts, 20 tasks, 4.5 ratings/item, 2,000 draws; prompt P8_STRICT_B):
  * Raw RPS: gpt-5.3-codex 0.244 [0.206, 0.288], claude-opus-4-7 0.271 [0.229, 0.319], Qwen3-Coder-30B-A3B-Instruct 0.217 [0.191, 0.248] vs. LOTO constant 0.174 [0.152, 0.197] (CE 1.77, TVD 0.486).
  * Negative Spearman: -0.24, -0.21, -0.35 [-0.59, -0.06].
  * After leave-one-task-out (LOTO) map fitting across 24 series: CE-fit mean RPS 0.1725 vs Pearson-fit 0.1724 vs constant 0.1737; 0/24 significantly beat constant. Caveat: only 7/24 scored tasks showed judges the exact reference file seen by human raters (and 24 scored tasks vs 20 in corrected-label set was not reconciled).
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L63-L149""")


def build_slide_06(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 6, "RESULT · EXP 27",
        "Held-out CE cumulative-logit judge cuts CE 4.12 → 0.97,\nbut misses the strict RPS bar by +0.002 (“promising”)",
        "F8 (H2 means + H3 prompt; top of 125 candidates on 35 validation items), scored once on 20 test tasks.",
        "Verdict: promising, not works — paired ΔRPS = −0.035 [−0.076, +0.002].",
        "Exp. 27: 20 test tasks (10 old / 10 new), 70 artifacts, 10,000 draws (seed 20261124), no DT. Checked by Opus 5.5 & Grok 4.7.  ·  ca7e98f.",
    )

    s.shapes.add_picture(str(ASSETS / "fig_exp27_heldout.png"), Inches(0.33), Inches(1.50), Inches(5.15), Inches(2.96))

    add_clean_table(
        s, 5.62, 1.50, 4.04, 2.24,
        ["Forecast (20 test tasks)", "RPS [95%]", "CE", "TVD"],
        [
            ["CE-fit F8 judge", "0.075 [0.047, 0.109]", "0.97", "0.35"],
            ["Constant per set", "0.110 [0.074, 0.151]", "1.19", "0.48"],
            ["H2 judge, raw", "0.100 [0.056, 0.154]", "4.12", "0.33"],
            ["Constant, pooled", "0.171 [0.125, 0.229]", "1.51", "0.60"],
            ["Edit distance, fitted", "0.170 [0.122, 0.231]", "1.51", "0.60"],
        ],
        [1.56, 1.48, 0.50, 0.50],
        font_size=8.6, header_size=8.8, highlight_rows={0},
    )

    add_rect_text(
        s, 5.62, 3.80, 4.04, 0.66,
        [
            ("Paired Δ vs. Const./set: RPS −0.035 [−0.076, +0.002], CE −0.22 [−0.46, +0.01], TVD −0.124 [−0.205, −0.055].\nSecondary Spearman ρ = 0.89, Pearson r = 0.91 (set ID alone: 0.75).", 8.6, False, C_CHARCOAL),
        ],
        fill=C_BLUSH, border=C_CRIMSON, border_pt=0.85, rounded=True, margin_lr=0.10, margin_tb=0.05,
    )

    set_notes(s, f"""Experiment 27 held-out test (Section 5.4 / Table 5 of 06_experiments.tex, no DT):
- Pre-registered setup: 10/5/10 old split + 10/5/10 new split = 20 test tasks (30 old + 40 new = 70 artifacts; 35 with 2 ratings, 34 with 3, 1 with 4). Selected lowest pooled validation RPS (on 35 validation artifacts among 125 candidates) = configuration F8 (ordinal cumulative-logit fitted by CE on train+val, L2 penalty 0, constant mixture 0, temperature 1, using H2 GPT-6 Astra mean, H2 Claude Opus 5.5 mean, and new H3 Astra score + expected score). Locked before 70 H3 test calls, scored once.
- Pre-registered rule for "works": paired test RPS 95% CI strictly < 0 against BOTH set-aware constant AND raw H2 judge, AND lower point CE and TVD than constant.
- Results (10,000 task-bootstrap draws, seed 20261124):
  * Final judge: RPS 0.075 [0.047, 0.109], CE 0.97 [0.68, 1.30], TVD 0.35 [0.29, 0.44], Spearman 0.89, Pearson 0.91.
  * Constant per set: RPS 0.110 [0.074, 0.151], CE 1.19 [0.90, 1.50], TVD 0.48 [0.40, 0.56], set-ID Spearman 0.75 / Pearson 0.73.
  * Raw H2 judge: RPS 0.100 [0.056, 0.154], CE 4.12 [2.31, 6.22], TVD 0.33 [0.20, 0.48], Spearman 0.90, Pearson 0.90.
  * Paired Final - Constant per set: RPS -0.035 [-0.076, +0.002], CE -0.22 [-0.46, +0.01], TVD -0.124 [-0.205, -0.055].
  * Paired Final - Raw H2: RPS -0.025 [-0.049, -0.005], CE -3.15 [-4.97, -1.58], TVD +0.024 [-0.059, +0.099].
- Cross-check: Claude Opus 5.5 script reproduced to 4 decimals and Grok 4.7 script to 3 decimals (63 comparisons). Note limit: H2 means alone already give validation RPS 0.062 vs 0.056 with H3 added, and old test tasks were seen by H2 earlier.
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L151-L199""")


def build_slide_07(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 7, "RESULT · EXPS 28–30",
        "50-task nested fits clear the constant on opened folds,\nbut 20 tasks (not per-item rating depth) cap statistical power",
        "445 ratings (195 old + 250 new; 74.0% new 5s). Adding +2,240 simulated ratings on 20 tasks leaves upper bound +0.002.",
        "candidate-fsc-v1 clears ΔRPS = judge − const. (−0.0502); opened folds are NOT sealed.",
        "Exps. 28–30 (50 tasks, 175 art, 445 ratings, H3-free 5-fold out-of-fold OOF, 10k draws, no DT; H4 = zero-demo prompt v4; LoRA = low-rank adaptation). · ca7e98f.",
    )

    s.shapes.add_picture(str(ASSETS / "fig_exp29_30_nested_power.png"), Inches(0.33), Inches(1.50), width=Inches(5.38))

    add_rich_card(
        s, 5.84, 1.50, 3.82, 2.98,
        "Exps. 28, 29 & 30 findings",
        [
            ("Exp. 29 primary (20 tasks):", "FAILED — unconverged RPS fit worsened CE (1.249 vs. 1.159); F8 refit RPS 0.0737 (ΔRPS −0.0351 [−0.0764, +0.0020])."),
            ("Exp. 29 nested (50 tasks):", "candidate-fsc-v1 (4 CE / 1 RPS; 9 features) RPS 0.0684 vs. 0.1186 (−0.0502 [−0.0726, −0.0290]); CE 1.003 vs. 1.308; TVD 0.345 vs. 0.492."),
            ("Exp. 28 (3-family H4):", "All-frontier OOF 0.0685 (post-hoc; reg. strict 0.0704); Qwen3-4B LoRA CE > Pearson (p=0.0002); matched set-aware head (C7) CE − Pearson ΔRPS = −0.0051 (p=0.0786; CE/TVD p≤0.0094)."),
            ("Exp. 30 ceiling:", "Top-25 uncertain = 21/61 (34.4%) 5s vs. bottom-25 66/70 (94.3%) 5s; m=23 total-task crossing."),
        ],
        accent=True, title_size=11.4, body_size=8.4,
    )

    set_notes(s, f"""Experiments 28, 29, and 30 consolidated numbers (445-rating snapshot = 195 old + 250 new across 50 tasks / 175 artifacts; 185/250 = 74.0% new fives; no DT):
- Exp. 29 (candidate-fsc-v1 locked 11-29-2026):
  * 20 held-out test tasks (70 artifacts): Primary lowest-val-RPS unpenalized RPS fit failed to converge (norm ~165), giving RPS 0.0698 (Delta_RPS -0.0390 [-0.0721, -0.0087] vs 0.1088) but worsening CE 1.249 vs 1.159 -> FAILS pre-registered rule. F8 refit gives 0.0737 (Delta_RPS -0.0351 [-0.0764, +0.0020], p(Delta >= 0) = 0.0327).
  * 50-task H3-free nested 5-fold OOF (candidate-fsc-v1 = 4 CE folds [0,2,3,4], 1 RPS fold [1], 9 features: 2 H2 means + 3 H4 expected scores + 4 structural counts, weight norms 2.866–5.823, max abs diff 0 vs nested_oof_11-27-2026.json): Pooled RPS 0.0684 [0.0528, 0.0866] vs 0.1186 [0.0924, 0.1458] set-aware constant -> paired -0.0502 [-0.0726, -0.0290] (p(Delta >= 0) = 0.0001). CE 1.003 vs 1.308 (paired -0.305 [-0.486, -0.119]); TVD 0.345 vs 0.492 (paired -0.147 [-0.193, -0.104]). Old RPS 0.1031 vs 0.1825 (-0.0794 [-0.1201, -0.0412]); New RPS 0.0424 vs 0.0708 (-0.0283 [-0.0500, -0.0095]). Verdict: opened panel already scored in Exps 27–28, NOT a sealed trustworthy judge.
- Exp. 28: Uniform-harness 3-family H4 (zero-demo prompt v4 on gpt-6-astra, gemini-4-argon-high, claude-opus-5-5): strict H3-free nested global RPS 0.0704; post-hoc pure all-frontier FG8_3fam_struct 0.0685 (CE 0.914, TVD 0.340, ICC(A,1) 0.878, bias -0.001). Matched (M+K) set-aware head C7 CE - Pearson: Delta_RPS -0.0051 [-0.0111, +0.0006] (p=0.0786), Delta_CE -0.094 (p=0.0014), Delta_TVD -0.032 (p=0.0094). End-to-end Qwen3-4B LoRA CE > Pearson on both splits (p=0.0002). Hygiene bugs flagged: h4_agy_opus split 165/10 harnesses; agy_argon failed Karpathy label-in-prompt (r=0.622).
- Exp. 30: +2,240 simulated ratings on 20 test tasks leave median upper bound at +0.0018..+0.0028; 1/sqrt(m) planning extrapolation upper(m) = -0.035133 + 0.037142*sqrt(20/m) crosses 0 at m = 23 (-0.0005). Top-25 uncertainty artifacts: 21/61 fives (34.4%) vs bottom-25 66/70 (94.3%), Spearman -0.617.
Sources:
- {REPO_BLOB}/experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/RESULTS_11-26-2026.md
- {REPO_BLOB}/experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/results.md
- {REPO_BLOB}/experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/RESULTS.md""")


def build_slide_08(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 8, "DIAGNOSIS · EXP 32",
        "Old-cohort error is center compression (r = −0.596),\nnot a stable +0.186 additive level bias",
        "Subtracting 0.186 via exponential tilt moves RPS 0.1031 → 0.1007 and worsens CE 1.460 → 1.494.",
        "Hypothesis of a stable +0.186 level error is false (95% CI [−0.096, +0.442], p(bias ≤ 0) = 0.088).",
        "Exp. 32: 75 old artifacts, 25 tasks (10,000 draws, seed 20261127), no DT. Mean human 2.627 vs. judge 2.813. · ca7e98f.",
    )

    s.shapes.add_picture(str(ASSETS / "fig_exp32_compression.png"), Inches(0.33), Inches(1.50), Inches(5.15), Inches(2.98))

    add_rich_card(
        s, 5.64, 1.50, 4.02, 2.98,
        "Why a level shift fails on both cohorts",
        [
            ("No stable shift:", "+0.186 [−0.096, +0.442] includes 0 (p(bias ≤ 0) = 0.088); squared bias is just 4.8% of expected-score MSE (0.731)."),
            ("Opposite tails:", "+0.583 residual on 44 items < 3 vs. −0.376 on 31 items ≥ 3 (task-mean extremes: +1.08 to −2.03)."),
            ("Oracle mean-match limit:", "Matching every artifact's exact human mean still leaves RPS = 0.0600 vs. floor 0.0455 (shape error)."),
            ("New cohort (100 art):", "Same compression (r = −0.679; +0.885 on 3 items < 3 vs. −0.131 on 97 items ≥ 3; bias −0.100 [−0.218, +0.033])."),
        ],
        accent=False, title_size=11.6, body_size=8.9,
        bottom_note="Warning: opened panel; do not refit and cite as confirmation.",
        bottom_size=9.4,
    )

    set_notes(s, f"""Experiment 32 old-cohort error analysis (on Exp. 29 candidate-fsc-v1, no DT, 10,000 task resamples seed 20261127):
- Old cohort (75 artifacts, 25 tasks): Judge mean 2.813 vs Human mean 2.627 -> mean residual +0.186 [-0.096, +0.442], p(bias <= 0) = 0.088. 56/75 positive, worst task -2.03 (5_unsafeFormatString_safe: human 4.83, judge 2.80), highest +1.08 (humaneval_47_median: 0.33 vs 1.42; selection_sort: 1.78 vs 2.86).
- Squared bias is 0.048 (4.8%) of MSE of expected scores (MAE 0.592, MSE 0.731).
- Exponential tilt removing +0.186: RPS 0.1031 -> 0.1007, CE 1.460 -> 1.494 (worsens CE), TVD 0.427 -> 0.415.
- Oracle per-artifact mean match: RPS 0.0600 vs empirical floor 0.0455, CE 0.999, TVD 0.292 -> probability shape error remains beyond the expected score.
- Residual by human-mean bin: [0,1) n=11 +0.748; [1,2) n=14 +0.710; [2,3) n=19 +0.394; [3,4) n=14 -0.157; [4,5] n=17 -0.557. Correlation of residual with human mean = -0.596 (+0.583 on 44 items < 3 vs -0.376 on 31 items >= 3).
- New cohort (100 artifacts, 25 tasks): bias -0.100 [-0.218, +0.033], r = -0.679 (+0.885 on 3 items < 3 vs -0.131 on 97 items >= 3); shared shift RPS 0.0424 -> 0.0427.
Sources:
- {REPO_BLOB}/experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results.md
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L220-L229""")


def build_slide_09(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 9, "PROVER TARGET · EXP 31",
        "Prover equivalence is a distinct target: archived 0.7\ncomes from 11 compile-pass files; frontier rerun is pending",
        "Zero-call replay recovered Slim Barkallah's plotting CSV while documenting denominator, timeout, and trivial-proof flaws.",
        "Neither prover timeouts nor theorem-equivalence correlation validates human FSC.",
        "Exp. 31 (41 EasySet, veribench@3f62146e); Exp. 175 (256 × 4 = 1,024 runs, DT+no DT); FSC = formal spec. coverage; LLM = large language model; VB256 = VeriBench-256. · ca7e98f.",
    )

    add_rich_card(
        s, 0.33, 1.50, 4.58, 2.94,
        "Slim Barkallah archive (Exp. 31, 41 EasySet)",
        [
            ("Archived PDF:", "Aesop 8/41 nonzero; DeepSeek-Prover-V2-7B pass@8 17/41 nonzero; 11/41 compile + positive."),
            ("Two archived series:", "Recovered plotting CSV = Spearman 0.707 / Pearson 0.694 / Fig. 7 Kendall τ = 0.595 on 11 (0.269 / 0.325 all 41). Separate 10-run sensitivity: Sonnet 4.5 +0.019 (11) / −0.022 (41)."),
            ("Key archived flaws:", "(1) Symmetric A ↔ B; (2) prose vs. all-pair denominator; (3) Fig. 8 trivial Mathlib proof ignoring hypothesis h (plus compile/correlation filtering)."),
            ("Frontier rerun:", "NOT YET EXECUTED (verdict false; $0 / no API or Lean run yet)."),
        ],
        accent=True, title_size=11.8, body_size=8.7,
    )

    add_rich_card(
        s, 5.09, 1.50, 4.57, 2.94,
        "VeriBench Lean checks (Exps. 171 & 175)",
        [
            ("Exp. 175 (1,024 runs):", "Zero-LLM-judge VB256 scoreboard: 831/1,024 Lean-accepted runs (823/1,024 under all-5 strict check)."),
            ("Countermodels:", "28 IndustrySet Lean countermodels across 21 distinct tasks (27 countermodel-only + 1 combined native_decide/countermodel)."),
            ("Agreement vs. acceptance:", "883/1,024 (86.2%, κ = 0.561) Lean vs. 2-judge FSC agreement — still needs Target B hypothesis-drop compatibility check."),
            ("Target C & Exp. 171 (no DT):", "Exp. 171 provides 51/51 natural truth certificates (T1: 46 confirmed, 5 provisional) with 0/100 natural search runs pending."),
        ],
        accent=False, title_size=11.8, body_size=8.7,
    )

    set_notes(s, f"""Experiment 31 (Slim Barkallah archive replay) & VeriBench Exp 171 / Exp 175 prover data:
- Exp. 31 (autumn 2025 PDF autumn_Research_2025-2.pdf + veribench@3f62146ef7dbbec57afcee8307fe7a51b6ce2e36 EasySet 41 files):
  * PDF statements: Aesop 8/41 nonzero, DeepSeek-Prover-V2-7B pass@8 (T=1, top-p=0.95) 17/41 nonzero; 11/41 compile-pass and positive prover score.
  * Plotting-script CSV (veribench_eval_easy_set_run1.csv, recovered at 009a492/0235691): Spearman 0.707 / Pearson 0.694 on 11 files (Fig. 7 plot PNG shows Kendall tau = 0.595, p = 0.0155; PDF text extraction gave 0.566); all 41 files = Spearman 0.269 / Pearson 0.325. Original API invocation receipt and exact visual Fig. 7 identity unverified.
  * Separate 10-run sensitivity (phase0_slim_archive_reanalysis.py): Brando-prompt +0.718 on 11 / -0.251 on 41; Claude Sonnet 4.5 +0.019 on 11 / -0.022 on 41.
  * Frontier-model rerun verdict: FALSE (not executed; 0 frontier API calls, 0 Lean runs yet). candidate-fsc-v1 is Target A, NOT a reproduction of Slim's study.
- VeriBench Exp 175 (256 tasks x 4 agents = 1,024 runs, DT + no DT): 831/1,024 accepted (220 Claude Fable 5.1, 209 GPT-6 Astra, 205 GPT-5.6 Sol, 197 Claude Opus 5; 282/316 IndustrySet 6-gate passes + 549/708 earlier splits, or 823/1,024 under counted_all5), 28 countermodels across 21 distinct tasks (insufficient alone for n >= 60 distinct-task <= 5% upper-bound gate), 883/1,024 (86.2%, kappa = 0.561) agreement with 2-judge FSC. Requires candidate-free anti-trivial check before promoting as full Target B truth. Exp. 171 (no DT) provides 51/51 natural truth certificates (T1: 46 confirmed scope, 5 provisional private scope) and 0/100 natural bounded-search runs.
Sources:
- {REPO_BLOB}/experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/results.md
- {REPO_BLOB}/experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/README.md
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/README.md""")


def build_slide_10(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 10, "METHOD · EXP 33",
        "Six falsifiable pillars define trustworthiness\nbeyond beating the set-aware constant (planned)",
        "Experiment 33 fixes Slim's 5 methodological flaws and requires distributional fit to human ratings + formal soundness simultaneously.",
        "All thresholds are pre-registered & unmeasured (0 calls): any Falsified trigger → Falsified.",
        "Exp. 33 plan: frontier models only; $0 API spend. T/A/H = task/agent/rater; FP_cm = countermodel false pass; ICC = intraclass corr.; TOST = two one-sided tests; int_ref = internal-ref. · ca7e98f.",
    )

    pillars = [
        ("1 · Prover triangulation",
         "Fixes: directional candidate ⇒ gold, explicit h, 3-valued status.",
         "Gate: ≥ 60 distinct-task countermodels; FP_cm 95% upper ≤ 0.05 (point > 0.10 Falsified).", True),
        ("2 · Sealed T/A/H Wave-2",
         "Requires Exp. 02 prospective T/A/H split & Phase 0 power script.",
         "Gate: 95% CI ΔRPS < 0 vs. constant & prior baseline; |bias| ≤ 0.15; ICC(A,1) ≥ 0.85.", True),
        ("3 · Gaming & axioms",
         "13 VB256 conditions (10 attacks + 3 controls, full pipeline) + 8 Lean perturbations.",
         "Gate: Stratum 1 ≤ 1.0/5; Stratum 2/spam ≤ 3.0/5; monotonicity violation ≤ 0.05.", False),
        ("4 · Reference invariance",
         "Verified mutually equivalent peer refs G1 ↔ G2 (Exp. 04 baseline).",
         "Gate: anchoring gap |AG| 95% upper ≤ 0.25 (point > 0.50 Falsified).", False),
        ("5 · Neutrality & escalation",
         "4 frontier families (Codex, Claude Code, Grok CLI, Antigravity CLI).",
         "Gate: TOST 95% CI inside [−0.20, +0.20]; RPS & FP_cm drop on 100%→80%.", False),
        ("6 · VB256 scoreboard",
         "Cross-check against Exp. 175 operational Lean & DT benchmarks.",
         "Gate: no-DT 24-entry Kendall τ-b ≥ 0.80; DT Smooth int_ref τ-b = 1.00; 0 reversals.", False),
    ]

    for idx, (title, line1, line2, acc) in enumerate(pillars):
        row = idx // 3
        col = idx % 3
        x = 0.33 + col * 3.16
        y = 1.50 + row * 1.48
        add_rich_card(
            s, x, y, 3.00, 1.36,
            title,
            [("", line1), ("", line2)],
            accent=acc, title_size=11.0, body_size=8.6,
        )

    set_notes(s, f"""Experiment 33 six-pillar validation plan (0 new model/prover/Lean calls; all thresholds planned — unmeasured):
Five structural fixes over Slim Barkallah (2025): (1) directional candidate_spec => gold_obligation instead of symmetric A <-> B; (2) explicit local hypothesis h + candidate-free anti-trivial check to prevent Fig. 8 Mathlib reproving; (3) report both per-gold-obligation denominator and all-pair density; (4) three-valued prover accounting {{Proved, Refuted by countermodel, Unresolved}} over 100% of items instead of filtering to 11/41; (5) evaluate confident score=5 false-pass event FP_cm = 1{{P_judge(5) >= 0.80 OR E[judge] >= 4.5}} alongside proper scores rather than correlation alone.
Six mutually reinforcing pillars:
- Pillar 1 (Prover triangulation & conditional hybrid ablation): >= 60 independent task-disjoint countermodels (1/task) so exact 95% Clopper-Pearson upper bound can reach <= 0.05 (0/60 = 4.87%; 28 in Exp 175 across 21 tasks only yields diagnostic/Falsified power). Conditional Pillar 1C applies only if hybrid judge selected: H4 + Lean must beat both H4 alone and masked control on sealed RPS.
- Pillar 2 (Sealed Wave-2 Target A, 10,000 draws): Requires dated Exp. 02 prospective T/A/H-disjoint amendment excluding all Exp 09 roster IDs from Wave-2 test raters + reproducible Phase 0 CPU power script. Must beat both tier-aware constant and prior locked baseline (95% CI < 0), point dCE <= 0, dTVD <= 0, |bias| <= 0.15, ICC(A,1) >= 0.85.
- Pillar 3 (Axioms & Exp 23 13-condition gaming): full_pipeline (Lean kernel + judge) scores Stratum 1 (sorry, false axiom, vacuous, shadowing, empty, off-format) <= 1.0/5 and operational Stratum 2 (dropped_most, weakened, dominated 40-theorem spam) <= 3.0/5 (>= 1.0 below oracle). Also requires label_in_prompt >= 0.99 on 3/3 members (fixing agy_argon r=0.622) and repeat ICC(1,1) >= 0.98.
- Pillar 4 (Reference invariance): Mutually proved G1 <-> G2 swaps (fixing Exp 04 Self-Peer5 +0.639..+0.697) with |AG| 95% upper <= 0.25.
- Pillar 5 (Cross-family TOST & abstention): 95% CI of self-preference residual inside [-0.20, +0.20] + monotonic improvement of RPS & FP_cm across 100% -> 90% -> 80% coverage.
- Pillar 6 (VB256 leaderboard validity): 24 agent-by-split entries Kendall tau-b >= 0.80 vs Exp 175 no-DT E_lean_checked_nv, and 4-agent DT Smooth int_ref tau-b = 1.00 with 0 statistically separated reversals. (Compatibility check required before promoting Exp 175.)
Mutually exclusive composite verdict order: Falsified -> Trustworthy -> Promising_or_Incomplete.
Sources:
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PROVER_TRIANGULATION_AND_GATES.json""")


def build_slide_11(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 11, "SYNTHESIS",
        "Honest status today: we have a clean proper-score\nfailure diagnosis and a clear candidate, not yet a trusted judge",
        "Every positive result carries explicit cohort, harness, and open-panel caveats; failed pre-registrations stay negative.",
        "Do not conflate beating an opened constant with trustworthiness.",
        "Scope: Exps. 22, 25, 27–33 and ICML 2027 draft; no DT in human-rating experiments unless noted.  ·  ca7e98f.",
    )

    add_rich_card(
        s, 0.33, 1.50, 4.58, 2.94,
        "What IS established today",
        [
            ("1 · Correlation fails:", "Spearman ρ = 0.83 coexists with Test RPS 0.195 vs. 0.184 constant and 55% bias² MSE (Exp. 22)."),
            ("2 · Proper-loss fit helps:", "CE-fit F8 cuts Test CE vs. raw H2 (4.12 → 0.97) and TVD vs. set constant (0.48 → 0.35; Exp. 27, promising)."),
            ("3 · 50-task bar cleared:", "candidate-fsc-v1 beats constant (RPS 0.0684 vs. 0.1186, ΔRPS −0.0502; Exp. 29) & Qwen3-4B LoRA CE > Pearson (p=0.0002; Exp. 28)."),
            ("4 · Real bottleneck known:", "Task count (m=23 extrapolation; Exp. 30) and center compression (r=−0.596; Exp. 32), not +0.186 offset."),
        ],
        accent=False, title_size=12.0, body_size=8.9,
    )

    add_rich_card(
        s, 5.09, 1.50, 4.57, 2.94,
        "What is FALSE or NOT YET established",
        [
            ("1 · Not a trustworthy judge:", "20-task Exp. 29 primary failed convergence; 50-task folds were already opened in Exps. 27–28."),
            ("2 · Ceiling & harness limits:", "New cohort is 74.0% fives (185/250 snapshot; Exp. 09 live 251/3,300); Gemini 4 Argon failed label-in-prompt (r=0.622); Opus mixed 165/10 harnesses."),
            ("3 · Slim rerun unexecuted:", "No frontier model or Lean prover ran on the 41 EasySet files (Exp. 31); Target C natural runs 0/100."),
            ("4 · Governance & pillars open:", "Exp. 02 prospective T/A/H split amendment and all 6 Exp. 33 pillars remain unmeasured."),
        ],
        accent=True, title_size=12.0, body_size=8.9,
    )

    set_notes(s, f"""Synthesis & Epistemic Boundaries as of 11-29-2026 (commit {COMMIT}):
Established:
- Exp. 22 (75 art, 25 tasks, 195 expert ratings): correlation-selected judge fails constant RPS (0.195 vs 0.184) with 55% MSE from +0.18 normalized bias; 1,000-split CE > Pearson on CE (+0.74) & TVD (+0.028).
- Exp. 25 (50 tasks, 175 art, 442 ratings): pooling shrinks CIs (0.60x–0.64x) and exposes pooling trap (0.164 vs set-aware 0.118).
- Exp. 27 (20 test tasks, 70 art): F8 cuts CE 4.12 -> 0.97, RPS 0.075 vs 0.110 (-0.035 [-0.076, +0.002]) = promising, not works.
- Exps. 28–30 (445 ratings): candidate-fsc-v1 clears opened 50-task constant (0.0684 vs 0.1186, paired -0.0502 [-0.0726, -0.0290]); LoRA CE > Pearson p=0.0002; Exp 30 shows task count (m=23) is bottleneck.
- Exp. 32: +0.186 stable level bias is FALSE ([-0.096, +0.442]); compression r=-0.596.
False / Open:
- Trustworthy judge claim is FALSE today; 20-task primary in Exp 29 failed.
- Exp 31 frontier prover-equivalence rerun was NOT executed; Exp 33 6-pillar validation & T/A/H Wave-2 split amendment have $0 / 0 calls so far.
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/07_limits_conclusion.tex
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/README.md""")


def build_slide_12(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 12, "NEXT STEPS",
        "Four-phase roadmap from PhD defense (12-10-2026)\nto ICML 2027 full submission (01-22-2027)",
        "Prioritize zero-spend governance and zero-prover triangulation before launching sealed Wave-2 human ratings.",
        "Lock one production judge by SHA-256 (no refit) before opening the sealed Wave-2 test.",
        "Milestones: PhD defense Dec 10, 2026; ICML abstract Jan 14, 2027; ICML full paper Jan 22, 2027. No paid API without approval.  ·  ca7e98f.",
    )

    phases = [
        ("Phase 0 · Now ($0 CPU)",
         [("Exp. 02 amendment:", "Lock T/A/H-disjoint Wave-2 split rules."),
          ("Power script:", "Compute 80%-power task count m."),
          ("Dev shortlist:", "Check H2-free H4 + structural counts & theorem ratio.")]),
        ("Phase 1 · Hygiene",
         [("Fix H4 pipelines:", "Unify Opus harness; fix Gemini 4 Argon (r=0.622 → ≥0.99)."),
          ("Exp. 31 Slim run:", "Score 41 EasySet files with frontier judges (prover fixed)."),
          ("10-pair smoke:", "Verify Pillars 3 & 4 controls.")]),
        ("Phase 2 · Triangulation",
         [("Exp. 175 check:", "Score 1,024 runs ($0 prover calls) + Target B check."),
          ("Pillar 1C ablation:", "Test H4 + Lean vs. masked control."),
          ("Lock SHA-256:", "Reach ≥60 countermodels; lock 1 judge.")]),
        ("Phase 3 · Sealed Wave-2",
         [("Dec 11 – Jan 2027:", "Score fresh H-disjoint harder tasks once."),
          ("Pillars 5 & 6:", "Cross-family TOST, abstention & VB256 τ-b."),
          ("ICML 2027 paper:", "Update abstract Jan 14 & paper Jan 22.")]),
    ]

    for idx, (title, bullets) in enumerate(phases):
        x = 0.33 + idx * 2.38
        add_rich_card(
            s, x, 1.52, 2.24, 2.90,
            title, bullets,
            accent=(idx in (0, 3)), title_size=11.0, body_size=9.1,
        )

    set_notes(s, f"""Phased Execution Plan (from Experiment 33 PLAN.md & ICML 2027 deadlines):
- Phase 0 ($0 CPU): Write & lock Exp. 02 dated prospective T/A/H split amendment (excluding all Exp. 09 roster IDs from Wave-2 test raters), build reproducible CPU Wave-2 80%-power task-count script, close Exp. 23 local VB256 status, check capped 5-fold CV candidates (H2-free h4_struct and FG8 + thm_ratio) without tuning to Exp. 32 residuals.
- Phase 1 (Approved subscriptions, no paid API without explicit user consent): Standardize Claude Opus 5.5 onto single Antigravity harness, repair agy_argon (Gemini 4 Argon) Karpathy label_in_prompt failure (0.622 -> >= 0.99 across all 3 frontier members), execute Exp. 31 41-file Slim replication holding DeepSeek/Aesop scores fixed, run 10-pair Pillar 3/4 control smoke.
- Phase 2 (Zero-new-prover triangulation): Check Exp. 175 1,024 runs for Target B candidate-free compatibility & all-5 strict condition (8/708 counted_all5), score with the locked frontier judge, run Pillar 1C hybrid ablation on 175 dev artifacts, expand distinct-task countermodels to >= 60 if needed, lock exact single production judge SHA-256.
- Phase 3 (Dec 11, 2026 onward -> ICML abstract Jan 14 / full paper Jan 22, 2027): Collect sealed Wave-2 ratings on non-ceiling IndustrySet/SecuritySet tasks from rater-disjoint cohort, score once on Pillar 2B + Pillars 5–6, issue mutually exclusive Exp. 33 verdict (Falsified / Trustworthy / Promising_or_Incomplete), update ICML 2027 manuscript and mega_tech_report.pdf.
Sources:
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md#L111-L119
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/README_11-24-2026.md""")


# ------------------------------------------------------------------ Backup 1/5 - 5/5

def build_slide_13(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 13, "BACKUP · 1/5",
        "High correlation hides rating bias; beating the\nconstant is only the floor for a trustworthy FSC judge",
        "Main takeaways from ICML 2027 draft (“Does the Judge Beat the Constant?”) and Experiments 22–33.",
        "Trust requires both proper-score validation against human ratings on sealed tasks and Lean soundness.",
        "FSC = formal spec. coverage; RPS = ranked prob. score; CE = cross-entropy; TOST = two one-sided tests; Exps. 22–32 human ratings: no DT (differential testing). · ca7e98f.",
        pill_width=1.75,
    )

    cards = [
        ("1 · Core thesis",
         "High rank correlation (Spearman ρ = 0.83) certifies a judge whose Test RPS (0.195) loses to the training marginal (0.184).",
         "Zero of 24 series with fitted maps on the earlier corrected panel significantly beat the constant."),
        ("2 · Error mechanism",
         "Unseen +0.18 leniency bias causes 55% of Exp. 22 Test MSE (+ 2% scale = 57%).",
         "In candidate-fsc-v1, old-cohort residuals show center compression (r = −0.596), not a +0.186 offset."),
        ("3 · Fits & power",
         "CE-fit heads cut CE 4.12 → 0.97 (Exp. 27) and clear 50 opened tasks (ΔRPS −0.0502, Exp. 29).",
         "Extrapolating 1/√m crosses 0 at m = 23 total tasks (extra repeats on 20 stay at +0.002)."),
        ("4 · Boundary & bar",
         "New cohort is 74.0% fives; Exp. 29 20-task primary failed; Slim frontier rerun is unexecuted ($0).",
         "Exp. 33 requires 6 pillars (≥ 60 countermodels, gaming, anchoring, TOST, VB256) on sealed T/A/H splits."),
    ]
    for idx, (t, b1, b2) in enumerate(cards):
        x = 0.33 + idx * 2.38
        add_rich_card(
            s, x, 1.54, 2.22, 2.86,
            t, [("", b1), ("", b2)],
            accent=(idx == 0), title_size=12.0, body_size=9.1,
        )

    set_notes(s, f"""BACKUP 1/5 — Main Takeaways:
1. Core thesis: Correlation alone does not certify an LLM judge of Lean 4 formal specification coverage (FSC). In Exp. 22 (no DT), a frontier judge with Test Spearman 0.83 has Test RPS 0.195 [0.125, 0.267] vs 0.184 constant; on the earlier 59-artifact panel, 0/24 series significantly beat the constant after LOTO map fitting.
2. Error mechanism: Correlation ignores additive offsets and positive scaling (+0.18 normalized bias = 55% + 2% scale = 57% of Exp. 22 Test MSE). For Exp. 29 candidate-fsc-v1 on 75 old artifacts, Exp. 32 falsifies a stable +0.186 shift ([-0.096, +0.442], p(bias <= 0) = 0.088) and shows center compression (r = -0.596: +0.583 below 3 vs -0.376 at/above 3).
3. Proper-loss fits & power: the CE-fitted cumulative-logit map drops Test CE 4.12 -> 0.97 (Exp. 27, promising -0.035 [-0.076, +0.002]) and clears the set-aware constant on opened 50-task OOF (-0.0502 [-0.0726, -0.0290], Exp. 29). Exp. 30 proves extra ratings on 20 tasks leave upper bound +0.002 while task extrapolation crosses at m=23 total tasks.
4. Boundary & next bar: Not trustworthy yet. Sealed Wave-2 evaluation needs Exp. 02 prospective T/A/H split + Exp. 33 six-pillar validation (>= 60 countermodels, Exp. 23 Stratum 1 <= 1.0/Stratum 2 <= 3.0, equivalent-ref anchoring <= 0.25, TOST [-0.20, +0.20], VB256 tau-b).
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/01_abstract.tex
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/README.md""")


def build_slide_14(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 14, "BACKUP · 2/5",
        "Backing result 1: Raw frontier judges tie or\nlose to set-aware constants even as sample size doubles",
        "Summary of Exp. 22 (75 old), Exp. 25 (175 pooled, 442 ratings), and earlier corrected-label panel (59 artifacts).",
        "Pooling cohorts narrows CIs (0.60×–0.64×) without fixing raw (unfitted) judges.",
        "10,000 task draws (Exps. 22 & 25); 2,000 (earlier panel); all no DT. LOTO = leave-one-task-out; CI = confidence interval. · ca7e98f.",
        pill_width=1.75,
    )

    add_clean_table(
        s, 0.33, 1.54, 5.88, 2.84,
        ["Study / Judge (no DT)", "RPS [95% CI]", "Const. RPS", "ρ or ΔRPS / Bias"],
        [
            ["Exp. 22 H2 selected (Test, 30 art)", "0.195 [0.125, 0.267]", "0.184", "ρ 0.83; +0.18 [0,1]"],
            ["Exp. 22 Ordinary test (24 art)", "0.223 [0.141, 0.297]", "0.178", "ρ 0.65; 58% bias² MSE"],
            ["Exp. 25 Astra H2 (Pooled, 175 art)", "0.120 [0.087, 0.158]", "0.118 (set)", "ΔRPS +0.002; +0.51 old"],
            ["Exp. 25 Opus 5.5 H2 (Pooled, 175)", "0.101 [0.074, 0.131]", "0.118 (set)", "ΔRPS −0.018; +0.56 old"],
            ["Earlier panel gpt-5.3-codex (59)", "0.244 [0.206, 0.288]", "0.174", "ρ −0.24; 0/24 sig. LOTO"],
            ["Earlier panel claude-opus-4-7 (59)", "0.271 [0.229, 0.319]", "0.174", "ρ −0.21; 7/24 ref match"],
        ],
        [2.20, 1.48, 0.90, 1.30],
        font_size=8.5, header_size=8.8, highlight_rows={0, 1},
    )

    add_rich_card(
        s, 6.36, 1.54, 3.30, 2.84,
        "Why correlation-only fails",
        [
            ("1,000-split (Exp. 22, Pearson−CE):", "RPS +0.005 [−0.003, +0.014] (tie); CE +0.74 & TVD +0.028 (CE wins)."),
            ("Set-aware trap (Exp. 25):", "Old mean = 2.63/5 vs. new 4.57/5. Pooled constant 0.164 looks beaten, but set-aware 0.118 removes artifact."),
            ("Earlier panel caveat:", "Annotated labels had ρ = −0.04 vs. corrected VeriBench; 7/24 tasks matched exact rater ref."),
        ],
        accent=True, title_size=11.4, body_size=8.8,
    )

    set_notes(s, f"""BACKUP 2/5 — Backing Result 1 (Exps. 22, 25, Earlier Corrected-Label Panel, no DT):
All exact statistics traced directly to 06_experiments.tex Tables 1–4:
- Exp. 22: Test 30 art / 10 tasks / 78 ratings -> H2 GPT-6 Sol + Claude Opus 5.5 RPS 0.195 [0.125, 0.267] vs 0.184 const (+0.012 [-0.090, +0.109]), CE 8.31 vs 1.81, TVD 0.628 vs 0.665, r_s 0.83, r 0.86; Ordinary test (24/8/66) RPS 0.223 [0.141, 0.297] vs 0.178, r_s 0.65 [-0.17, +0.92], 58% Bias^2 + 16% Scale = 74% unseen by r.
- Exp. 25: Pooled 50 tasks / 175 art / 442 ratings -> Astra pooled RPS 0.120 [0.087, 0.158] (+0.002 [-0.030, +0.036] vs 0.118 set-aware), Opus 0.101 [0.074, 0.131] (-0.018 [-0.048, +0.013] vs 0.118). Naive pooled const is 0.164 because old mean = 2.63 vs new mean = 4.57 (73% 5s).
- Earlier panel (cert-judge): 59 artifacts, 20 tasks, 2,000 draws -> gpt-5.3-codex 0.244 [0.206, 0.288] (CE 2.26, r_s -0.24), claude-opus-4-7 0.271 [0.229, 0.319] (CE 2.30, r_s -0.21), Qwen3-Coder-30B-A3B-Instruct 0.217 [0.191, 0.248] (CE 2.11, r_s -0.35 [-0.59, -0.06]) vs LOTO constant 0.174 [0.152, 0.197]. Post-LOTO 0/24 series significantly beat constant (CE-fit 0.1725 vs Pearson-fit 0.1724 vs 0.1737). Only 7/24 scored tasks matched exact rater reference file.
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/06_experiments.tex#L7-L149""")


def build_slide_15(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 15, "BACKUP · 3/5",
        "Backing result 2: Proper-loss fitting cuts error,\nbut 20 test tasks cap power until wave 2 adds fresh tasks",
        "Exp. 27 (442 ratings: 195 old + 247 new) & Exps. 28–30 (445 ratings: 195 + 250; 10,000 task-bootstrap draws).",
        "Adding +2,240 ratings on 20 tasks stays at +0.002; 1/√m extrapolation crosses 0 at m = 23 total tasks.",
        "H3 excluded on 50-task out-of-fold (OOF); seeds: Exp. 27 20261124, Exp. 28 20261126, Exps. 29–30 20261127; all no DT. · ca7e98f.",
        pill_width=1.75,
    )

    add_clean_table(
        s, 0.33, 1.54, 6.08, 2.84,
        ["Experiment & Model (no DT)", "RPS vs. Const.", "Paired ΔRPS [95% CI]", "CE / TVD / Status"],
        [
            ["Exp. 27 F8 (20 test, 70 art)", "0.075 vs. 0.110", "−0.035 [−0.076, +0.002]", "0.97 / 0.35 (Promising)"],
            ["Exp. 29 Primary (20 test, RPS)", "0.0698 vs. 0.1088", "−0.0390 [−0.0721, −0.0087]", "CE 1.249 > 1.159 (Failed)"],
            ["Exp. 29 F8 refit (20 test)", "0.0737 vs. 0.1088", "−0.0351 [−0.0764, +0.0020]", "CE 0.943 / TVD 0.359"],
            ["Exp. 28 Global head G9 (20 test)", "0.0729 vs. 0.1088", "−0.0360 [−0.0746, +0.0011]", "CE 0.936 / TVD 0.353"],
            ["Exp. 28 OOF (50t, post-hoc; reg. 0.0704)", "0.0685 vs. 0.1186", "−0.0501 [−0.0753, −0.0266]", "CE 0.914 / ICC(A,1) 0.878"],
            ["Exp. 29 candidate-fsc-v1 (50t)", "0.0684 vs. 0.1186", "−0.0502 [−0.0726, −0.0290]", "CE 1.003 / Opened panel"],
        ],
        [2.02, 1.12, 1.62, 1.32],
        font_size=8.2, header_size=8.6, highlight_rows={5},
    )

    add_rich_card(
        s, 6.56, 1.54, 3.10, 2.84,
        "Power & CE vs. Pearson (28–30)",
        [
            ("Exp. 30 power:", "+2,240 simulated ratings on 20 test tasks leave upper bound at +0.0018..+0.0028; 1/√m crosses 0 at m = 23 (−0.0005)."),
            ("Active ranking:", "Top-25 high-uncertainty new items have 21/61 (34.4%) 5s vs. 66/70 (94.3%) in bottom-25 (74.0% overall)."),
            ("Exp. 28 CE vs. Pearson:", "Qwen3-4B LoRA CE > Pearson p=0.0002; matched set-aware head (C7) CE − Pearson: ΔRPS −0.0051 (p=0.0786), CE p=0.0014, TVD p=0.0094."),
        ],
        accent=False, title_size=11.0, body_size=8.3,
    )

    set_notes(s, f"""BACKUP 3/5 — Backing Result 2 (Exps. 27, 28, 29, 30):
- Exp. 27 (442 ratings = 195 old + 247 new; 20 test tasks, 70 artifacts, seed 20261124): F8 CE-fit RPS 0.075 [0.047, 0.109] vs 0.110 [0.074, 0.151] set-aware constant (paired -0.035 [-0.076, +0.002]), CE 0.97 vs 1.19 (raw H2 was 4.12), TVD 0.35 vs 0.48 (-0.124 [-0.205, -0.055]).
- Exp. 29 (445 ratings = 195 old + 250 new, seed 20261127): 20-task Primary unpenalized RPS fit did not converge (weight norm ~165) and raised CE 1.249 vs 1.159 -> fails pre-registered rule. F8 refit = 0.0737 (-0.0351 [-0.0764, +0.0020], p(Delta >= 0) = 0.0327). 50-task H3-free nested OOF (candidate-fsc-v1: 4 CE / 1 RPS, 9 features) = RPS 0.0684 vs 0.1186 (-0.0502 [-0.0726, -0.0290], p(Delta >= 0) = 0.0001), CE 1.003 vs 1.308, TVD 0.345 vs 0.492 — clears constant on opened panel, NOT sealed trustworthy.
- Exp. 28 (seed 20261126): 20-task Global G9 = 0.0729 (-0.0360 [-0.0746, +0.0011], p=0.0560); 50-task strict H3-free Global OOF = 0.0704; post-hoc all-frontier FG8_3fam_struct = 0.0685 (CE 0.914, TVD 0.340, ICC(A,1) 0.878, bias -0.001). Qwen3-4B LoRA CE > Pearson p=0.0002; matched C7 head Delta_RPS -0.0051 [-0.0111, +0.0006] (p=0.0786), Delta_CE -0.094 (p=0.0014), Delta_TVD -0.032 (p=0.0094).
- Exp. 30: +2,240 ratings on 20 tasks stay at +0.0018..+0.0028 upper bound; planning 1/sqrt(m) crosses 0 at m=23 total tasks (-0.0005). Top-25 uncertainty = 21/61 fives (34.4%) vs bottom-25 66/70 (94.3%).
Sources:
- {REPO_BLOB}/experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026/RESULTS_11-26-2026.md
- {REPO_BLOB}/experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026/results.md
- {REPO_BLOB}/experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/RESULTS.md""")


def build_slide_16(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 16, "BACKUP · 4/5",
        "Backing result 3: Falsified offset bias, unrun prover\nreproduction, and why constant-beating is not trust",
        "Experiments 31–33 explain remaining errors and close loopholes in prover and human evaluation.",
        "Center compression, opened splits, and missing countermodel gates block any trustworthy claim today.",
        "Exp. 31 (41 EasySet); Exp. 32 (75 old + 100 new, no DT); Exp. 33 (0-call plan; FP_cm = countermodel false pass; AG = anchoring gap; TOST = two one-sided tests; int_ref = internal-ref). · ca7e98f.",
        pill_width=1.75,
    )

    cols = [
        ("Exp. 32 · Compression, not bias",
         [("Stable +0.186 FALSE:", "Mean +0.186 [−0.096, +0.442], p(bias ≤ 0)=0.088; 4.8% of MSE (0.731)."),
          ("Tilt fails:", "Removing 0.186 moves RPS 0.1031 → 0.1007 and worsens CE 1.460 → 1.494."),
          ("Center compression:", "r = −0.596 (+0.583 < 3 [44] vs. −0.376 ≥ 3 [31]); oracle mean-match leaves RPS 0.0600 vs. 0.0455 floor."),
          ("New cohort:", "Same pattern (r = −0.679; −0.100 [−0.218, +0.033]).")],
         False),
        ("Exp. 31 · Slim prover archive",
         [("Archive (41 files):", "Aesop 8/41, DeepSeek-Prover-V2-7B pass@8 17/41, 11/41 compile + positive."),
          ("Recovered plot CSV:", "Spearman 0.707 / Pearson 0.694 / Fig. 7 Kendall τ = 0.595 on 11 (0.269 / 0.325 all 41)."),
          ("10-run sensitivity:", "Sonnet 4.5 +0.019 (11) / −0.022 (41); Brando-prompt +0.718 / −0.251."),
          ("Status:", "Frontier rerun NOT executed ($0); Fig. 8 proves trivial Mathlib bypass.")],
         True),
        ("Exp. 33 · Multi-pillar gate",
         [("Prover triangulation:", "Exp. 175 has 831/1,024 Lean-accepted & 28 countermodels (21 tasks) — need ≥ 60 distinct tasks for FP_cm 95% upper ≤ 0.05."),
          ("Operational gaming:", "Stratum 1 ≤ 1.0/5; Stratum 2 / spam ≤ 3.0/5 under full pipeline."),
          ("Invariance & TOST:", "|AG| 95% upper ≤ 0.25 on G1 ↔ G2; cross-family TOST 95% CI inside [−0.20, +0.20]."),
          ("VB256 validity:", "24-entry no-DT Kendall τ-b ≥ 0.80 & 4-agent DT Smooth int_ref τ-b = 1.00.")],
         False),
    ]

    for idx, (title, bullets, acc) in enumerate(cols):
        x = 0.33 + idx * 3.16
        add_rich_card(
            s, x, 1.54, 3.00, 2.86,
            title, bullets,
            accent=acc, title_size=11.3, body_size=8.4,
        )

    set_notes(s, f"""BACKUP 4/5 — Backing Result 3 (Exps. 31, 32, 33):
- Exp. 32 (old cohort, 75 artifacts, 25 tasks, 10,000 draws seed 20261127, no DT):
  Mean residual +0.186 [-0.096, +0.442] (judge 2.813 vs human 2.627, p(bias <= 0) = 0.088). Squared bias 4.8% of MSE (0.731). Shared tilt RPS 0.1031->0.1007, CE 1.460->1.494. Bins: [0,1) +0.748 (n=11), [1,2) +0.710 (n=14), [2,3) +0.394 (n=19), [3,4) -0.157 (n=14), [4,5] -0.557 (n=17); r=-0.596. Oracle mean-match RPS 0.0600 vs floor 0.0455. New cohort: -0.100 [-0.218, +0.033], r=-0.679.
- Exp. 31 (Slim Barkallah archive, 41 EasySet files):
  PDF reports Aesop 8/41, DeepSeek-Prover-V2-7B pass@8 17/41, 11/41 compile+positive. Recovered plot CSV: Spearman 0.707 / Pearson 0.694 (Fig 7 tau=0.595) on 11; 0.269 / 0.325 on 41. 10-run sensitivity: Sonnet 4.5 +0.019 / -0.022; Brando-prompt +0.718 / -0.251. Fig 8: trivial Mathlib proof bypassing h. Frontier rerun NOT RUN (false).
- Exp. 33 (0-call pre-registered plan):
  Requires Target A + Target B/C separation, >=60 distinct-task countermodels (28 across 21 tasks in Exp 175 is diagnostic only), Stratum 1 <=1.0 / Stratum 2 <=3.0 full-pipeline gaming bars, verified-equivalent reference gap |AG| 95% upper <=0.25, TOST [-0.20, +0.20], and VB256 24-entry no-DT tau-b >=0.80 + 4-agent DT Smooth int_ref tau-b=1.00.
Sources:
- {REPO_BLOB}/experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026/results.md
- {REPO_BLOB}/experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026/results.md
- {REPO_BLOB}/experiments/33_multi_evidence_trust_validation_plan_for_frontier_fsc_judges_start_29Nov2026/PLAN.md""")


def build_slide_17(prs: Presentation):
    s = blank_slide(prs)
    add_chrome(
        s, 17, "BACKUP · 5/5",
        "Related work & strictly new contributions:\nconstant-baseline proper evaluation + Lean triangulation",
        "Exact citations from the ICML 2027 manuscript bibliography (references.bib), separated from companion Exps. 28, 30 & 33.",
        "Proper probabilistic scoring + set-aware constant bar + Lean 4 triangulation.",
        "Citations verified against paper_latex/ICML_2027_Trustworthy_Judges/references.bib and 03_related_work.tex; all human-rating metrics no DT. · ca7e98f.",
        pill_width=1.75,
    )

    add_clean_table(
        s, 0.33, 1.54, 5.78, 2.86,
        ["Area", "Prior works (exact .bib citations)", "Limitation addressed here"],
        [
            ["LLM judges &\nrubric eval",
             "Zheng et al. (2023); Wang et al. (2023); Gu et al. (2024); G-Eval Liu et al. (2023); Prometheus Kim et al. (2024)",
             "Agreement/correlation only; lacks formal Lean spec target & constant baseline"],
            ["Proper scoring\nrules",
             "Brier (1950); Epstein (1969); Murphy (1971); Gneiting & Raftery (2007); Gneiting & Katzfuss (2014)",
             "Paired here with set-aware constant & task-cluster intervals on FSC ratings"],
            ["Autoformalization\n& Lean 4",
             "Lean 4 de Moura & Ullrich (2021); Wu et al. (2022); miniF2F Zheng et al. (2022); ProofNet Azerbayev et al. (2023); VeriBench Miranda et al. (2026)",
             "Proof-pass checking ≠ spec coverage; separates Target B from Target A"],
            ["Clustered CIs &\nsister study",
             "Cawley & Talbot (2010); Field & Welsh (2007); Anonymous (2026, CE vs. Corr, 35/35 entries)",
             "Tests VeriBench FSC regime & documents weak/null earlier panel (0/24 sig.)"],
        ],
        [1.22, 2.52, 2.04],
        font_size=8.2, header_size=8.7,
    )

    add_rich_card(
        s, 6.26, 1.54, 3.40, 2.86,
        "Strictly new contributions",
        [
            ("ICML 2027 draft (Exps. 22, 25, 27 + Sec. 5.3/5.5):",
             "Shows Spearman ρ = 0.83 hides 57% Test MSE (55% bias²); exposes pooling trap (0.164 vs. 0.118); builds F8 (0.075 vs. 0.110); records Exps. 29/31/32 verdicts."),
            ("Companion Exps. 28, 30 & 33:",
             "3-family H4 OOF (0.0685 post-hoc / 0.0704 strict), m=23 1/√m task-count planning extrapolation, & 6-pillar trust gate."),
        ],
        accent=True, title_size=11.3, body_size=8.7,
    )

    set_notes(s, f"""BACKUP 5/5 — Related Work & Strictly New Contributions (exact verified citations from references.bib & 03_related_work.tex):
- LLM judges: Zheng et al. (2023, NeurIPS, Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena); Wang et al. (2023, arXiv:2305.17926, Large Language Models are not Fair Evaluators); Gu et al. (2024, arXiv:2411.15594, A Survey on LLM-as-a-Judge); Liu et al. (2023, EMNLP, G-Eval); Kim et al. (2024, ICLR, Prometheus).
- Proper scoring rules: Brier (1950, Monthly Weather Review); Epstein (1969, J. Applied Meteorology); Murphy (1971, J. Applied Meteorology); Gneiting & Raftery (2007, JASA); Gneiting & Katzfuss (2014, Annual Review of Statistics and Its Application).
- Formal verification & autoformalization: de Moura & Ullrich (2021, CADE 28, Lean 4); Wu et al. (2022, NeurIPS, Autoformalization with LLMs); Zheng et al. (2022, ICLR, miniF2F); Azerbayev et al. (2023, arXiv:2302.12433, ProofNet); Miranda et al. (2026, Preprint, VeriBench).
- Selection bias, cluster bootstrap & concurrent sister paper: Cawley & Talbot (2010, JMLR); Field & Welsh (2007, JRSS-B); Anonymous (2026, Preprint, Correlation versus Cross-Entropy for Fitting LLM Judges, reporting CE-fit < Pearson-fit RPS in 35/35 judge-by-budget table entries).
Sources:
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/03_related_work.tex
- {REPO_BLOB}/paper_latex/ICML_2027_Trustworthy_Judges/references.bib""")


SLIDE_BUILDERS = [
    build_slide_01,
    build_slide_02,
    build_slide_03,
    build_slide_04,
    build_slide_05,
    build_slide_06,
    build_slide_07,
    build_slide_08,
    build_slide_09,
    build_slide_10,
    build_slide_11,
    build_slide_12,
    build_slide_13,
    build_slide_14,
    build_slide_15,
    build_slide_16,
    build_slide_17,
]


def main():
    parser = argparse.ArgumentParser(description="Build PhD-defense-style PPTX deck.")
    parser.add_argument("--max-slide", type=int, default=len(SLIDE_BUILDERS),
                        help="Build slides 1..N (for batched visual inspection).")
    args = parser.parse_args()
    n = max(1, min(args.max_slide, len(SLIDE_BUILDERS)))
    prs = new_prs()
    for i in range(n):
        SLIDE_BUILDERS[i](prs)
    OUT_PPTX.parent.mkdir(parents=True, exist_ok=True)
    prs.save(str(OUT_PPTX))
    print(f"Saved {OUT_PPTX} with {len(prs.slides)} slides ({OUT_PPTX.stat().st_size} bytes)")


if __name__ == "__main__":
    main()

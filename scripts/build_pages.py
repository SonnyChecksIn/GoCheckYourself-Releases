#!/usr/bin/env python3
"""build_pages.py — Deterministic Static Site & README Builder for GCY-1 Mirror.

Reads `registry/releases.json`, every `releases/<slug>/ZENODO-MIRROR.json`, and
each deposit's bundled manuscript markdown to deterministically build:
  - `README.md` (with live Zenodo DOI badges & auto-generated Releases Table)
  - `docs/.nojekyll`
  - `docs/assets/style.css` & `docs/assets/app.js`
  - `docs/index.html` (editorial archive overview, live search/filter, local
    browser SHA-256 checker, and Standing on the Shoulders of Giants credits)
  - `docs/releases/<slug>/index.html` (dedicated landing page for each deposit)
  - `docs/standard/index.html` (visual guide to the GCY-1 8-Gate & Mirroring Standard)

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python -O -I`). Zero external CDN assets in `docs/`.

Usage:
  python -I scripts/build_pages.py
"""
from __future__ import annotations

import html
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
RELEASES_DIR = REPO_ROOT / "releases"
COLLECTIONS_DIR = REPO_ROOT / "collections"
CAN4K2_JSON_PATH = COLLECTIONS_DIR / "can4k2-table.json"
DOCS_DIR = REPO_ROOT / "docs"
README_PATH = REPO_ROOT / "README.md"

CANONICAL_CATEGORIES: tuple[tuple[str, str, str], ...] = (
    (
        "Lattice Gauge Theory & Mathematical Physics",
        "MSC 81T25 · 82B20",
        "Four-dimensional lattice Yang–Mills theory, strong-coupling block contractions, cluster expansions, and gauge-invariant spectral gaps.",
    ),
    (
        "Analytic Number Theory",
        "MSC 11M26 · 11Y35",
        "Zero-free regions, the de Bruijn–Newman constant, and outward-rounded interval bounds tied to Riemann zeta heights.",
    ),
    (
        "Extremal & Additive Combinatorics",
        "MSC 11B75 · 05B15",
        "Erdős minimum overlap brackets, binary strength-4 covering arrays CAN(4, k, 2), and exact combinatorial witnesses.",
    ),
    (
        "Discrete Geometry & Extremal Polynomials",
        "MSC 52C10 · 42A05",
        "Heilbronn triangle configurations, min-to-max distance ratios, autocorrelation C1, and zero-float flat Littlewood polynomials.",
    ),
    (
        "Fluid Dynamics & PDE",
        "MSC 35Q30 · 76D05",
        "Three-dimensional Navier–Stokes wording audits, explicit-constant finite-time Type I blowup exclusion, and isotropic curl-multiplier structural ceilings.",
    ),
    (
        "Celestial Mechanics & Dynamical Systems",
        "MSC 70F07 · 37J40",
        "Validated Arb certification of planar Newtonian three-body periodic orbits, exact broken-geodesic Morse indices, symplectic monodromy, and KAM twist diagnostics.",
    ),
    (
        "Quantum Circuits, Proof Complexity & Verification",
        "MSC 81P68 · 03F20 · 68V20",
        "Machine-checked reversible quantum arithmetic (DQI GF(2^12) inverter & MBUC), algebraic proof complexity over F_2 (ENS & Count_3(H)), and anti-spoofing verification harnesses.",
    ),
)

EVIDENCE_LEGEND = [
    (
        "PROVED",
        "Complete mathematical proof or machine-checked Lean 4.34.1 kernel theorem "
        "(trustLevel = 0, zero Classical.choice). Where a Lean-checked discrete core "
        "pairs with a paper real-analysis bridge, both parts are stated explicitly.",
    ),
    (
        "COMPUTED",
        "Deterministic exact-arithmetic, outward-rounded interval, or high-precision "
        "numerical verification reproduced offline by the bundled script.",
    ),
    (
        "CONDITIONAL",
        "Result valid under explicitly stated external hypotheses or published peer-reviewed "
        "theorems, separated cleanly from unrefereed preprints.",
    ),
    (
        "CITED",
        "Published or publicly archived prior work attributed to its original researchers.",
    ),
    (
        "CONJECTURED",
        "Mathematical hypothesis supported by heuristic or partial evidence without a proof.",
    ),
    (
        "OPEN",
        "Unresolved mathematical problem, gap, or conditional dependency explicitly "
        "outside the scope of the deposit.",
    ),
]

GCY2_SIX_PILLARS = [
    (
        "Pillar 1 · G1, G7",
        "Deterministic Archive & Root Anchor",
        "Single root folder, `0` directory entries, UTF-8 LF text with no BOM, `SHA256SUMS.txt` covering every non-checksum member 1-to-1, dual-build byte-identical, and zero stray files. The published archive SHA-256 digest is the root cryptographic integrity anchor.",
    ),
    (
        "Pillar 2 · G2",
        "Offline Zero-Write Replay",
        "Unpacking to a fresh directory and running `python -O -I scripts/verify_bundle.py` (plus `--skip-lean`, and `--exact-stdlib` where applicable) exits `0`, writes `0` bytes inside the unpacked directory by default, contains `0` Python AST `assert` statements, and prints measured per-stage runtimes.",
    ),
    (
        "Pillar 3 · G3, G4",
        "Anti-Spoofing Lean 4 Kernel Replay",
        "Lean 4.34.1 deposits compile with `-DwarningAsError=true`, replay all constants at `trustLevel = 0`, allow `0 sorry`, `0 admit`, `0 native_decide`, and `0 Classical.choice`, cryptographically pin canonical kernel `Expr` target types (`B3`) plus transitive local helper `(levelParams, type, value)` digests (`B3+`), enforce fail-closed `--lean` / `LEAN_BIN` resolution (`B4`), and check exact `lean --version` and exact `==` axiom sets (`B4+`).",
    ),
    (
        "Pillar 4 · G5, G6",
        "Outward Rounding & Full-Scope Replay",
        "Every displayed lower bound truncates strictly downward and every displayed upper bound or bracket width rounds strictly upward; stored JSON bounds are actively verified against recomputed intervals, and default verification replays the complete certificate claimed in the manuscript.",
    ),
    (
        "Pillar 5 · G7, G8, G9",
        "Provenance Parity, Honest Scope & Hygiene",
        "`MANUSCRIPT.md`, `README.md`, and deposit metadata match verbatim on title, checksums, verdicts, attribution, and measured runtimes, with an explicit Formal-to-Informal Bridge table, explicit `PROVED`/`COMPUTED`/`CONDITIONAL`/`CITED`/`CONJECTURED`/`OPEN` tags, explicit `OPEN` walls, and zero PII, local paths, or generator source code.",
    ),
    (
        "Pillar 6 · G10, G11",
        "Adversarial Controls & Zero-Install Access",
        "Every deposit bundles built-in planted Python and Lean negative controls asserting expected failure diagnostics, backed by external tamper probes, and provides a zero-dependency pure-Python `--exact-stdlib` mode wherever algebraically feasible.",
    ),
]

GCY_8_GATES = [
    (
        "Gate 1",
        "Standardized Naming & Deterministic Layout",
        "Canonical slug `gcy-<id>-<topic>-v<N>.zip` unpacking to a single clean UTF-8 root folder with zero bytecode, Lean build caches, or OS clutter.",
    ),
    (
        "Gate 2",
        "Self-Contained Mathematics",
        "Complete definitions, explicit derivations, concrete witnesses or integer coordinates, and transparent paper-to-formalism bridges bundled inside the archive.",
    ),
    (
        "Gate 3",
        "Evidence Boundaries & Outward Rounding",
        "Strict `PROVED` / `COMPUTED` / `CITED` / `CONJECTURED` / `OPEN` labels, outward-sound rational rounding (up for upper bounds, down for lower bounds), and explicit open boundaries.",
    ),
    (
        "Gate 4",
        "Primary-Source Attribution",
        "Accurate credit for every prior researcher with verified primary-source DOIs, arXiv identifiers, or permanent URLs, and zero unpublished internal IDs.",
    ),
    (
        "Gate 5",
        "Offline Verification & Planted Controls",
        "Exact `SHA256SUMS.txt` manifest, zero-Mathlib Lean 4.34.1 `trustLevel = 0` kernel replay (`CheckReplay.lean`, `0 Classical.choice`), and paired Lean + Python planted negative controls genuinely rejected.",
    ),
    (
        "Gate 6",
        "Zero-Defect Hygiene & Compliance Scan",
        "Automated check verifying zero local filesystem paths, zero personal contact data or emails, zero external vendor attribution, zero hype terms, and zero stray build files.",
    ),
    (
        "Gate 7",
        "Independent Hostile Referee Audit",
        "Pre-release adversarial review of derivations, citations, numerical parity, and tamper probes prior to Zenodo archival.",
    ),
    (
        "Gate 8",
        "Zenodo Deposit & Bit-Identical GitHub Mirror",
        "Zenodo Version DOI minted under CC-BY-4.0 in the Go Check Yourself community, official zip SHA-256 and MD5 pinned in `ZENODO-MIRROR.json` + `registry/releases.json`, and `README.md` + `docs/` regenerated in one command.",
    ),
]

GCY_5_TIERS = [
    ("Tier 1", "Sealed Artifact", "Exact `SHA256SUMS.txt` cryptographic manifest over all payload files."),
    ("Tier 2", "Planted-Control Reproducibility", "Offline verifier script plus at least one genuine planted negative control rejected."),
    ("Tier 3", "Kernel Replay (trustLevel = 0)", "Standalone zero-Mathlib Lean 4.34.1 compilation and `Lean.Kernel.Environment.replay` via `CheckReplay.lean`."),
    ("Tier 4", "Constructive Core + Lean Refutation", "Zero-`Classical.choice` (or `axioms = []`) target declarations paired with `*_planted_fail.lean` files genuinely refuted by the Lean kernel."),
    ("Tier 5", "Dual Independent Verification", "Kernel replay plus independent zero-float, outward-interval, or exact-arithmetic cross-check and full Python + Lean planted controls."),
]


class BuildError(RuntimeError):
    """Raised when static page generation fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise BuildError(msg)


def esc(text: Any) -> str:
    return html.escape(str(text), quote=True)


def fmt_bytes(n: int) -> str:
    if n >= 1024 * 1024:
        return f"{n / (1024 * 1024):.2f} MiB · {n:,} B"
    if n >= 1024:
        return f"{n / 1024:.2f} KiB · {n:,} B"
    return f"{n:,} B"


def fmt_inline_md(text: str) -> str:
    """Safely render inline backticks and bold spans inside escaped HTML text."""
    escaped = esc(text)
    escaped = re.sub(r"`([^`]+)`", r"<code>\1</code>", escaped)
    escaped = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", escaped)
    return escaped


def inline_doi_svg(doi: str, label: str = "DOI") -> str:
    """Render a crisp, zero-CDN architectural inline SVG badge for a Zenodo DOI."""
    left_w = 46 if label == "DOI" else 88
    right_w = max(168, len(doi) * 7 + 18)
    total_w = left_w + right_w
    right_x = left_w + right_w // 2
    left_x = left_w // 2
    return (
        f'<svg class="doi-svg" xmlns="http://www.w3.org/2000/svg" width="{total_w}" height="22" '
        f'role="img" aria-label="{esc(label)}: {esc(doi)}">'
        f'<rect width="{left_w}" height="22" rx="2" fill="#232A34"/>'
        f'<rect x="{left_w}" width="{right_w}" height="22" rx="2" fill="#1B4965"/>'
        f'<rect x="{left_w}" width="3" height="22" fill="#1B4965"/>'
        f'<text x="{left_x}" y="15" text-anchor="middle" fill="#FAF8F4" '
        f'font-family="ui-monospace,Consolas,monospace" font-size="11" font-weight="600">{esc(label)}</text>'
        f'<text x="{right_x}" y="15" text-anchor="middle" fill="#FAF8F4" '
        f'font-family="ui-monospace,Consolas,monospace" font-size="11">{esc(doi)}</text>'
        f"</svg>"
    )


def render_evidence_tags(tags: list[str]) -> str:
    parts = []
    for tag in tags:
        cls = tag.lower()
        parts.append(f'<span class="ev-tag ev-{esc(cls)}">{esc(tag)}</span>')
    return "".join(parts)


def extract_manuscript_overview_html(manuscript_path: Path, max_blocks: int = 18) -> str:
    """Extract clean, balanced HTML overview paragraphs/lists from the start of a manuscript."""
    if not manuscript_path.is_file():
        return "<p>Manuscript source is available in the unpacked release directory.</p>"
    lines = manuscript_path.read_text(encoding="utf-8", errors="replace").splitlines()
    blocks: list[str] = []
    para_buf: list[str] = []
    list_buf: list[str] = []
    in_code = False
    code_buf: list[str] = []
    seen_h1 = False

    def flush_para() -> None:
        if para_buf:
            joined = " ".join(para_buf).strip()
            if joined:
                blocks.append(f"<p>{fmt_inline_md(joined)}</p>")
            para_buf.clear()

    def flush_list() -> None:
        if list_buf:
            items = "".join(f"<li>{fmt_inline_md(item)}</li>" for item in list_buf)
            blocks.append(f"<ul>{items}</ul>")
            list_buf.clear()

    for line in lines:
        if len(blocks) >= max_blocks:
            break
        s = line.strip()
        if s.startswith("```"):
            flush_para()
            flush_list()
            if not in_code:
                in_code = True
                code_buf = []
            else:
                in_code = False
                if code_buf:
                    blocks.append(f"<pre><code>{esc(chr(10).join(code_buf))}</code></pre>")
                code_buf = []
            continue
        if in_code:
            code_buf.append(line)
            continue
        if not s:
            flush_para()
            flush_list()
            continue
        if s == "---" or s.startswith("|"):
            flush_para()
            flush_list()
            continue
        if s.startswith("# "):
            if not seen_h1:
                seen_h1 = True
                continue
            flush_para()
            flush_list()
            blocks.append(f"<h3>{fmt_inline_md(s[2:].strip())}</h3>")
            continue
        if s.startswith("## "):
            flush_para()
            flush_list()
            blocks.append(f"<h3>{fmt_inline_md(s[3:].strip())}</h3>")
            continue
        if s.startswith("### "):
            flush_para()
            flush_list()
            blocks.append(f"<h4>{fmt_inline_md(s[4:].strip())}</h4>")
            continue
        if s.startswith("> "):
            flush_para()
            flush_list()
            blocks.append(f"<blockquote><p>{fmt_inline_md(s[2:].strip())}</p></blockquote>")
            continue
        if re.match(r"^[-*]\s+", s):
            flush_para()
            list_buf.append(re.sub(r"^[-*]\s+", "", s))
            continue
        if re.match(r"^[0-9]+\.\s+", s):
            flush_para()
            list_buf.append(re.sub(r"^[0-9]+\.\s+", "", s))
            continue
        flush_list()
        para_buf.append(s)

    if in_code and code_buf:
        blocks.append(f"<pre><code>{esc(chr(10).join(code_buf))}</code></pre>")
    flush_para()
    flush_list()
    while blocks and blocks[-1].startswith(("<h3>", "<h4>")):
        blocks.pop()
    return "\n".join(blocks)


def make_bibtex(rel: dict[str, Any]) -> str:
    key = "sonny2026_" + rel["slug"].replace("-", "_")
    year = rel["publication_date"][:4]
    month = rel["publication_date"][5:7]
    return (
        f"@misc{{{key},\n"
        f"  author       = {{Sonny}},\n"
        f"  title        = {{{{{rel['title']}}}}},\n"
        f"  year         = {{{year}}},\n"
        f"  month        = {{{month}}},\n"
        f"  publisher    = {{Zenodo}},\n"
        f"  version      = {{{rel['version']}}},\n"
        f"  doi          = {{{rel['version_doi']}}},\n"
        f"  url          = {{{rel['doi_url']}}}\n"
        f"}}"
    )


def render_shell(
    *,
    page_title: str,
    description: str,
    rel_root: str,
    active_nav: str,
    body_html: str,
    extra_script_json: str = "",
) -> str:
    nav_items = [
        ("index", f"{rel_root}index.html", "Releases"),
        ("collections", f"{rel_root}collections/can4k2/index.html", "CAN(4,k,2) Table"),
        ("standard", f"{rel_root}standard/index.html", "The GCY Standard"),
        ("verify", f"{rel_root}index.html#verify", "Verify Locally"),
        ("credits", f"{rel_root}index.html#shoulders", "Prior Work"),
    ]
    nav_links = []
    for key, href, label in nav_items:
        cls = ' class="is-active"' if key == active_nav else ""
        nav_links.append(f'<a href="{href}"{cls}>{label}</a>')
    nav_html = "\n          ".join(nav_links)

    data_block = ""
    if extra_script_json:
        data_block = f'\n  <script id="gcy-checksum-data" type="application/json">{extra_script_json}</script>'

    return f"""<!DOCTYPE html>
<html lang="en" data-theme="paper">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{esc(page_title)}</title>
  <meta name="description" content="{esc(description)}">
  <link rel="stylesheet" href="{rel_root}assets/style.css">
</head>
<body>
  <a class="skip-link" href="#main-content">Skip to main content</a>
  <header class="site-header">
    <div class="container header-inner">
      <a class="brand" href="{rel_root}index.html" aria-label="Go Check Yourself Zenodo Mirror Home">
        <span class="brand-mark">GCY</span>
        <span class="brand-text">
          <span class="brand-name">GO CHECK YOURSELF</span>
          <span class="brand-sub">Zenodo Releases Mirror &middot; The GCY Standard</span>
        </span>
      </a>
      <nav class="site-nav" aria-label="Primary navigation">
          {nav_html}
          <a href="https://zenodo.org/communities/gocheckyourself" target="_blank" rel="noopener">Zenodo Community</a>
          <a href="https://gocheckyourself.org" target="_blank" rel="noopener">gocheckyourself.org</a>
          <button type="button" class="theme-toggle" id="theme-toggle" aria-label="Switch color theme">Night</button>
      </nav>
    </div>
  </header>

  <main id="main-content" class="container">
{body_html}
  </main>

  <footer class="site-footer">
    <div class="container footer-inner">
      <div>
        <strong>Go Check Yourself</strong> &middot; Author: Sonny (<code>@SonnyChecksIn</code>) &middot; License: <a href="https://creativecommons.org/licenses/by/4.0/" target="_blank" rel="noopener">CC-BY-4.0</a>
      </div>
      <div class="footer-links">
        <a href="https://gocheckyourself.org" target="_blank" rel="noopener">gocheckyourself.org</a>
        <a href="https://zenodo.org/communities/gocheckyourself" target="_blank" rel="noopener">Zenodo Community</a>
        <a href="https://github.com/SonnyChecksIn/GoCheckYourself-Releases" target="_blank" rel="noopener">GitHub Repository</a>
        <a href="{rel_root}collections/can4k2/index.html">CAN(4,k,2) Table</a>
        <a href="{rel_root}standard/index.html">The GCY Standard</a>
      </div>
    </div>
  </footer>{data_block}
  <script src="{rel_root}assets/app.js"></script>
</body>
</html>
"""


def build_index_page(registry: dict[str, Any], mirrors: dict[str, dict[str, Any]]) -> str:
    releases = registry["releases"]
    total_releases = len(releases)
    total_concepts = len({r.get("concept_doi") or r["version_doi"] for r in releases})
    total_targets = sum(int(r["lean"]["target_declarations"]) for r in releases)
    total_lean_modules = sum(int(r["lean"]["modules"]) for r in releases)
    total_planted = sum(
        int(r["lean"]["planted_lean_controls_rejected"]) + int(r["lean"]["planted_python_controls_rejected"])
        for r in releases
    )
    total_files = sum(int(r["verification"]["total_inner_files"]) for r in releases)

    primary_by_cat: dict[str, list[dict[str, Any]]] = {name: [] for name, _, _ in CANONICAL_CATEGORIES}
    secondary_by_cat: dict[str, list[dict[str, Any]]] = {name: [] for name, _, _ in CANONICAL_CATEGORIES}
    for r in releases:
        cat = r.get("category") or r["domain"]
        primary_by_cat.setdefault(cat, []).append(r)
        for sc in r.get("secondary_categories", []):
            secondary_by_cat.setdefault(sc, []).append(r)

    category_buttons = [
        f'<button type="button" class="filter-btn is-selected" data-category="ALL">All Categories ({total_releases})</button>'
    ]
    for cat_name, _, _ in CANONICAL_CATEGORIES:
        p_cnt = len(primary_by_cat.get(cat_name, []))
        s_cnt = len(secondary_by_cat.get(cat_name, []))
        if p_cnt > 0 and s_cnt > 0:
            cnt_lbl = f"{p_cnt} + {s_cnt} cross-listed"
        elif p_cnt > 0:
            cnt_lbl = str(p_cnt)
        elif s_cnt > 0:
            cnt_lbl = f"{s_cnt} cross-listed"
        else:
            cnt_lbl = "0"
        category_buttons.append(
            f'<button type="button" class="filter-btn" data-category="{esc(cat_name)}">{esc(cat_name)} ({esc(cnt_lbl)})</button>'
        )

    legend_items = []
    for tag, desc in EVIDENCE_LEGEND:
        legend_items.append(
            f'<div class="legend-item">'
            f'<span class="ev-tag ev-{esc(tag.lower())}">{esc(tag)}</span>'
            f'<p>{esc(desc)}</p>'
            f"</div>"
        )

    checksum_index: list[dict[str, str]] = []
    credits_by_cat: dict[str, list[tuple[str, str, list[str]]]] = {name: [] for name, _, _ in CANONICAL_CATEGORIES}

    for r in releases:
        slug = r["slug"]
        m = mirrors[slug]
        cat_key = r.get("category") or r["domain"]
        credits_by_cat.setdefault(cat_key, []).append((slug, r["short_title"], r["credits"]))

        checksum_index.append(
            {
                "kind": "Zenodo Archive (.zip)",
                "slug": slug,
                "filename": r["archive_filename"],
                "sha256": r["archive_sha256"],
                "md5": r["archive_md5"],
                "doi": r["version_doi"],
            }
        )
        for comp in r.get("companion_artifacts", []):
            checksum_index.append(
                {
                    "kind": "Companion Zenodo Artifact",
                    "slug": slug,
                    "filename": comp["filename"],
                    "sha256": comp["sha256"],
                    "md5": comp["md5"],
                    "doi": r["version_doi"],
                }
            )
        for inner in m.get("inner_files", []):
            checksum_index.append(
                {
                    "kind": f"Inner File ({slug})",
                    "slug": slug,
                    "filename": inner["path"],
                    "sha256": inner["sha256"],
                    "md5": "",
                    "doi": r["version_doi"],
                }
            )

    def render_release_card(r: dict[str, Any]) -> str:
        slug = r["slug"]
        cat_name = r.get("category") or r["domain"]
        sec_cats = list(r.get("secondary_categories", []))
        all_cats = [cat_name] + [sc for sc in sec_cats if sc != cat_name]

        search_blob = " ".join(
            [
                slug,
                r["title"],
                r["short_title"],
                cat_name,
                " ".join(sec_cats),
                r["domain"],
                r["version_doi"],
                r.get("concept_doi") or "",
                r["headline_result"],
                r["summary"],
                " ".join(r.get("credits", [])),
                " ".join(r.get("keywords", [])),
            ]
        ).lower()

        concept_html = ""
        if r.get("concept_doi"):
            concept_html = (
                f' <a class="concept-link" href="https://doi.org/{esc(r["concept_doi"])}" '
                f'target="_blank" rel="noopener">Concept {esc(r["concept_doi"])}</a>'
            )

        cross_html = ""
        if sec_cats:
            joined_sc = ", ".join(sec_cats)
            cross_html = f'<div class="cross-tag-note">Also indexed under: <strong>{esc(joined_sc)}</strong></div>'

        planted_str = (
            f"{r['lean']['planted_lean_controls_rejected']} Lean + "
            f"{r['lean']['planted_python_controls_rejected']} Python"
        )
        open_items = "".join(f"<li>{fmt_inline_md(o)}</li>" for o in r["open_boundaries"])

        std_lbl = "The GCY Standard" if r.get("standard") == "GCY-2" else "The GCY Standard (Legacy 8-Gate)"
        return f"""      <article class="release-card" data-category="{esc(cat_name)}" data-categories="{esc('|'.join(all_cats))}" data-domain="{esc(r['domain'])}" data-search="{esc(search_blob)}">
        <div class="card-top">
          <div class="card-meta">
            <span class="slug-code">{esc(slug)}</span>
            <span class="meta-sep">&middot;</span>
            <span class="domain-label">{esc(r['domain'])}</span>
            <span class="meta-sep">&middot;</span>
            <span>v{esc(r['version'])}</span>
            <span class="meta-sep">&middot;</span>
            <span>{esc(r['publication_date'])}</span>
          </div>
          <div class="card-tags">{render_evidence_tags(r['evidence_tags'])}</div>
        </div>

        <h4 class="card-title"><a href="releases/{esc(slug)}/index.html">{esc(r['title'])}</a></h4>
        {cross_html}
        <p class="card-headline">{fmt_inline_md(r['headline_result'])}</p>
        <p class="card-summary">{fmt_inline_md(r['summary'])}</p>

        <div class="card-doi-row">
          <a href="{esc(r['doi_url'])}" target="_blank" rel="noopener">{inline_doi_svg(r['version_doi'])}</a>{concept_html}
          <span class="tier-note">{esc(std_lbl)} &middot; Tier {int(r['verification']['gcy_tier'])}</span>
        </div>

        <dl class="receipt-strip">
          <div><dt>Lean 4.34.1 Kernel</dt><dd>{int(r['lean']['modules'])} mod &middot; {int(r['lean']['target_declarations'])} targets &middot; {int(r['lean']['constants_replayed'])} consts &middot; 0 Classical.choice</dd></div>
          <div><dt>Planted Controls</dt><dd>{esc(planted_str)} rejected</dd></div>
          <div><dt>Archive Zip</dt><dd>{esc(r['archive_filename'])} ({esc(fmt_bytes(int(r['archive_size_bytes'])))})</dd></div>
          <div><dt>Runtime</dt><dd>{esc(r['verification']['expected_runtime_seconds'])}</dd></div>
        </dl>

        <details class="card-drawer">
          <summary>Verification Command, Checksums &amp; Open Boundaries</summary>
          <div class="drawer-body">
            <div class="hash-line">
              <span class="hash-label">Archive SHA-256</span>
              <code>{esc(r['archive_sha256'])}</code>
              <button type="button" class="copy-btn" data-copy="{esc(r['archive_sha256'])}">Copy</button>
            </div>
            <div class="hash-line">
              <span class="hash-label">Archive MD5</span>
              <code>{esc(r['archive_md5'])}</code>
              <button type="button" class="copy-btn" data-copy="{esc(r['archive_md5'])}">Copy</button>
            </div>
            <div class="cmd-line">
              <code>python -O -I scripts/verify_all.py --release {esc(slug)}</code>
              <button type="button" class="copy-btn" data-copy="python -O -I scripts/verify_all.py --release {esc(slug)}">Copy</button>
            </div>
            <div class="drawer-open">
              <strong>Explicit OPEN Boundaries:</strong>
              <ul>{open_items}</ul>
            </div>
          </div>
        </details>

        <div class="card-actions">
          <a class="btn btn-primary" href="releases/{esc(slug)}/index.html">Inspect Release &amp; Manifest</a>
          <a class="btn btn-secondary" href="{esc(r['record_url'])}" target="_blank" rel="noopener">Zenodo Record</a>
          <a class="btn btn-secondary" href="https://github.com/{esc(registry['repository'])}/tree/main/releases/{esc(slug)}/{esc(r['bundle_root_dir'])}" target="_blank" rel="noopener">Browse Source on GitHub</a>
        </div>
      </article>"""

    category_sections_html = []
    for idx, (cat_name, msc_code, cat_desc) in enumerate(CANONICAL_CATEGORIES, 1):
        p_rels = primary_by_cat.get(cat_name, [])
        s_rels = secondary_by_cat.get(cat_name, [])
        cards_in_cat = [render_release_card(r) for r in p_rels]

        cross_blocks = []
        for sr in s_rels:
            note_txt = sr.get("secondary_category_note") or sr["headline_result"]
            cross_blob = " ".join(
                [sr["slug"], sr["title"], sr["short_title"], cat_name, sr["version_doi"], note_txt]
            ).lower()
            cross_blocks.append(
                f"""      <aside class="cross-ref-card" data-category="{esc(cat_name)}" data-search="{esc(cross_blob)}">
        <div class="card-meta">
          <span class="slug-code">{esc(sr['slug'])}</span>
          <span class="meta-sep">&middot;</span>
          <span>Cross-listed from <strong>{esc(sr.get('category', sr['domain']))}</strong></span>
          <span class="meta-sep">&middot;</span>
          <span>DOI <code>{esc(sr['version_doi'])}</code></span>
        </div>
        <p class="cross-ref-body">{fmt_inline_md(note_txt)}</p>
        <div class="card-actions">
          <a class="btn btn-secondary" href="releases/{esc(sr['slug'])}/index.html">Inspect {esc(sr['slug'])} Release &amp; Manifest</a>
          <a class="btn btn-secondary" href="{esc(sr['doi_url'])}" target="_blank" rel="noopener">Zenodo DOI</a>
        </div>
      </aside>"""
            )

        count_parts = []
        if p_rels:
            count_parts.append(f"{len(p_rels)} primary")
        if s_rels:
            count_parts.append(f"{len(s_rels)} cross-listed")
        count_summary = " · ".join(count_parts) if count_parts else "Upcoming track"

        category_sections_html.append(
            f"""      <section class="category-group" data-category="{esc(cat_name)}">
        <div class="category-header">
          <div>
            <h3 class="category-heading">{idx}. {esc(cat_name)}</h3>
            <p class="category-desc">{esc(cat_desc)}</p>
          </div>
          <div class="category-meta">
            <span class="msc-tag">{esc(msc_code)}</span>
            <span class="category-count">{esc(count_summary)}</span>
          </div>
        </div>
        <div class="category-cards">
{chr(10).join(cards_in_cat)}
{chr(10).join(cross_blocks)}
        </div>
      </section>"""
        )

    shoulders_blocks = []
    for cat_name, _, _ in CANONICAL_CATEGORIES:
        entries = credits_by_cat.get(cat_name, [])
        if not entries:
            continue
        entries_html = []
        for slug, short_t, clist in entries:
            items = "".join(f"<li>{esc(c)}</li>" for c in clist)
            entries_html.append(
                f'<div class="credit-group">'
                f'<h4><a href="releases/{esc(slug)}/index.html">{esc(slug)}</a> &mdash; {esc(short_t)}</h4>'
                f"<ul>{items}</ul>"
                f"</div>"
            )
        shoulders_blocks.append(
            f'<section class="domain-credit-card"><h3>{esc(cat_name)}</h3>{"".join(entries_html)}</section>'
        )

    all_tier1_version_dois = {r["version_doi"] for r in releases}
    for r in releases:
        for link in r.get("related_links", []):
            if str(link.get("relation", "")).startswith("Supersedes"):
                m_doi = re.search(r"10\.5281/zenodo\.[0-9]+", str(link.get("url", "")))
                if m_doi:
                    all_tier1_version_dois.add(m_doi.group(0))
    total_zenodo_versions = len(all_tier1_version_dois) + 5

    body = f"""    <section class="hero">
      <p class="eyebrow">Go Check Yourself &middot; Canonical Zenodo-to-GitHub Mirror</p>
      <h1>Bit-Identical Offline Verification Mirrors</h1>
      <p class="hero-lead">
        Every published deposit in the <a href="{esc(registry['community_url'])}" target="_blank" rel="noopener">Go Check Yourself Zenodo Community</a>
        is unpacked here byte-for-byte under flat permanent paths (<code>releases/&lt;slug&gt;/</code>) with its sealed <code>SHA256SUMS.txt</code> manifest,
        standalone zero-Mathlib Lean 4.34.1 proofs (<code>trustLevel = 0</code>), planted negative controls, and offline Python verifiers.
        Binary archive blobs stay on Zenodo; every exact archive SHA-256 and MD5 is pinned in <code>registry/releases.json</code>.
      </p>

      <aside class="notice-banner" aria-label="Archive standing and verification notice">
        <div class="notice-title">Self-Checked Independent Archive &mdash; Preliminary / No External Peer Review Yet</div>
        <p>
          These deposits are independent mathematical and computational artifacts checked mechanically before publication via
          pinned Lean 4.34.1 kernel replay (<code>trustLevel = 0</code>, zero <code>Classical.choice</code>),
          paired Lean and Python planted negative controls, exact integer/rational or outward-interval verification,
          and bit-for-bit <code>SHA256SUMS.txt</code> manifests. External peer review has not yet taken place;
          prior refereed literature that results rest on is explicitly marked <span class="ev-tag ev-cited">CITED</span>,
          and every unresolved mathematical gap is marked <span class="ev-tag ev-open">OPEN</span>.
        </p>
      </aside>

      <dl class="metrics-bar">
        <div><dt>Tier-1 Mirrored Releases</dt><dd>{total_releases} <span class="metric-sub">({total_concepts} Tier-1 Concepts &middot; {total_releases + 1}/{total_releases + 1} CI jobs; full Zenodo community = {total_concepts + 5} Concepts / {total_zenodo_versions} DOIs incl. 5 Tier-2 Lean libraries)</span></dd></div>
        <div><dt>Lean 4.34.1 Targets</dt><dd>{total_targets} <span class="metric-sub">({total_lean_modules} modules, 0 Classical.choice)</span></dd></div>
        <div><dt>Planted Controls Rejected</dt><dd>{total_planted}</dd></div>
        <div><dt>Bit-Identical Mirrored Files</dt><dd>{total_files}</dd></div>
      </dl>
    </section>

    <section class="panel" id="evidence-legend">
      <h2>Evidence Boundary Legend</h2>
      <div class="legend-grid">
        {"".join(legend_items)}
      </div>
    </section>

    <section class="releases-section" id="releases">
      <div class="section-head">
        <h2>Mirrored Zenodo Releases (<span id="release-count">{total_releases}</span> of {total_releases})</h2>
        <div class="controls-bar">
          <label class="sr-only" for="release-search">Filter releases by keyword, slug, DOI, or researcher</label>
          <input id="release-search" class="search-input" type="search" placeholder="Search slug, DOI, topic, or credited author...">
          <div class="domain-filters" role="group" aria-label="Filter by AMS/MSC subject category">
            {"".join(category_buttons)}
          </div>
        </div>
      </div>

      <div class="release-list" id="release-list">
{chr(10).join(category_sections_html)}
      </div>
      <p id="no-results" class="empty-state" hidden>No mirrored releases match your current search and subject category filter.</p>
    </section>

    <section class="panel" id="collections">
      <h2>Own Collections &amp; Certified Tables</h2>
      <p>
        <strong>Binary Strength-4 Covering Arrays <code>CAN(4, k, 2)</code> &mdash; Own Collection Table:</strong>
        15 maximal-width arrays covering 77 distinct widths (<code>k = 200..208</code>, <code>223..232</code>, <code>325..382</code>;
        <code>5,599,451,567</code> four-subsets exhaustively verified, <span class="ev-tag ev-computed">COMPUTED</span>), hosted with exact SHA-256 hashes,
        zero-dependency C99 + Python + Lean 4.34.1 checkers, and direct links to Zenodo DOI <code>10.5281/zenodo.24574179</code>.
      </p>
      <div class="card-actions">
        <a class="btn btn-primary" href="collections/can4k2/index.html">Open CAN(4, k, 2) Collection Table</a>
        <a class="btn btn-secondary" href="releases/gcy-p35/index.html">Inspect gcy-p35 Deposit</a>
        <a class="btn btn-secondary" href="https://github.com/{esc(registry['repository'])}/blob/main/collections/can4k2-table.json" target="_blank" rel="noopener">Machine-Readable JSON</a>
      </div>
    </section>

    <section class="panel" id="verify">
      <h2>Verify Checksums Locally (Browser &amp; Offline CLI)</h2>
      <div class="verify-grid">
        <div class="verify-box">
          <h3>In-Browser Local SHA-256 Check</h3>
          <p>
            Select any Zenodo <code>.zip</code> archive or inner file downloaded to your machine. Your browser computes
            its SHA-256 locally using the Web Crypto API (<code>crypto.subtle.digest</code>) &mdash; zero bytes leave your computer &mdash;
            and compares it against all {len(checksum_index)} pinned archive and inner-file hashes in this mirror.
          </p>
          <div class="dropzone" id="sha-dropzone">
            <input type="file" id="sha-file-input" aria-label="Choose a local file to hash with SHA-256">
            <label for="sha-file-input" class="btn btn-secondary">Choose File to Verify SHA-256</label>
            <span class="drop-hint">or drag and drop a downloaded archive here</span>
          </div>
          <div id="sha-result" class="sha-result" aria-live="polite"></div>
        </div>

        <div class="verify-box">
          <h3>Offline Terminal Verification</h3>
          <p>Clone this mirror and replay all checksums, Python certificate checks, and Lean 4.34.1 proofs offline:</p>
          <pre class="code-block"><code>git clone https://github.com/{esc(registry['repository'])}.git
cd GoCheckYourself-Releases

# 1. Hygiene, schema, and 100% SHA256SUMS.txt audit
python -O -I scripts/audit_repo.py

# 2. Fast Python + SHA256SUMS verification across all deposits
python -O -I scripts/verify_all.py --skip-lean

# 3. Full Python + Lean 4.34.1 (trustLevel = 0) replay
python -O -I scripts/verify_all.py</code></pre>
          <p class="small-note">
            To hash a downloaded Zenodo <code>.zip</code> manually:
            <code>sha256sum &lt;file.zip&gt;</code> (Linux),
            <code>shasum -a 256 &lt;file.zip&gt;</code> (macOS), or
            <code>Get-FileHash -Algorithm SHA256 &lt;file.zip&gt;</code> (PowerShell).
          </p>
        </div>
      </div>
    </section>

    <section class="panel" id="shoulders">
      <h2>Standing on the Shoulders of Giants <span class="ev-tag ev-cited">CITED</span></h2>
      <p class="section-intro">
        Every deposit builds directly on foundational theorems, published benchmarks, open datasets, and
        recent mathematical preprints by earlier researchers. Full primary-source references and DOIs appear
        inside each deposit's bundled manuscript.
      </p>
      <div class="shoulders-grid">
        {"".join(shoulders_blocks)}
      </div>
    </section>"""

    checksum_json = json.dumps(checksum_index, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    return render_shell(
        page_title="Go Check Yourself — Zenodo Releases Mirror (The GCY Standard)",
        description="Bit-identical GitHub mirror and offline verification index for published Go Check Yourself Zenodo deposits.",
        rel_root="",
        active_nav="index",
        body_html=body,
        extra_script_json=checksum_json,
    )


def build_release_page(
    registry: dict[str, Any],
    rel: dict[str, Any],
    mirror: dict[str, dict[str, Any]] | dict[str, Any],
) -> str:
    slug = rel["slug"]
    bundle_dir = RELEASES_DIR / slug / rel["bundle_root_dir"]
    manuscript_path = bundle_dir / rel["manuscript_relpath"]
    if rel.get("overview_summary_paragraphs"):
        overview_html = "\n".join(f"<p>{fmt_inline_md(p)}</p>" for p in rel["overview_summary_paragraphs"])
    else:
        overview_html = extract_manuscript_overview_html(manuscript_path, max_blocks=16)

    concept_badge = ""
    if rel.get("concept_doi"):
        concept_badge = (
            f'<a href="https://doi.org/{esc(rel["concept_doi"])}" target="_blank" rel="noopener">'
            f'{inline_doi_svg(rel["concept_doi"], label="CONCEPT DOI")}</a>'
        )

    comp_html = ""
    if rel.get("companion_artifacts"):
        rows = []
        for comp in rel["companion_artifacts"]:
            rows.append(
                f"<tr>"
                f"<td><code>{esc(comp['filename'])}</code><br><span class=\"small-note\">{esc(comp['description'])}</span></td>"
                f"<td>{esc(fmt_bytes(int(comp['size_bytes'])))}</td>"
                f"<td><code>{esc(comp['sha256'])}</code> <button type=\"button\" class=\"copy-btn\" data-copy=\"{esc(comp['sha256'])}\">Copy</button></td>"
                f"<td><code>{esc(comp['md5'])}</code></td>"
                f"<td><a href=\"{esc(comp['download_url'])}\" target=\"_blank\" rel=\"noopener\">Zenodo Download</a></td>"
                f"</tr>"
            )
        comp_html = f"""      <div class="subpanel">
        <h3>Companion Zenodo Archive (Hosted on Zenodo, Pinned by Digest)</h3>
        <div class="table-wrap">
          <table>
            <thead><tr><th>Artifact</th><th>Size</th><th>SHA-256</th><th>MD5</th><th>Download</th></tr></thead>
            <tbody>{"".join(rows)}</tbody>
          </table>
        </div>
      </div>"""

    ev_rows = []
    for tag, detail in rel.get("evidence_breakdown", {}).items():
        ev_rows.append(
            f'<div class="ev-row"><span class="ev-tag ev-{esc(tag.lower())}">{esc(tag)}</span>'
            f"<p>{fmt_inline_md(detail)}</p></div>"
        )

    open_list = "".join(f"<li>{fmt_inline_md(o)}</li>" for o in rel["open_boundaries"])
    credit_list = "".join(f"<li>{esc(c)}</li>" for c in rel["credits"])

    related_html = ""
    if rel.get("related_links"):
        r_items = []
        for link in rel["related_links"]:
            r_items.append(
                f'<li><strong>{esc(link["relation"])}:</strong> '
                f'<a href="{esc(link["url"])}" target="_blank" rel="noopener">{esc(link["label"])}</a></li>'
            )
        related_html = f'<div class="subpanel"><h3>Related Links</h3><ul>{"".join(r_items)}</ul></div>'

    gh_base = f"https://github.com/{registry['repository']}/blob/main/releases/{slug}/{rel['bundle_root_dir']}"
    file_rows = []
    for item in mirror.get("inner_files", []):
        p = item["path"]
        file_rows.append(
            f"<tr>"
            f'<td><a href="{esc(gh_base)}/{esc(p)}" target="_blank" rel="noopener"><code>{esc(p)}</code></a></td>'
            f'<td class="num">{int(item["size_bytes"]):,} B</td>'
            f'<td><span class="le-tag">{esc(item["line_ending"])}</span></td>'
            f'<td><code title="{esc(item["sha256"])}">{esc(item["sha256"][:16])}&hellip;</code> '
            f'<button type="button" class="copy-btn" data-copy="{esc(item["sha256"])}">Copy</button></td>'
            f"</tr>"
        )

    axioms_str = ", ".join(rel["lean"]["allowed_axioms"]) if rel["lean"]["allowed_axioms"] else "[] (zero axioms)"
    skip_cmd_block = ""
    if rel["verification"].get("skip_lean_command"):
        skip_cmd = rel["verification"]["skip_lean_command"]
        skip_cmd_block = (
            f'<div class="cmd-line"><span class="hash-label">Python-only (--skip-lean)</span>'
            f"<code>{esc(skip_cmd)}</code>"
            f'<button type="button" class="copy-btn" data-copy="{esc(skip_cmd)}">Copy</button></div>'
        )
    exact_cmd_block = ""
    if rel["verification"].get("exact_stdlib_command"):
        exact_cmd = rel["verification"]["exact_stdlib_command"]
        exact_cmd_block = (
            f'<div class="cmd-line"><span class="hash-label">Pure Stdlib (--exact-stdlib)</span>'
            f"<code>{esc(exact_cmd)}</code>"
            f'<button type="button" class="copy-btn" data-copy="{esc(exact_cmd)}">Copy</button></div>'
        )

    extra_action_btn = ""
    if slug == "gcy-p35":
        extra_action_btn = (
            '\n        <a class="btn btn-secondary" href="../../collections/can4k2/index.html">'
            "Open Own CAN(4, k, 2) Collection Table</a>"
        )

    std_lbl = "The GCY Standard (G1–G11)" if rel.get("standard") == "GCY-2" else "The GCY Standard (Legacy 8-Gate)"
    bibtex = make_bibtex(rel)
    scope_html = f'<p class="scope-callout"><strong>Scope Note:</strong> {fmt_inline_md(rel["scope_note"])}</p>' if rel.get("scope_note") else ""
    cat_label = rel.get("category") or rel["domain"]
    sec_html = ""
    if rel.get("secondary_categories"):
        sec_joined = ", ".join(rel["secondary_categories"])
        sec_html = f'<div class="cross-tag-note">Also indexed under: <strong>{esc(sec_joined)}</strong></div>'

    body = f"""    <nav class="breadcrumb" aria-label="Breadcrumb">
      <a href="../../index.html">Archive</a> <span>/</span> <span>{esc(cat_label)}</span> <span>/</span> <span>{esc(slug)}</span>
    </nav>

    <section class="release-hero">
      <div class="card-meta">
        <span class="slug-code">{esc(slug)}</span>
        <span class="meta-sep">&middot;</span>
        <span class="domain-label">{esc(cat_label)}</span>
        <span class="meta-sep">&middot;</span>
        <span>Version {esc(rel['version'])}</span>
        <span class="meta-sep">&middot;</span>
        <span>Published UTC {esc(rel['publication_date'])}</span>
        <span class="meta-sep">&middot;</span>
        <span>Author: {esc(rel['author'])}</span>
        <span class="meta-sep">&middot;</span>
        <span>{esc(rel['license'])}</span>
      </div>
      <h1>{esc(rel['title'])}</h1>
      {sec_html}
      <p class="hero-lead">{fmt_inline_md(rel['headline_result'])}</p>
      <div class="card-tags">{render_evidence_tags(rel['evidence_tags'])}</div>
      <div class="badge-row">
        <a href="{esc(rel['doi_url'])}" target="_blank" rel="noopener">{inline_doi_svg(rel['version_doi'])}</a>
        {concept_badge}
      </div>
      <div class="card-actions">
        <a class="btn btn-primary" href="{esc(rel['record_url'])}" target="_blank" rel="noopener">Open Zenodo Record</a>
        <a class="btn btn-secondary" href="{esc(rel['archive_download_url'])}" target="_blank" rel="noopener">Download Official Zip ({esc(fmt_bytes(int(rel['archive_size_bytes'])))})</a>
        <a class="btn btn-secondary" href="https://github.com/{esc(registry['repository'])}/tree/main/releases/{esc(slug)}/{esc(rel['bundle_root_dir'])}" target="_blank" rel="noopener">Browse Unpacked Tree on GitHub</a>{extra_action_btn}
      </div>
      {scope_html}
    </section>

    <section class="panel">
      <h2>Archive Cryptographic Identity</h2>
      <div class="hash-grid">
        <div class="hash-line">
          <span class="hash-label">Archive Filename</span>
          <code>{esc(rel['archive_filename'])}</code>
          <span class="small-note">{esc(fmt_bytes(int(rel['archive_size_bytes'])))}</span>
        </div>
        <div class="hash-line">
          <span class="hash-label">Archive SHA-256</span>
          <code>{esc(rel['archive_sha256'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(rel['archive_sha256'])}">Copy</button>
        </div>
        <div class="hash-line">
          <span class="hash-label">Archive MD5</span>
          <code>{esc(rel['archive_md5'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(rel['archive_md5'])}">Copy</button>
        </div>
        <div class="hash-line">
          <span class="hash-label">Version DOI</span>
          <code>{esc(rel['version_doi'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(rel['version_doi'])}">Copy</button>
        </div>
      </div>
      {comp_html}
    </section>

    <section class="panel">
      <h2>Lean 4.34.1 &amp; Offline Verification Receipt</h2>
      <dl class="receipt-grid">
        <div><dt>Verification Standard &amp; Tier</dt><dd>{esc(std_lbl)} &middot; Tier {int(rel['verification']['gcy_tier'])}</dd></div>
        <div><dt>Lean Toolchain</dt><dd><code>{esc(rel['lean']['toolchain'])}</code> (Zero Mathlib)</dd></div>
        <div><dt>Kernel Replay</dt><dd><code>trustLevel = 0</code> &middot; {int(rel['lean']['modules'])} module(s) &middot; {int(rel['lean']['target_declarations'])} targets &middot; {int(rel['lean']['constants_replayed'])} constants</dd></div>
        <div><dt>Axiom Footprint</dt><dd><code>{esc(axioms_str)}</code> &middot; <code>0 Classical.choice</code></dd></div>
        <div><dt>Planted Negative Controls</dt><dd>{int(rel['lean']['planted_lean_controls_rejected'])} Lean + {int(rel['lean']['planted_python_controls_rejected'])} Python rejected</dd></div>
        <div><dt>Payload Integrity</dt><dd>{int(rel['verification']['sha256sums_entries'])} entries in <code>SHA256SUMS.txt</code> &middot; {int(rel['verification']['total_inner_files'])} total inner files &middot; {int(rel['verification']['crlf_preserved_files'])} CRLF-preserved</dd></div>
        <div><dt>Python Dependencies</dt><dd><code>{esc(", ".join(rel['verification']['python_dependencies']))}</code></dd></div>
        <div><dt>Expected Runtime</dt><dd>{esc(rel['verification']['expected_runtime_seconds'])}</dd></div>
      </dl>

      <h3>Offline Verification Commands</h3>
      <div class="cmd-stack">
        <div class="cmd-line">
          <span class="hash-label">Via Mirror Runner</span>
          <code>python -O -I scripts/verify_all.py --release {esc(slug)}</code>
          <button type="button" class="copy-btn" data-copy="python -O -I scripts/verify_all.py --release {esc(slug)}">Copy</button>
        </div>
        <div class="cmd-line">
          <span class="hash-label">Direct Bundle Run</span>
          <code>{esc(rel['verification']['command'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(rel['verification']['command'])}">Copy</button>
        </div>
        {skip_cmd_block}
        {exact_cmd_block}
      </div>
    </section>

    <section class="panel">
      <h2>Evidence Boundaries &amp; Explicit Open Limits</h2>
      <div class="ev-breakdown">
        {"".join(ev_rows)}
      </div>
      <h3>Open Boundaries <span class="ev-tag ev-open">OPEN</span></h3>
      <ul class="open-list">{open_list}</ul>
    </section>

    <section class="panel manuscript-overview">
      <h2>Bundled Manuscript Overview (<code>{esc(rel['manuscript_relpath'])}</code>)</h2>
      <p class="small-note">Excerpt rendered directly from the bit-identical mirrored manuscript. Read the complete file in <a href="{esc(gh_base)}/{esc(rel['manuscript_relpath'])}" target="_blank" rel="noopener"><code>{esc(rel['manuscript_relpath'])}</code></a>.</p>
      <div class="prose">
        {overview_html}
      </div>
    </section>

    <section class="panel">
      <h2>Bit-Identical Unpacked File Manifest ({len(mirror.get('inner_files', []))} files)</h2>
      <div class="table-wrap">
        <table>
          <thead><tr><th>Path inside <code>{esc(rel['bundle_root_dir'])}/</code></th><th class="num">Size</th><th>Line Ending</th><th>SHA-256</th></tr></thead>
          <tbody>
            {"".join(file_rows)}
          </tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <h2>Prior Work Credited <span class="ev-tag ev-cited">CITED</span></h2>
      <ul>{credit_list}</ul>
      {related_html}
      <div class="subpanel">
        <h3>BibTeX Citation</h3>
        <div class="bibtex-wrap">
          <pre class="code-block"><code>{esc(bibtex)}</code></pre>
          <button type="button" class="copy-btn" data-copy="{esc(bibtex)}">Copy BibTeX</button>
        </div>
      </div>
    </section>"""

    return render_shell(
        page_title=f"{slug} — {rel['short_title']} | Go Check Yourself Mirror",
        description=rel["summary"],
        rel_root="../../",
        active_nav="index",
        body_html=body,
    )


def build_standard_page(registry: dict[str, Any]) -> str:
    pillar_cards = []
    for pid, name, desc in GCY2_SIX_PILLARS:
        pillar_cards.append(
            f'<article class="gate-card">'
            f'<div class="gate-num">{esc(pid)}</div>'
            f'<h3>{esc(name)}</h3>'
            f"<p>{fmt_inline_md(desc)}</p>"
            f"</article>"
        )

    gate_cards = []
    for gate_id, name, desc in GCY_8_GATES:
        gate_cards.append(
            f'<article class="gate-card">'
            f'<div class="gate-num">{esc(gate_id)}</div>'
            f'<h3>{esc(name)}</h3>'
            f"<p>{fmt_inline_md(desc)}</p>"
            f"</article>"
        )

    tier_rows = []
    for tier, label, req in GCY_5_TIERS:
        tier_rows.append(
            f"<tr><td><strong>{esc(tier)}</strong></td><td>{esc(label)}</td><td>{fmt_inline_md(req)}</td></tr>"
        )

    legend_rows = []
    for tag, desc in EVIDENCE_LEGEND:
        legend_rows.append(
            f'<tr><td><span class="ev-tag ev-{esc(tag.lower())}">{esc(tag)}</span></td><td>{esc(desc)}</td></tr>'
        )

    body = f"""    <nav class="breadcrumb" aria-label="Breadcrumb">
      <a href="../index.html">Archive</a> <span>/</span> <span>The GCY Standard</span>
    </nav>

    <section class="release-hero">
      <p class="eyebrow">Specification &middot; The GCY Standard</p>
      <h1>The GCY Standard &amp; Bit-Identical GitHub Mirroring Architecture</h1>
      <p class="hero-lead">
        A reproducible mathematics archive requires two things at once: immutable archival DOIs on Zenodo and
        transparent, diffable, CI-verified source trees on GitHub. This mirror hosts both earlier 8-Gate
        deposits and current <strong>The GCY Standard</strong> deposits (Six Pillars mapped to Gates
        <code>G1</code>&ndash;<code>G11</code>, adding cryptographic B3+ kernel statement and helper pinning,
        fail-closed B4+ Lean version checks, zero-write replay, and optional <code>--exact-stdlib</code> modes).
      </p>
    </section>

    <section class="panel">
      <h2>The GCY Standard Six Pillars Mapped to Gates <code>G1</code>&ndash;<code>G11</code></h2>
      <div class="gates-grid">
        {"".join(pillar_cards)}
      </div>
      <p class="small-note">
        Full specification file: <a href="https://github.com/{esc(registry['repository'])}/blob/main/GCY-2-STANDARD.md" target="_blank" rel="noopener"><code>GCY-2-STANDARD.md</code></a>.
      </p>
    </section>

    <section class="panel">
      <h2>Earlier 8-Gate Pipeline &amp; Mirroring Contract</h2>
      <div class="gates-grid">
        {"".join(gate_cards)}
      </div>
    </section>

    <section class="panel">
      <h2>Objective 5-Tier Verification Ladder</h2>
      <div class="table-wrap">
        <table>
          <thead><tr><th>Tier</th><th>Classification</th><th>Mechanical Verification Requirement</th></tr></thead>
          <tbody>{"".join(tier_rows)}</tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <h2>Evidence Boundary Taxonomy (6 Labels)</h2>
      <div class="table-wrap">
        <table>
          <thead><tr><th>Label</th><th>Definition</th></tr></thead>
          <tbody>{"".join(legend_rows)}</tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <h2>Bit-Identical Mirror Layout &amp; Line-Ending Guarantee</h2>
      <p>
        Each mirrored release lives under <code>releases/&lt;slug&gt;/</code> with two strictly separated layers:
      </p>
      <ul>
        <li><code>releases/&lt;slug&gt;/ZENODO-MIRROR.json</code> &mdash; pins the official Zenodo record ID, Version DOI, Concept DOI (when recorded), archive <code>.zip</code> byte size, SHA-256, MD5, direct Zenodo download URL, companion archive digests, and full inner file inventory.</li>
        <li><code>releases/&lt;slug&gt;/&lt;bundle_root_dir&gt;/</code> &mdash; the exact, unmodified unpacked directory of the published Zenodo zip. Keeping zero extra files inside <code>&lt;bundle_root_dir&gt;/</code> ensures strict <code>rglob</code> manifest verifiers pass identically on GitHub clones and fresh Zenodo unzips.</li>
      </ul>
      <p>
        The root <code>.gitattributes</code> marks <code>releases/** -text</code> so Git never rewrites line endings inside mirrored payloads, preserving hash-pinned <code>CRLF</code> certificates across Windows, Linux, and macOS.
      </p>
    </section>

    <section class="panel">
      <h2>One-Command Ingestion for Future Zenodo Releases</h2>
      <pre class="code-block"><code># 1. Ingest any newly published Zenodo zip, verify SHA256SUMS.txt,
#    update registry/releases.json, and rebuild README.md + docs/
python -I scripts/mirror_release.py \\
  --zip path/to/gcy-&lt;slug&gt;.zip \\
  --slug gcy-&lt;slug&gt; \\
  --record-id &lt;ZENODO_RECORD_ID&gt; \\
  --doi 10.5281/zenodo.&lt;ZENODO_RECORD_ID&gt; \\
  --version 1.0.0 \\
  --publication-date YYYY-MM-DD \\
  --domain "&lt;Domain&gt;" \\
  --title "&lt;Exact Zenodo Title&gt;"

# 2. Run the zero-defect pre-push audit gate
python -O -I scripts/audit_repo.py

# 3. Replay the new release offline (Python + Lean 4.34.1)
python -O -I scripts/verify_all.py --release gcy-&lt;slug&gt;</code></pre>
      <p class="small-note">
        Specifications: <a href="https://github.com/{esc(registry['repository'])}/blob/main/GCY-2-STANDARD.md" target="_blank" rel="noopener"><code>GCY-2-STANDARD.md</code></a>
        &middot; <a href="https://github.com/{esc(registry['repository'])}/blob/main/STANDARD.md" target="_blank" rel="noopener"><code>STANDARD.md</code></a>
        &middot; JSON Schema Draft 2020-12: <a href="https://github.com/{esc(registry['repository'])}/blob/main/schema/release.schema.json" target="_blank" rel="noopener"><code>schema/release.schema.json</code></a>.
      </p>
    </section>"""

    return render_shell(
        page_title="The GCY Standard & Mirroring Architecture | Go Check Yourself",
        description="The GCY Standard Six Pillars (G1-G11), earlier 8-Gate pipeline, 5-tier ladder, and bit-identical Zenodo-to-GitHub mirroring architecture.",
        rel_root="../",
        active_nav="standard",
        body_html=body,
    )


def build_can4k2_collection_page(registry: dict[str, Any], data: dict[str, Any]) -> str:
    counts = data["summary_counts"]
    arch = data["release_archive"]
    gh_repo = registry["repository"]
    gh_p35_base = f"https://github.com/{gh_repo}/blob/main/releases/gcy-p35/gcy-p35-covering-arrays-can4-v1"

    def fmt_diff(val: int) -> str:
        if val < 0:
            return f"<strong>{val}</strong>"
        return str(val)

    arr_rows = []
    for a in data["maximal_arrays"]:
        wmin, wmax = int(a["covered_width_min"]), int(a["covered_width_max"])
        widths_str = str(wmin) if wmin == wmax else f"{wmin}..{wmax}"
        arr_rows.append(
            "<tr>"
            f'<td><a href="{esc(gh_p35_base)}/{esc(a["archive_file"])}" target="_blank" rel="noopener"><code>{esc(a["id"])}</code></a></td>'
            f"<td><code>{esc(widths_str)}</code></td>"
            f'<td class="num"><code>{int(a["k"])}</code></td>'
            f'<td class="num"><strong>{int(a["N"])}</strong></td>'
            f'<td class="num">{int(a["public_table_2026_11_27_all_N_at_k"])}</td>'
            f'<td class="num">{fmt_diff(int(a["diff_vs_public_all_at_k"]))}</td>'
            f'<td class="num">{int(a["public_table_2026_11_27_third_party_N_at_k"])}</td>'
            f'<td class="num">{fmt_diff(int(a["diff_vs_public_third_party_at_k"]))}</td>'
            f'<td class="num">{int(a["colbourn_2024_11_N_at_k"])}</td>'
            f'<td class="num">{fmt_diff(int(a["diff_vs_colbourn_2024_11_at_k"]))}</td>'
            f'<td class="num">{int(a["four_subsets"]):,}</td>'
            f"<td>{esc(a['ancestry'])}</td>"
            f'<td><code title="{esc(a["canonical_spaced_sha256"])}">{esc(a["canonical_spaced_sha256"][:16])}&hellip;</code></td>'
            "</tr>"
        )

    width_rows = []
    for w in data["widths"]:
        width_rows.append(
            "<tr>"
            f'<td class="num"><code>{int(w["k"])}</code></td>'
            f'<td class="num"><strong>{int(w["our_N"])}</strong></td>'
            f'<td><a href="{esc(gh_p35_base)}/{esc(w["parent_array_file"])}" target="_blank" rel="noopener"><code>{esc(w["parent_array_id"])}</code></a></td>'
            f'<td class="num">{int(w["public_table_2026_11_27_all_N"])}</td>'
            f'<td class="num">{fmt_diff(int(w["diff_vs_public_all"]))}</td>'
            f'<td class="num">{int(w["public_table_2026_11_27_third_party_N"])}</td>'
            f'<td class="num">{fmt_diff(int(w["diff_vs_public_third_party"]))}</td>'
            f'<td class="num">{int(w["colbourn_2024_11_N"])}</td>'
            f'<td class="num">{fmt_diff(int(w["diff_vs_colbourn_2024_11"]))}</td>'
            f'<td class="num">{int(w["recursive_lower_bound_4can2"])}</td>'
            "</tr>"
        )

    body = f"""    <nav class="breadcrumb" aria-label="Breadcrumb">
      <a href="../../index.html">Archive</a> <span>/</span> <span>Collections</span> <span>/</span> <span>CAN(4, k, 2)</span>
    </nav>

    <section class="release-hero">
      <p class="eyebrow">Own Collection Table &middot; Arrays &amp; Offline Checkers Only</p>
      <h1>Binary Strength-4 Covering Arrays <code>CAN(4, k, 2)</code> &mdash; Own Collection Table</h1>
      <p class="hero-lead">
        15 maximal-width binary strength-4 covering arrays (<code>t = 4, v = 2</code>) covering 77 distinct widths
        (<code>k = 200..208</code>, <code>223..232</code>, <code>325..382</code>), archived verbatim in
        <code>{esc(arch['filename'])}</code> under CC BY 4.0 with explicit third-party starting-array credits preserved per row.
        This collection publishes arrays, exhaustive C99/Python/Lean checkers, and Zenodo archival links only.
      </p>
      <div class="card-tags">{render_evidence_tags(['PROVED', 'COMPUTED', 'CITED', 'OPEN'])}</div>
      <div class="badge-row">
        <a href="{esc(data['zenodo_url'])}" target="_blank" rel="noopener">{inline_doi_svg(data['zenodo_doi'])}</a>
        <a href="https://doi.org/{esc(data['zenodo_concept_doi'])}" target="_blank" rel="noopener">{inline_doi_svg(data['zenodo_concept_doi'], label='CONCEPT DOI')}</a>
      </div>
      <div class="card-actions">
        <a class="btn btn-primary" href="../../releases/gcy-p35/index.html">Inspect gcy-p35 Deposit &amp; Manifest</a>
        <a class="btn btn-secondary" href="{esc(data['zenodo_record_url'])}" target="_blank" rel="noopener">Open Zenodo Record</a>
        <a class="btn btn-secondary" href="https://github.com/{esc(gh_repo)}/blob/main/collections/can4k2-table.md" target="_blank" rel="noopener">Markdown Table</a>
        <a class="btn btn-secondary" href="https://github.com/{esc(gh_repo)}/blob/main/collections/can4k2-table.json" target="_blank" rel="noopener">JSON Data</a>
      </div>
      <dl class="metrics-bar">
        <div><dt>Maximal-Width Arrays</dt><dd>{int(counts['maximal_width_arrays'])} <span class="metric-sub">{int(counts['own_paley_359_arrays'])} Paley-359 + {int(counts['smolen_start_arrays'])} Smolen CC BY 4.0 start</span></dd></div>
        <div><dt>Distinct Widths</dt><dd>{int(counts['distinct_widths_in_collection'])} <span class="metric-sub">k = 200..208, 223..232, 325..382</span></dd></div>
        <div><dt>Below Live ca-tools All</dt><dd>{int(counts['widths_strictly_below_public_all_2026_11_27'])} <span class="metric-sub">diff -1 to -4 runs ({int(counts['widths_matching_sonny_2026_11_04_entries'])} matching prior Sonny entries)</span></dd></div>
        <div><dt>Four-Subsets Checked</dt><dd>{int(counts['total_four_subsets_verified']):,} <span class="metric-sub">0 uncovered quadruples; 1/1 flipped control caught</span></dd></div>
      </dl>
    </section>

    <section class="panel">
      <h2>Archive Identity &amp; Evidence Boundaries</h2>
      <div class="hash-grid">
        <div class="hash-line">
          <span class="hash-label">Archive Filename</span>
          <code>{esc(arch['filename'])}</code>
          <span class="small-note">{esc(fmt_bytes(int(arch['size_bytes'])))}</span>
        </div>
        <div class="hash-line">
          <span class="hash-label">Archive SHA-256</span>
          <code>{esc(arch['sha256'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(arch['sha256'])}">Copy</button>
        </div>
        <div class="hash-line">
          <span class="hash-label">Archive MD5</span>
          <code>{esc(arch['md5'])}</code>
          <button type="button" class="copy-btn" data-copy="{esc(arch['md5'])}">Copy</button>
        </div>
        <div class="hash-line">
          <span class="hash-label">Table Snapshot UTC</span>
          <code>{esc(data['checked_utc'])}</code>
          <span class="small-note">Live <code>ca-tools</code> commit <code>697325b9df32</code> &amp; Colbourn Nov 2024 via <code>ugroempi/CAs</code></span>
        </div>
      </div>
      <div class="subpanel ev-breakdown">
        <div class="ev-row"><span class="ev-tag ev-proved">PROVED</span><p>Lean 4.34.1 soundness &amp; 5 concrete showcase arrays (<code>trustLevel = 0</code>, <code>0 Classical.choice</code>, <code>col_delete_monotone</code> column-deletion monotonicity).</p></div>
        <div class="ev-row"><span class="ev-tag ev-computed">COMPUTED</span><p>Full 15/15 maximal-width arrays (<code>5,599,451,567</code> four-subsets) exhaustively verified with <code>0</code> uncovered quadruples; single-bit flipped control <code>k348-N170_one_flip.txt</code> rejected with missing quadruple <code>1000</code> on columns <code>(1, 4, 6, 10)</code>.</p></div>
        <div class="ev-row"><span class="ev-tag ev-cited">CITED</span><p>Public comparison table values read on <code>2026-11-27</code> (<code>ca-tools</code> and Colbourn Nov 2024 baseline) plus Paley (1933) and C. P. B. Smolen CC BY 4.0 starting arrays.</p></div>
        <div class="ev-row"><span class="ev-tag ev-open">OPEN</span><p>Exact <code>CAN(4, k, 2)</code> for <code>k &gt;= 200</code> remains OPEN (recursive lower bound <code>4 * CAN(2, k-2, 2)</code> equals <code>44</code> for <code>k = 200..208</code> and <code>48</code> for <code>k = 223..382</code>, leaving gaps of <code>99</code> to <code>126</code> rows).</p></div>
      </div>
    </section>

    <section class="panel">
      <h2>15 Maximal-Width Arrays (<code>t = 4, v = 2</code>)</h2>
      <p class="small-note">
        Every array file is archived verbatim inside <code>{esc(arch['filename'])}</code> (DOI <code>{esc(data['zenodo_doi'])}</code>) under <code>certificates/can4/</code>.
        By column-deletion monotonicity, deleting trailing columns from any <code>CA(N; 4, k_max, 2)</code> yields a valid <code>CA(N; 4, k, 2)</code> for every <code>k &lt;= k_max</code>.
      </p>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>ID</th>
              <th>Widths</th>
              <th class="num">k_max</th>
              <th class="num">Our N</th>
              <th class="num">ca-tools All</th>
              <th class="num">Diff (All)</th>
              <th class="num">ca-tools 3rd-Party</th>
              <th class="num">Diff (3rd)</th>
              <th class="num">Colbourn Nov 2024</th>
              <th class="num">Diff (Colb.)</th>
              <th class="num">Four-Subsets</th>
              <th>Ancestry &amp; Credit</th>
              <th>Canonical SHA-256</th>
            </tr>
          </thead>
          <tbody>
            {"".join(arr_rows)}
          </tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <h2>Full 77-Width Comparison Table (as read <code>2026-11-27</code>)</h2>
      <p class="small-note">
        48 widths sit strictly below all entries in live <code>ca-tools</code> (<code>2026-11-27</code>), 29 match Sonny's earlier <code>2026-11-04</code> entries,
        77/77 sit strictly below all third-party entries in <code>ca-tools</code> and Colbourn Nov 2024, and 136 total widths across <code>k = 4..382</code> sit strictly below Colbourn Nov 2024 via column deletion.
      </p>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th class="num">Width k</th>
              <th class="num">Our N</th>
              <th>Parent Array</th>
              <th class="num">ca-tools All</th>
              <th class="num">Diff (All)</th>
              <th class="num">ca-tools 3rd-Party</th>
              <th class="num">Diff (3rd)</th>
              <th class="num">Colbourn Nov 2024</th>
              <th class="num">Diff (Colb.)</th>
              <th class="num">Lower Bound 4*CAN(2,k-2,2)</th>
            </tr>
          </thead>
          <tbody>
            {"".join(width_rows)}
          </tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <h2>Offline Verification (Checkers Only)</h2>
      <p>Verify all 15 arrays directly from this mirror or from the canonical Zenodo download:</p>
      <pre class="code-block"><code># 1. Verify via unified mirror runner (or unpack gcy-p35-covering-arrays-can4-v1.zip from Zenodo)
python -O -I scripts/verify_all.py --release gcy-p35

# 2. Or compile and run the zero-dependency C99 checker shipped inside the archive
cd releases/gcy-p35/gcy-p35-covering-arrays-can4-v1
cc -O3 -std=c99 -Wall -Wextra scripts/check_ca4_exhaustive.c -o check_ca4_exhaustive
./check_ca4_exhaustive certificates/can4/k382-N174.txt</code></pre>
    </section>

    <section class="panel">
      <h2>Credits &amp; References <span class="ev-tag ev-cited">CITED</span></h2>
      <ul>
        <li>R. E. A. C. Paley (1933), <em>On Orthogonal Matrices</em>, <em>J. Math. Phys.</em> 12, 311&ndash;320, DOI <code>10.1002/sapm1933121311</code>.</li>
        <li>G. O. H. Katona (1973), <em>Period. Math. Hungar.</em> 3, 19&ndash;26; D. J. Kleitman &amp; J. Spencer (1973), <em>Discrete Math.</em> 6(3), 255&ndash;262.</li>
        <li>C. J. Colbourn (2004), <em>Le Matematiche</em> 59, 125&ndash;172; Colbourn Covering Array Tables (Nov 2024 snapshot preserved via U. Gr&ouml;mping, CRAN package <code>CAs</code>).</li>
        <li>J. Lawrence, R. N. Kacker, Y. Lei, D. R. Kuhn &amp; M. Forbes (2011), <em>Electron. J. Combin.</em> 18(1), #P84.</li>
        <li>P. Nayeri, C. J. Colbourn &amp; G. Konjevod (2013), <em>European J. Combin.</em> 34(1), 91&ndash;103.</li>
        <li>J. Torres-Jimenez &amp; E. Rodriguez-Tello (2012), <em>Inform. Sci.</em> 185(1), 137&ndash;152.</li>
        <li>C. P. B. Smolen (2026), <code>ca-tools</code>, CC BY 4.0 starting arrays <code>CA(141; 4, 199, 2)</code> and <code>CA(165; 4, 324, 2)</code> and MIT-licensed table <code>table/ca_table.csv</code>.</li>
      </ul>
    </section>"""

    return render_shell(
        page_title="CAN(4, k, 2) Own Collection Table | Go Check Yourself Mirror",
        description="Sonny's own 15-array, 77-width binary strength-4 covering array CAN(4, k, 2) collection table with exact SHA-256 hashes, offline checkers, and Zenodo DOI 10.5281/zenodo.24574179.",
        rel_root="../../",
        active_nav="collections",
        body_html=body,
    )


def write_assets() -> None:
    assets_dir = DOCS_DIR / "assets"
    assets_dir.mkdir(parents=True, exist_ok=True)

    css = """/* Go Check Yourself — Editorial Paper & Night Stylesheet (Zero External Assets) */
:root {
  --bg: #FAF8F4;
  --surface: #F3EFE6;
  --card: #FFFFFF;
  --ink: #171A1F;
  --ink-muted: #4E5663;
  --rule: #DDD6C9;
  --rule-strong: #BFB5A4;
  --accent: #1B4965;
  --accent-hover: #123348;
  --accent-tint: #EDF4F8;
  --code-bg: #F4F1EA;
  --notice-bg: #FBF6EC;
  --notice-border: #B57B2C;
  --proved-fg: #145334;
  --proved-bg: #EAF5EE;
  --proved-bd: #8FC4A4;
  --computed-fg: #7D4608;
  --computed-bg: #FDF4E6;
  --computed-bd: #DEB375;
  --conditional-fg: #0F5257;
  --conditional-bg: #EBF7F8;
  --conditional-bd: #7CBAC0;
  --cited-fg: #334155;
  --cited-bg: #F1F5F9;
  --cited-bd: #CBD5E1;
  --conjectured-fg: #3730A3;
  --conjectured-bg: #EEF2FF;
  --conjectured-bd: #A5B4FC;
  --open-fg: #881C1C;
  --open-bg: #FDEEEE;
  --open-bd: #E2A2A2;
  --font-serif: Georgia, "Iowan Old Style", "Palatino Linotype", "Book Antiqua", serif;
  --font-sans: system-ui, -apple-system, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  --font-mono: ui-monospace, "Cascadia Mono", "SFMono-Regular", Consolas, "Liberation Mono", monospace;
}

html[data-theme="night"] {
  --bg: #11151B;
  --surface: #171D26;
  --card: #1B222D;
  --ink: #EDE9E0;
  --ink-muted: #A4AEBC;
  --rule: #2B3544;
  --rule-strong: #435166;
  --accent: #74B0D6;
  --accent-hover: #97C7E5;
  --accent-tint: #1B2B3A;
  --code-bg: #131922;
  --notice-bg: #221D15;
  --notice-border: #C49144;
  --proved-fg: #8BE0AE;
  --proved-bg: #122B1E;
  --proved-bd: #2D6B48;
  --computed-fg: #F4C47C;
  --computed-bg: #2C2111;
  --computed-bd: #7A541D;
  --conditional-fg: #7DD3DC;
  --conditional-bg: #112A2E;
  --conditional-bd: #2C737B;
  --cited-fg: #CBD5E1;
  --cited-bg: #1E293B;
  --cited-bd: #475569;
  --conjectured-fg: #C7D2FE;
  --conjectured-bg: #1E1B4B;
  --conjectured-bd: #4F46E5;
  --open-fg: #F7A8A8;
  --open-bg: #311717;
  --open-bd: #853636;
}

*, *::before, *::after { box-sizing: border-box; }
html { font-size: 16px; scroll-behavior: smooth; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--ink);
  font-family: var(--font-sans);
  line-height: 1.6;
  -webkit-font-smoothing: antialiased;
}

.skip-link {
  position: absolute;
  left: -9999px;
  top: 0;
  background: var(--accent);
  color: #FAF8F4;
  padding: 0.5rem 0.9rem;
  z-index: 100;
}
.skip-link:focus { left: 0.75rem; top: 0.75rem; }
.sr-only {
  position: absolute; width: 1px; height: 1px;
  padding: 0; margin: -1px; overflow: hidden; clip: rect(0,0,0,0); border: 0;
}

a { color: var(--accent); text-decoration: underline; text-underline-offset: 2px; }
a:hover { color: var(--accent-hover); }
a:focus-visible, button:focus-visible, input:focus-visible, summary:focus-visible {
  outline: 2px solid var(--accent);
  outline-offset: 2px;
}

code {
  font-family: var(--font-mono);
  font-size: 0.87em;
  background: var(--code-bg);
  padding: 0.1rem 0.3rem;
  border-radius: 2px;
  border: 1px solid var(--rule);
  word-break: break-word;
}
pre {
  background: var(--code-bg);
  border: 1px solid var(--rule);
  border-radius: 3px;
  padding: 0.9rem 1rem;
  overflow-x: auto;
  margin: 0.75rem 0;
}
pre code {
  background: transparent;
  border: none;
  padding: 0;
  font-size: 0.84rem;
  line-height: 1.5;
  word-break: normal;
}

.container {
  max-width: 1080px;
  margin: 0 auto;
  padding: 0 1.25rem;
}

/* Masthead */
.site-header {
  background: var(--card);
  border-bottom: 2px solid var(--ink);
  position: sticky;
  top: 0;
  z-index: 40;
}
.header-inner {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem 1.25rem;
  padding-top: 0.85rem;
  padding-bottom: 0.85rem;
}
.brand {
  display: inline-flex;
  align-items: center;
  gap: 0.75rem;
  text-decoration: none;
  color: var(--ink);
}
.brand:hover { color: var(--ink); }
.brand-mark {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  font-family: var(--font-mono);
  font-weight: 700;
  font-size: 0.85rem;
  letter-spacing: 0.08em;
  padding: 0.3rem 0.5rem;
  border: 1.5px solid var(--ink);
  border-bottom: 3px solid var(--accent);
  border-radius: 2px;
  background: var(--bg);
}
.brand-text { display: flex; flex-direction: column; line-height: 1.2; }
.brand-name {
  font-family: var(--font-serif);
  font-weight: 700;
  font-size: 1.05rem;
  letter-spacing: 0.09em;
}
.brand-sub { font-size: 0.78rem; color: var(--ink-muted); }

.site-nav {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem 0.95rem;
  font-size: 0.88rem;
}
.site-nav a {
  text-decoration: none;
  color: var(--ink-muted);
  padding: 0.25rem 0;
  border-bottom: 2px solid transparent;
}
.site-nav a:hover, .site-nav a.is-active {
  color: var(--ink);
  border-bottom-color: var(--accent);
}
.theme-toggle {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  background: var(--surface);
  color: var(--ink);
  border: 1px solid var(--rule-strong);
  border-radius: 2px;
  padding: 0.28rem 0.6rem;
  cursor: pointer;
}
.theme-toggle:hover { border-color: var(--accent); color: var(--accent); }

/* Hero & Typography */
main { padding-top: 2rem; padding-bottom: 3.5rem; }
.eyebrow {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  text-transform: uppercase;
  letter-spacing: 0.09em;
  color: var(--accent);
  margin: 0 0 0.4rem 0;
}
h1, h2, h3, h4 {
  font-family: var(--font-serif);
  font-weight: 700;
  line-height: 1.25;
  color: var(--ink);
}
h1 { font-size: clamp(1.7rem, 3vw, 2.35rem); margin: 0 0 0.75rem 0; }
h2 {
  font-size: 1.35rem;
  margin: 0 0 1rem 0;
  padding-bottom: 0.45rem;
  border-bottom: 1px solid var(--rule);
}
h3 { font-size: 1.08rem; margin: 1.1rem 0 0.5rem 0; }
h4 { font-size: 0.96rem; margin: 0.85rem 0 0.35rem 0; }
.hero-lead {
  font-size: 1.04rem;
  color: var(--ink-muted);
  max-width: 78ch;
  margin: 0 0 1.25rem 0;
}

/* Honest Archive Notice */
.notice-banner {
  background: var(--notice-bg);
  border: 1px solid var(--notice-border);
  border-left: 4px solid var(--notice-border);
  border-radius: 2px;
  padding: 0.95rem 1.15rem;
  margin: 1.25rem 0 1.5rem 0;
}
.notice-title {
  font-family: var(--font-serif);
  font-weight: 700;
  font-size: 0.98rem;
  margin-bottom: 0.35rem;
}
.notice-banner p { margin: 0; font-size: 0.92rem; color: var(--ink); }

/* Metrics Ledger Bar */
.metrics-bar {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
  gap: 0.75rem;
  margin: 0 0 2rem 0;
}
.metrics-bar > div {
  background: var(--card);
  border: 1px solid var(--rule);
  border-top: 2px solid var(--accent);
  border-radius: 2px;
  padding: 0.85rem 1rem;
}
.metrics-bar dt {
  font-family: var(--font-mono);
  font-size: 0.73rem;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--ink-muted);
  margin-bottom: 0.2rem;
}
.metrics-bar dd {
  margin: 0;
  font-family: var(--font-serif);
  font-size: 1.45rem;
  font-weight: 700;
}
.metric-sub {
  display: block;
  font-family: var(--font-sans);
  font-size: 0.78rem;
  font-weight: 400;
  color: var(--ink-muted);
}

/* Panels */
.panel {
  background: var(--card);
  border: 1px solid var(--rule);
  border-radius: 2px;
  padding: 1.35rem 1.5rem;
  margin: 0 0 1.75rem 0;
}
.subpanel { margin-top: 1.35rem; padding-top: 1rem; border-top: 1px solid var(--rule); }
.small-note { font-size: 0.85rem; color: var(--ink-muted); }

/* Architectural Evidence Tags (Zero Capsule Pills) */
.ev-tag {
  display: inline-block;
  font-family: var(--font-mono);
  font-size: 0.71rem;
  font-weight: 700;
  letter-spacing: 0.05em;
  padding: 0.14rem 0.45rem;
  border-radius: 2px;
  border: 1px solid var(--rule);
  vertical-align: middle;
}
.ev-proved { color: var(--proved-fg); background: var(--proved-bg); border-color: var(--proved-bd); }
.ev-computed { color: var(--computed-fg); background: var(--computed-bg); border-color: var(--computed-bd); }
.ev-conditional { color: var(--conditional-fg); background: var(--conditional-bg); border-color: var(--conditional-bd); }
.ev-cited { color: var(--cited-fg); background: var(--cited-bg); border-color: var(--cited-bd); }
.ev-conjectured { color: var(--conjectured-fg); background: var(--conjectured-bg); border-color: var(--conjectured-bd); }
.ev-open { color: var(--open-fg); background: var(--open-bg); border-color: var(--open-bd); }

.legend-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(190px, 1fr));
  gap: 0.9rem;
}
.legend-item {
  background: var(--surface);
  border: 1px solid var(--rule);
  border-radius: 2px;
  padding: 0.75rem 0.85rem;
}
.legend-item p { margin: 0.45rem 0 0 0; font-size: 0.84rem; color: var(--ink-muted); }

/* Controls & Search */
.section-head { margin-bottom: 1.15rem; }
.controls-bar {
  display: flex;
  flex-direction: column;
  gap: 0.75rem;
  margin-top: 0.75rem;
}
.search-input {
  width: 100%;
  max-width: 480px;
  padding: 0.55rem 0.75rem;
  font-size: 0.92rem;
  font-family: var(--font-sans);
  color: var(--ink);
  background: var(--card);
  border: 1px solid var(--rule-strong);
  border-radius: 2px;
}
.domain-filters {
  display: flex;
  flex-wrap: wrap;
  gap: 0.4rem;
}
.filter-btn {
  font-family: var(--font-sans);
  font-size: 0.82rem;
  padding: 0.34rem 0.7rem;
  background: var(--card);
  color: var(--ink-muted);
  border: 1px solid var(--rule-strong);
  border-radius: 2px;
  cursor: pointer;
}
.filter-btn:hover { border-color: var(--accent); color: var(--ink); }
.filter-btn.is-selected {
  background: var(--accent);
  color: #FAF8F4;
  border-color: var(--accent);
}

/* Subject Category Groups */
.category-group {
  margin-bottom: 2rem;
}
.category-header {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.5rem 1rem;
  padding-bottom: 0.55rem;
  margin-bottom: 1rem;
  border-bottom: 2px solid var(--rule-strong);
}
.category-heading {
  font-family: var(--font-serif);
  font-size: 1.2rem;
  margin: 0 0 0.2rem 0;
  color: var(--ink);
}
.category-desc {
  margin: 0;
  font-size: 0.86rem;
  color: var(--ink-muted);
}
.category-meta {
  display: flex;
  align-items: center;
  gap: 0.5rem;
  flex-shrink: 0;
}
.msc-tag {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--accent);
  background: var(--accent-tint);
  border: 1px solid var(--rule);
  padding: 0.12rem 0.45rem;
  border-radius: 2px;
}
.category-count {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  color: var(--ink-muted);
}
.category-cards {
  display: flex;
  flex-direction: column;
  gap: 1rem;
}
.cross-tag-note {
  font-size: 0.82rem;
  color: var(--ink-muted);
  margin: 0.25rem 0 0.55rem 0;
}
.cross-ref-card {
  background: var(--surface);
  border: 1px dashed var(--rule-strong);
  border-left: 3px solid var(--accent);
  border-radius: 2px;
  padding: 0.95rem 1.15rem;
}
.cross-ref-body {
  margin: 0.45rem 0 0.75rem 0;
  font-size: 0.9rem;
  color: var(--ink);
}

/* Release Cards */
.release-list { display: flex; flex-direction: column; gap: 1.15rem; margin-bottom: 1.75rem; }
.release-card {
  background: var(--card);
  border: 1px solid var(--rule);
  border-left: 3px solid var(--accent);
  border-radius: 2px;
  padding: 1.25rem 1.4rem;
}
.card-top {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.5rem;
}
.card-meta {
  font-family: var(--font-mono);
  font-size: 0.79rem;
  color: var(--ink-muted);
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.35rem;
}
.slug-code { font-weight: 700; color: var(--ink); }
.domain-label { color: var(--accent); font-weight: 600; }
.card-tags { display: flex; flex-wrap: wrap; gap: 0.3rem; }
.card-title { margin: 0.25rem 0 0.5rem 0; font-size: 1.18rem; }
.card-title a { text-decoration: none; color: var(--ink); }
.card-title a:hover { color: var(--accent); text-decoration: underline; }
.card-headline { font-weight: 600; font-size: 0.96rem; margin: 0 0 0.45rem 0; }
.card-summary { font-size: 0.92rem; color: var(--ink-muted); margin: 0 0 0.85rem 0; }

.card-doi-row, .badge-row {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.65rem;
  margin: 0.65rem 0 0.9rem 0;
}
.doi-svg { display: block; }
.concept-link {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  background: var(--surface);
  border: 1px solid var(--rule);
  padding: 0.14rem 0.45rem;
  border-radius: 2px;
  text-decoration: none;
}
.tier-note {
  font-family: var(--font-mono);
  font-size: 0.77rem;
  color: var(--ink-muted);
  margin-left: auto;
}

.receipt-strip, .receipt-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
  gap: 0.65rem;
  background: var(--surface);
  border: 1px solid var(--rule);
  border-radius: 2px;
  padding: 0.75rem 0.9rem;
  margin: 0 0 0.85rem 0;
}
.receipt-strip dt, .receipt-grid dt {
  font-family: var(--font-mono);
  font-size: 0.71rem;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--ink-muted);
}
.receipt-strip dd, .receipt-grid dd { margin: 0.15rem 0 0 0; font-size: 0.86rem; }

.card-drawer {
  border-top: 1px solid var(--rule);
  padding-top: 0.65rem;
  margin-top: 0.65rem;
}
.card-drawer summary {
  cursor: pointer;
  font-size: 0.88rem;
  font-weight: 600;
  color: var(--accent);
}
.drawer-body { margin-top: 0.75rem; display: flex; flex-direction: column; gap: 0.55rem; }
.drawer-open ul { margin: 0.35rem 0 0 1.25rem; padding: 0; font-size: 0.88rem; }

.hash-grid, .cmd-stack { display: flex; flex-direction: column; gap: 0.55rem; }
.hash-line, .cmd-line {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.5rem;
  font-size: 0.86rem;
}
.hash-label {
  font-family: var(--font-mono);
  font-size: 0.75rem;
  text-transform: uppercase;
  color: var(--ink-muted);
  min-width: 135px;
}

/* Buttons */
.card-actions {
  display: flex;
  flex-wrap: wrap;
  gap: 0.55rem;
  margin-top: 0.95rem;
}
.btn {
  display: inline-block;
  font-size: 0.86rem;
  font-weight: 600;
  text-decoration: none;
  padding: 0.44rem 0.85rem;
  border-radius: 2px;
  border: 1px solid var(--accent);
  cursor: pointer;
}
.btn-primary { background: var(--accent); color: #FAF8F4; }
.btn-primary:hover { background: var(--accent-hover); color: #FAF8F4; border-color: var(--accent-hover); }
.btn-secondary { background: var(--card); color: var(--accent); }
.btn-secondary:hover { background: var(--accent-tint); color: var(--accent-hover); }

.copy-btn {
  font-family: var(--font-mono);
  font-size: 0.73rem;
  background: var(--surface);
  color: var(--ink);
  border: 1px solid var(--rule-strong);
  border-radius: 2px;
  padding: 0.16rem 0.48rem;
  cursor: pointer;
}
.copy-btn:hover { border-color: var(--accent); color: var(--accent); }

/* Verify Section */
.verify-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
  gap: 1.25rem;
}
.verify-box {
  background: var(--surface);
  border: 1px solid var(--rule);
  border-radius: 2px;
  padding: 1rem 1.15rem;
}
.verify-box h3 { margin-top: 0; }
.dropzone {
  border: 1.5px dashed var(--rule-strong);
  background: var(--card);
  border-radius: 2px;
  padding: 1rem;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.7rem;
  margin-top: 0.7rem;
}
.dropzone.is-dragover { border-color: var(--accent); background: var(--accent-tint); }
.dropzone input[type="file"] { display: none; }
.drop-hint { font-size: 0.84rem; color: var(--ink-muted); }
.sha-result {
  margin-top: 0.75rem;
  font-size: 0.86rem;
  padding: 0;
}
.sha-result.has-output {
  background: var(--card);
  border: 1px solid var(--rule);
  border-left: 3px solid var(--accent);
  padding: 0.7rem 0.85rem;
  border-radius: 2px;
}
.sha-result.is-match { border-left-color: var(--proved-fg); }
.sha-result.is-nomatch { border-left-color: var(--open-fg); }

/* Shoulders of Giants & Gates */
.shoulders-grid, .gates-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(280px, 1fr));
  gap: 1rem;
}
.domain-credit-card, .gate-card {
  background: var(--surface);
  border: 1px solid var(--rule);
  border-radius: 2px;
  padding: 0.95rem 1.1rem;
}
.domain-credit-card h3, .gate-card h3 { margin-top: 0.15rem; }
.credit-group ul { margin: 0.35rem 0 0.75rem 1.1rem; padding: 0; font-size: 0.86rem; color: var(--ink-muted); }
.gate-num {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  font-weight: 700;
  text-transform: uppercase;
  color: var(--accent);
  letter-spacing: 0.06em;
}
.gate-card p { margin: 0.35rem 0 0 0; font-size: 0.88rem; color: var(--ink-muted); }

/* Detail Page & Tables */
.breadcrumb {
  font-family: var(--font-mono);
  font-size: 0.8rem;
  color: var(--ink-muted);
  margin-bottom: 1rem;
}
.release-hero { margin-bottom: 1.75rem; }
.scope-callout {
  background: var(--surface);
  border-left: 3px solid var(--accent);
  padding: 0.7rem 0.95rem;
  font-size: 0.9rem;
  margin-top: 1rem;
}
.ev-breakdown { display: flex; flex-direction: column; gap: 0.65rem; margin-bottom: 1rem; }
.ev-row { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.65rem; }
.ev-row p { margin: 0; font-size: 0.92rem; flex: 1 1 280px; }
.open-list { margin: 0.45rem 0 0 1.25rem; }
.open-list li { margin-bottom: 0.35rem; font-size: 0.92rem; }
.prose blockquote {
  margin: 0.8rem 0;
  padding: 0.5rem 0.9rem;
  border-left: 3px solid var(--rule-strong);
  background: var(--surface);
}

.table-wrap { overflow-x: auto; }
table {
  width: 100%;
  border-collapse: collapse;
  font-size: 0.86rem;
}
th, td {
  text-align: left;
  padding: 0.52rem 0.65rem;
  border-bottom: 1px solid var(--rule);
  vertical-align: top;
}
th {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--ink-muted);
  background: var(--surface);
}
.num { text-align: right; white-space: nowrap; }
.le-tag {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  padding: 0.1rem 0.35rem;
  border: 1px solid var(--rule);
  border-radius: 2px;
  background: var(--surface);
}
.bibtex-wrap { position: relative; }
.empty-state {
  background: var(--surface);
  border: 1px solid var(--rule);
  padding: 1rem;
  text-align: center;
  color: var(--ink-muted);
}

/* Footer */
.site-footer {
  border-top: 1px solid var(--rule-strong);
  background: var(--card);
  padding: 1.25rem 0;
  font-size: 0.84rem;
  color: var(--ink-muted);
}
.footer-inner {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  gap: 0.65rem 1.25rem;
}
.footer-links { display: flex; flex-wrap: wrap; gap: 0.85rem; }

@media (max-width: 680px) {
  .panel, .release-card { padding: 1rem; }
  .tier-note { margin-left: 0; }
  .hash-label { min-width: 100%; }
}
@media print {
  .site-header, .controls-bar, .copy-btn, .theme-toggle, .dropzone { display: none; }
  body { background: #FFFFFF; color: #000000; }
}
"""

    js = """/* Go Check Yourself Mirror — Theme, Filter, Clipboard & Local SHA-256 Tool */
(function () {
  "use strict";

  var htmlEl = document.documentElement;
  var themeBtn = document.getElementById("theme-toggle");
  var savedTheme = null;
  try {
    savedTheme = window.localStorage.getItem("gcy-mirror-theme");
  } catch (e) {
    savedTheme = null;
  }

  function applyTheme(mode) {
    var m = mode === "night" ? "night" : "paper";
    htmlEl.setAttribute("data-theme", m);
    if (themeBtn) {
      themeBtn.textContent = m === "night" ? "Paper" : "Night";
      themeBtn.setAttribute("aria-pressed", m === "night" ? "true" : "false");
    }
    try {
      window.localStorage.setItem("gcy-mirror-theme", m);
    } catch (e) {
      /* ignore storage restrictions */
    }
  }

  if (savedTheme) {
    applyTheme(savedTheme);
  } else if (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) {
    applyTheme("night");
  } else {
    applyTheme("paper");
  }

  if (themeBtn) {
    themeBtn.addEventListener("click", function () {
      var cur = htmlEl.getAttribute("data-theme");
      applyTheme(cur === "night" ? "paper" : "night");
    });
  }

  /* Copy buttons */
  document.addEventListener("click", function (ev) {
    var btn = ev.target.closest(".copy-btn");
    if (!btn) return;
    var text = btn.getAttribute("data-copy") || "";
    var orig = btn.textContent;
    function markCopied() {
      btn.textContent = "Copied";
      window.setTimeout(function () { btn.textContent = orig; }, 1400);
    }
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(markCopied).catch(function () {});
    } else {
      var ta = document.createElement("textarea");
      ta.value = text;
      ta.setAttribute("readonly", "");
      ta.style.position = "absolute";
      ta.style.left = "-9999px";
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand("copy"); markCopied(); } catch (e) {}
      document.body.removeChild(ta);
    }
  });

  /* Release search + AMS/MSC category filter */
  var searchInput = document.getElementById("release-search");
  var filterBtns = Array.prototype.slice.call(document.querySelectorAll(".filter-btn"));
  var cards = Array.prototype.slice.call(document.querySelectorAll(".release-card"));
  var crossCards = Array.prototype.slice.call(document.querySelectorAll(".cross-ref-card"));
  var catGroups = Array.prototype.slice.call(document.querySelectorAll(".category-group"));
  var countEl = document.getElementById("release-count");
  var emptyEl = document.getElementById("no-results");
  var activeCategory = "ALL";

  function applyFilters() {
    if (!cards.length) return;
    var q = searchInput ? searchInput.value.trim().toLowerCase() : "";
    var visible = 0;
    cards.forEach(function (card) {
      var cats = (card.getAttribute("data-categories") || card.getAttribute("data-category") || "").split("|");
      var blob = card.getAttribute("data-search") || "";
      var okCat = activeCategory === "ALL" || cats.indexOf(activeCategory) !== -1;
      var okQ = !q || blob.indexOf(q) !== -1;
      var show = okCat && okQ;
      card.hidden = !show;
      if (show) visible += 1;
    });
    crossCards.forEach(function (cc) {
      var cCat = cc.getAttribute("data-category") || "";
      var blob = cc.getAttribute("data-search") || "";
      var okCat = activeCategory === "ALL" || cCat === activeCategory;
      var okQ = !q || blob.indexOf(q) !== -1;
      cc.hidden = !(okCat && okQ);
    });
    catGroups.forEach(function (grp) {
      var gCards = Array.prototype.slice.call(grp.querySelectorAll(".release-card, .cross-ref-card"));
      var anyVisible = gCards.some(function (el) { return !el.hidden; });
      grp.hidden = !anyVisible;
    });
    if (countEl) countEl.textContent = String(visible);
    if (emptyEl) emptyEl.hidden = visible !== 0;
  }

  if (searchInput) {
    searchInput.addEventListener("input", applyFilters);
  }
  filterBtns.forEach(function (btn) {
    btn.addEventListener("click", function () {
      activeCategory = btn.getAttribute("data-category") || "ALL";
      filterBtns.forEach(function (b) { b.classList.remove("is-selected"); });
      btn.classList.add("is-selected");
      applyFilters();
    });
  });

  /* Local Browser SHA-256 Verifier (Web Crypto API, zero upload) */
  var dataScript = document.getElementById("gcy-checksum-data");
  var fileInput = document.getElementById("sha-file-input");
  var dropzone = document.getElementById("sha-dropzone");
  var resultBox = document.getElementById("sha-result");
  var pinnedList = [];
  if (dataScript) {
    try { pinnedList = JSON.parse(dataScript.textContent || "[]"); } catch (e) { pinnedList = []; }
  }

  function hexFromBuffer(buf) {
    var bytes = new Uint8Array(buf);
    var out = "";
    for (var i = 0; i < bytes.length; i += 1) {
      out += bytes[i].toString(16).padStart(2, "0");
    }
    return out;
  }

  function renderHashMessage(title, detail, stateClass) {
    if (!resultBox) return;
    resultBox.className = "sha-result has-output " + stateClass;
    resultBox.textContent = "";
    var strong = document.createElement("strong");
    strong.textContent = title;
    resultBox.appendChild(strong);
    var p = document.createElement("div");
    p.style.marginTop = "0.3rem";
    p.textContent = detail;
    resultBox.appendChild(p);
  }

  function hashFile(file) {
    if (!file || !resultBox) return;
    if (!window.crypto || !window.crypto.subtle) {
      renderHashMessage("Web Crypto unavailable", "Run sha256sum or Get-FileHash locally in your terminal.", "is-nomatch");
      return;
    }
    renderHashMessage("Computing SHA-256 locally...", file.name + " (" + file.size.toLocaleString() + " bytes)", "");
    file.arrayBuffer().then(function (buf) {
      return window.crypto.subtle.digest("SHA-256", buf);
    }).then(function (digest) {
      var hex = hexFromBuffer(digest);
      var match = null;
      for (var i = 0; i < pinnedList.length; i += 1) {
        if (pinnedList[i].sha256 === hex) {
          match = pinnedList[i];
          break;
        }
      }
      if (match) {
        renderHashMessage(
          "EXACT SHA-256 MATCH (" + match.kind + ")",
          match.slug + " / " + match.filename + " (DOI " + match.doi + ") — SHA-256: " + hex,
          "is-match"
        );
      } else {
        renderHashMessage(
          "No matching pinned digest in this mirror",
          file.name + " — Computed SHA-256: " + hex,
          "is-nomatch"
        );
      }
    }).catch(function () {
      renderHashMessage("Could not read file locally", "Verify with sha256sum or Get-FileHash in your terminal.", "is-nomatch");
    });
  }

  if (fileInput) {
    fileInput.addEventListener("change", function () {
      if (fileInput.files && fileInput.files[0]) hashFile(fileInput.files[0]);
    });
  }
  if (dropzone) {
    ["dragenter", "dragover"].forEach(function (evName) {
      dropzone.addEventListener(evName, function (ev) {
        ev.preventDefault();
        dropzone.classList.add("is-dragover");
      });
    });
    ["dragleave", "drop"].forEach(function (evName) {
      dropzone.addEventListener(evName, function (ev) {
        ev.preventDefault();
        dropzone.classList.remove("is-dragover");
      });
    });
    dropzone.addEventListener("drop", function (ev) {
      if (ev.dataTransfer && ev.dataTransfer.files && ev.dataTransfer.files[0]) {
        hashFile(ev.dataTransfer.files[0]);
      }
    });
  }
})();
"""

    (assets_dir / "style.css").write_text(css, encoding="utf-8", newline="\n")
    (assets_dir / "app.js").write_text(js, encoding="utf-8", newline="\n")


def build_readme(registry: dict[str, Any]) -> str:
    releases = registry["releases"]
    total_releases = len(releases)
    total_concepts = len({r.get("concept_doi") or r["version_doi"] for r in releases})
    total_targets = sum(int(r["lean"]["target_declarations"]) for r in releases)
    total_modules = sum(int(r["lean"]["modules"]) for r in releases)
    total_planted = sum(
        int(r["lean"]["planted_lean_controls_rejected"]) + int(r["lean"]["planted_python_controls_rejected"])
        for r in releases
    )
    total_files = sum(int(r["verification"]["total_inner_files"]) for r in releases)

    primary_by_cat: dict[str, list[dict[str, Any]]] = {name: [] for name, _, _ in CANONICAL_CATEGORIES}
    secondary_by_cat: dict[str, list[dict[str, Any]]] = {name: [] for name, _, _ in CANONICAL_CATEGORIES}
    for r in releases:
        cat = r.get("category") or r["domain"]
        primary_by_cat.setdefault(cat, []).append(r)
        for sc in r.get("secondary_categories", []):
            secondary_by_cat.setdefault(sc, []).append(r)

    def format_release_row(r: dict[str, Any]) -> str:
        slug = r["slug"]
        doi = r["version_doi"]
        doi_cell = f"[![DOI]({r['badge_svg_url']})]({r['doi_url']})<br>`{doi}`"
        if r.get("concept_doi"):
            doi_cell += f"<br>Concept: [`{r['concept_doi']}`](https://doi.org/{r['concept_doi']})"
        lean_cell = (
            f"`{r['lean']['modules']}` mod &middot; `{r['lean']['target_declarations']}` targets "
            f"&middot; `{r['lean']['constants_replayed']}` consts &middot; `0 Classical.choice`<br>"
            f"Planted rejected: `{r['lean']['planted_lean_controls_rejected']}` Lean + "
            f"`{r['lean']['planted_python_controls_rejected']}` Python"
        )
        sha_cell = f"`{r['archive_sha256'][:16]}...`<br>([mirror manifest](releases/{slug}/ZENODO-MIRROR.json))"
        cmd_cell = f"`python -O -I scripts/verify_all.py --release {slug}`"
        return (
            f"| [`{slug}`](releases/{slug}/{r['bundle_root_dir']}/)<br>v{r['version']} | "
            f"**{r['short_title']}**<br>{r['headline_result']} | "
            f"{doi_cell} | {lean_cell} | {sha_cell} | {cmd_cell} |"
        )

    section_blocks: list[str] = []
    for idx, (cat_name, msc_code, _cat_desc) in enumerate(CANONICAL_CATEGORIES, 1):
        p_rels = primary_by_cat.get(cat_name, [])
        s_rels = secondary_by_cat.get(cat_name, [])
        lines = [f"### {idx}. {cat_name} (`{msc_code}`)", ""]
        if p_rels:
            lines.append("| Release | Mathematical Result & Scope | Live Zenodo DOI | Lean 4.34.1 Receipt (`trustLevel = 0`) | Archive SHA-256 | 1-Command Verify |")
            lines.append("|---|---|---|---|---|---|")
            for r in p_rels:
                lines.append(format_release_row(r))
            lines.append("")
        if s_rels:
            for sr in s_rels:
                note_txt = sr.get("secondary_category_note") or sr["headline_result"]
                lines.append(
                    f"- **Cross-listed from _{sr.get('category', sr['domain'])}_:** "
                    f"[`{sr['slug']}`](releases/{sr['slug']}/{sr['bundle_root_dir']}/) "
                    f"(DOI [`{sr['version_doi']}`]({sr['doi_url']})) &mdash; {note_txt}"
                )
            if not p_rels:
                lines.append("- *Dedicated primary deposits in this subject track will appear directly in this section alongside cross-listed multi-pillar releases.*")
            lines.append("")
        section_blocks.append("\n".join(lines).rstrip())

    credits_lines = []
    for r in releases:
        joined = "; ".join(r["credits"])
        credits_lines.append(f"- **`{r['slug']}` ({r['short_title']}):** {joined}")

    auto_table = "\n\n".join(section_blocks)

    all_tier1_version_dois = {r["version_doi"] for r in releases}
    for r in releases:
        for link in r.get("related_links", []):
            if str(link.get("relation", "")).startswith("Supersedes"):
                m_doi = re.search(r"10\.5281/zenodo\.[0-9]+", str(link.get("url", "")))
                if m_doi:
                    all_tier1_version_dois.add(m_doi.group(0))
    total_zenodo_versions = len(all_tier1_version_dois) + 5

    return f"""# Go Check Yourself &mdash; Zenodo Releases Mirror

[![Zenodo Community](https://img.shields.io/badge/Zenodo-Go%20Check%20Yourself-1B4965?style=flat-square)]({registry['community_url']})
[![Standard](https://img.shields.io/badge/Standard-The%20GCY%20Standard-232A34?style=flat-square)](GCY-2-STANDARD.md)
[![Lean](https://img.shields.io/badge/Lean-4.34.1%20trustLevel%3D0-145334?style=flat-square)](GCY-2-STANDARD.md)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC--BY--4.0-4E5663?style=flat-square)](LICENSE)

Canonical, bit-identical GitHub mirror and static verification showcase for all live Zenodo deposits published by **Sonny** (`@SonnyChecksIn`) in the **[Go Check Yourself]({registry['community_url']})** community ([gocheckyourself.org]({registry['portal_url']})).

> **Self-Checked Independent Archive &mdash; Preliminary / No External Peer Review Yet.**  
> Every deposit in this mirror has been mechanically checked offline via pinned Lean 4.34.1 kernel replay (`trustLevel = 0`, zero `Classical.choice`), paired Lean and Python planted negative controls, exact rational/integer or outward-rounded interval verification, and exact `SHA256SUMS.txt` manifests. Prior refereed work is marked `CITED`, explicit external-hypothesis dependencies are marked `CONDITIONAL`, and every unresolved mathematical boundary is marked `OPEN`.

- **Portal:** [{registry['portal_url']}]({registry['portal_url']})
- **Zenodo Community:** [{registry['community_url']}]({registry['community_url']})
- **Static Showcase (GitHub Pages):** `https://sonnychecksin.github.io/GoCheckYourself-Releases/` *(built deterministically in `docs/`)*
- **Own Collection Table:** [`collections/can4k2-table.md`](collections/can4k2-table.md) &middot; [`collections/can4k2-table.json`](collections/can4k2-table.json) &middot; [HTML Showcase](docs/collections/can4k2/index.html) (`CAN(4, k, 2)` 15 arrays / 77 widths; arrays + checkers + Zenodo [`10.5281/zenodo.24574179`](https://doi.org/10.5281/zenodo.24574179) links only)
- **Current Mirror Totals (Tier-1 Papers):** `{total_releases}` mirrored current releases across `{total_concepts}` Tier-1 Concept records (`{total_releases + 1}/{total_releases + 1}` GitHub Actions CI jobs = `{total_releases}` release replay jobs + `1` Hygiene/Schema/SHA256SUMS job) &middot; `{total_modules}` Lean 4.34.1 modules (`{total_targets}` kernel-replayed targets, `0 Classical.choice`) &middot; `{total_planted}` planted negative controls rejected &middot; `{total_files}` bit-identical mirrored files
- **Full Zenodo Community Scope (`{total_concepts + 5}` Live Concepts / `{total_zenodo_versions}` Version DOIs):** `{total_concepts}` Tier-1 self-contained paper archives mirrored bit-identically in this repository + `5` standalone Tier-2 Lean 4 formal libraries (`5,396` unique `0`-`sorry` structural theorems across `659` `.lean` files) archived directly on Zenodo and indexed at [`gocheckyourself.org/theorems/libraries/`](https://gocheckyourself.org/theorems/libraries/).

---

## Evidence Boundary Legend

Every mathematical claim across the catalog, manuscripts, and static showcase uses six explicit labels:

| Label | Meaning |
|---|---|
| **`PROVED`** | Complete mathematical proof or machine-checked Lean 4.34.1 kernel theorem (`trustLevel = 0`, zero `Classical.choice`). Paper-to-formalism bridges are stated explicitly wherever used. |
| **`COMPUTED`** | Deterministic exact-arithmetic, outward-rounded interval, or high-precision numerical check reproduced offline by the bundled script. |
| **`CONDITIONAL`** | Result valid under explicitly stated external hypotheses or published peer-reviewed theorems, separated from unrefereed preprints. |
| **`CITED`** | Published or publicly archived prior work attributed to its original researchers. |
| **`CONJECTURED`** | Hypothesis supported by partial or heuristic evidence without a complete proof. |
| **`OPEN`** | Unresolved mathematical question, gap, or conditional dependency explicitly outside what the deposit proves. |

---

## Mirrored Live Zenodo Releases

<!-- BEGIN:AUTO-RELEASES-TABLE -->
{auto_table}
<!-- END:AUTO-RELEASES-TABLE -->

*(Note: Official `.zip` archives and `gcy-p41`'s 509.30 MiB companion archive `gcy-p41-erdos36-all-413-leaf-certs-v1.tar` are hosted directly on Zenodo rather than committed as binary blobs in Git history; every exact byte size, SHA-256, MD5, and direct Zenodo download URL is pinned in `registry/releases.json` and `releases/<slug>/ZENODO-MIRROR.json`.)*

---

## Own Collections

- **Binary Strength-4 Covering Arrays `CAN(4, k, 2)` (15 Maximal-Width Arrays, 77 Distinct Widths):**
  [`collections/can4k2-table.md`](collections/can4k2-table.md) &middot; [`collections/can4k2-table.json`](collections/can4k2-table.json) &middot; Static HTML page [`docs/collections/can4k2/index.html`](docs/collections/can4k2/index.html).
  Mirrors Sonny's own 15-array collection (`5,599,451,567` four-subsets exhaustively verified, `COMPUTED`; `48` widths strictly below live `2026-11-27` `ca-tools`, `77/77` below third-party entries and Colbourn Nov 2024) archived verbatim under Zenodo DOI [`10.5281/zenodo.24574179`](https://doi.org/10.5281/zenodo.24574179) (`gcy-p35`), hosting arrays, offline C99/Python/Lean checkers, and Zenodo links only.

---

## Quick-Start Offline Verification

```bash
# 1. Pre-push hygiene, JSON Schema, HTML, link, and 100% SHA256SUMS.txt audit
python -O -I scripts/audit_repo.py

# 2. Fast verification (SHA256SUMS + Python certificate checks across all mirrored deposits)
python -O -I scripts/verify_all.py --skip-lean

# 3. Full verification (Python + pinned Lean 4.34.1 trustLevel = 0 kernel replay)
python -O -I scripts/verify_all.py

# 4. Verify a single deposit (pass --exact-stdlib where supported)
python -O -I scripts/verify_all.py --release gcy-p41-v2 --skip-lean --exact-stdlib
```

---

## Mirroring Every Future Zenodo Push (One-Command Automation)

This repository follows **[The GCY Standard](GCY-2-STANDARD.md)** (Gates `G1`&ndash;`G11`; earlier 8-Gate specification in [`STANDARD.md`](STANDARD.md)). Adding a newly published Zenodo release requires one command:

```bash
python -I scripts/mirror_release.py \\
  --zip path/to/gcy-<slug>.zip \\
  --slug gcy-<slug> \\
  --record-id <ZENODO_RECORD_ID> \\
  --doi 10.5281/zenodo.<ZENODO_RECORD_ID> \\
  --version 1.0.0 \\
  --publication-date YYYY-MM-DD \\
  --domain "<Domain>" \\
  --title "<Exact Zenodo Title>"

python -O -I scripts/audit_repo.py
python -O -I scripts/verify_all.py --release gcy-<slug>
```

`scripts/mirror_release.py` unpacks the zip bit-for-bit into `releases/<slug>/<bundle_root_dir>/`, checks `100%` of inner `SHA256SUMS.txt` hashes, writes `releases/<slug>/ZENODO-MIRROR.json`, updates `registry/releases.json`, and calls `scripts/build_pages.py` to regenerate `README.md` and `docs/`.

---

## Standing on the Shoulders of Giants (`CITED`)

Every deposit builds on prior mathematical literature, open benchmarks, and verified references. Complete primary-source bibliographies with DOIs and arXiv identifiers live inside each deposit's bundled manuscript:

{chr(10).join(credits_lines)}

---

## Repository Standards & Governance

- [`GCY-2-STANDARD.md`](GCY-2-STANDARD.md) &mdash; The GCY Standard specification file (Six Pillars mapped to Gates `G1`–`G11`)
- [`STANDARD.md`](STANDARD.md) &mdash; Earlier 8-Gate Verification & GitHub Mirroring specification
- [`collections/can4k2-table.md`](collections/can4k2-table.md) &middot; [`collections/can4k2-table.json`](collections/can4k2-table.json) &mdash; Own `CAN(4, k, 2)` Collection Table (arrays + checkers + Zenodo links)
- [`schema/release.schema.json`](schema/release.schema.json) &mdash; JSON Schema Draft 2020-12 contract
- [`registry/releases.json`](registry/releases.json) &mdash; Machine-readable single source of truth
- [`CONTRIBUTING.md`](CONTRIBUTING.md) &mdash; How independent verifiers file reproduction attestations or discrepancy reports
- [`SECURITY.md`](SECURITY.md) &mdash; Offline verification integrity & checksum reporting policy
- [`CITATION.cff`](CITATION.cff) &mdash; CFF 1.2.0 citation metadata
- [`LICENSE`](LICENSE) &mdash; Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
"""


def main() -> int:
    try:
        require(REGISTRY_PATH.is_file(), f"Missing registry file: {REGISTRY_PATH}")
        registry = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        releases = registry.get("releases", [])
        require(isinstance(releases, list) and len(releases) > 0, "Registry contains zero releases")

        mirrors: dict[str, dict[str, Any]] = {}
        for rel in releases:
            slug = rel["slug"]
            mpath = RELEASES_DIR / slug / "ZENODO-MIRROR.json"
            require(mpath.is_file(), f"Missing mirror manifest: {mpath}")
            mirrors[slug] = json.loads(mpath.read_text(encoding="utf-8"))

        DOCS_DIR.mkdir(parents=True, exist_ok=True)
        (DOCS_DIR / ".nojekyll").write_text("", encoding="utf-8", newline="\n")
        write_assets()

        index_html = build_index_page(registry, mirrors)
        (DOCS_DIR / "index.html").write_text(index_html, encoding="utf-8", newline="\n")

        standard_dir = DOCS_DIR / "standard"
        standard_dir.mkdir(parents=True, exist_ok=True)
        (standard_dir / "index.html").write_text(
            build_standard_page(registry),
            encoding="utf-8",
            newline="\n",
        )

        require(CAN4K2_JSON_PATH.is_file(), f"Missing collection table: {CAN4K2_JSON_PATH}")
        can4k2_data = json.loads(CAN4K2_JSON_PATH.read_text(encoding="utf-8"))
        can4k2_dir = DOCS_DIR / "collections" / "can4k2"
        can4k2_dir.mkdir(parents=True, exist_ok=True)
        (can4k2_dir / "index.html").write_text(
            build_can4k2_collection_page(registry, can4k2_data),
            encoding="utf-8",
            newline="\n",
        )

        # Clean stale release HTML directories not present in registry
        docs_releases = DOCS_DIR / "releases"
        docs_releases.mkdir(parents=True, exist_ok=True)
        valid_slugs = {r["slug"] for r in releases}
        for child in list(docs_releases.iterdir()):
            if child.is_dir() and child.name not in valid_slugs:
                for sub in sorted(child.rglob("*"), reverse=True):
                    if sub.is_file():
                        sub.unlink()
                    elif sub.is_dir():
                        sub.rmdir()
                child.rmdir()

        for rel in releases:
            slug = rel["slug"]
            rdir = docs_releases / slug
            rdir.mkdir(parents=True, exist_ok=True)
            (rdir / "index.html").write_text(
                build_release_page(registry, rel, mirrors[slug]),
                encoding="utf-8",
                newline="\n",
            )

        readme_text = build_readme(registry)
        README_PATH.write_text(readme_text, encoding="utf-8", newline="\n")

        print(
            f"BUILD_PAGES_OK releases={len(releases)} "
            f"html_pages={len(releases) + 3} readme=updated"
        )
        return 0
    except BuildError as exc:
        print(f"BUILD_PAGES_FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

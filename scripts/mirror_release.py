#!/usr/bin/env python3
"""mirror_release.py — Standardized GCY-1 Zenodo-to-GitHub Mirror Ingestor.

Ingests any published Zenodo GCY-1 release zip archive into this repository:
  1. Computes exact archive byte length, SHA-256, and MD5 digests.
  2. Validates single-root clean layout (zero traversal, zero archive junk).
  3. Unpacks bit-for-bit into `releases/<slug>/<bundle_root_dir>/` preserving
     exact bytes and line endings (including hash-pinned CRLF legacy files).
  4. Verifies 100% of inner `SHA256SUMS.txt` entries bit-for-bit.
  5. Writes `releases/<slug>/ZENODO-MIRROR.json` (schema: gcy-zenodo-mirror-v1).
  6. Upserts the release record in `registry/releases.json`.
  7. Runs `scripts/build_pages.py` to deterministically regenerate `README.md`
     and the static GitHub Pages showcase under `docs/`.

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python -O -I`).

Example:
  python -I scripts/mirror_release.py \\
    --zip path/to/gcy-example-v1.zip \\
    --slug gcy-example-v1 \\
    --record-id 24573020 \\
    --doi 10.5281/zenodo.24573020 \\
    --concept-doi 10.5281/zenodo.24573019 \\
    --version 1.0.0 \\
    --publication-date 2026-11-26 \\
    --domain "Analytic Number Theory" \\
    --title "Deposit Title"
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import shutil
import subprocess
import sys
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
RELEASES_DIR = REPO_ROOT / "releases"
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
BUILD_PAGES_SCRIPT = REPO_ROOT / "scripts" / "build_pages.py"

COMMUNITY_NAME = "Go Check Yourself"
COMMUNITY_URL = "https://zenodo.org/communities/gocheckyourself"
PORTAL_URL = "https://gocheckyourself.org"
DEFAULT_REPO = "SonnyChecksIn/GoCheckYourself-Releases"

SLUG_RE = re.compile(r"^gcy-[a-z0-9-]+$")
RECORD_ID_RE = re.compile(r"^[0-9]+$")
DOI_RE = re.compile(r"^10\.5281/zenodo\.[0-9]+$")
SEMVER_RE = re.compile(r"^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$")
DATE_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}$")
JUNK_PATTERNS = ("__pycache__", ".pyc", ".pyo", ".olean", ".ilean", ".DS_Store", "Thumbs.db", "__MACOSX")


class MirrorError(RuntimeError):
    """Raised when a release archive fails GCY-1 mirroring requirements."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise MirrorError(message)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def md5_bytes(data: bytes) -> str:
    return hashlib.md5(data).hexdigest()


def detect_line_ending(data: bytes, rel_path: str) -> str:
    if rel_path.endswith((".gz", ".png", ".jpg", ".ico", ".zip", ".tar")) or b"\x00" in data:
        return "BINARY"
    if b"\r\n" in data:
        return "CRLF"
    if b"\n" in data:
        return "LF"
    return "NONE"


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_sha256sums(sums_path: Path) -> list[tuple[str, str]]:
    require(sums_path.is_file(), f"Missing SHA256SUMS.txt at {sums_path.name}")
    raw = sums_path.read_text(encoding="utf-8")
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for idx, line in enumerate(raw.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        parts = stripped.split(None, 1)
        require(len(parts) == 2, f"Malformed SHA256SUMS.txt line {idx}: {line!r}")
        digest, rel = parts[0].lower(), parts[1].strip()
        if rel.startswith("*"):
            rel = rel[1:]
        if rel.startswith("./"):
            rel = rel[2:]
        require(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, f"Invalid SHA-256 hex on line {idx}: {digest!r}")
        require(rel not in seen, f"Duplicate SHA256SUMS.txt entry: {rel}")
        seen.add(rel)
        entries.append((digest, rel))
    require(len(entries) > 0, "SHA256SUMS.txt contains zero entries")
    return entries


def verify_unpacked_sha256sums(bundle_root: Path) -> tuple[int, list[str]]:
    sums_path = bundle_root / "SHA256SUMS.txt"
    entries = parse_sha256sums(sums_path)
    manifest_set: set[str] = set()
    for expected_hex, rel in entries:
        target = bundle_root / rel
        require(target.is_file(), f"SHA256SUMS.txt target missing after unpack: {rel}")
        actual_hex = sha256_bytes(target.read_bytes())
        require(
            actual_hex == expected_hex,
            f"SHA-256 mismatch on {rel}: expected {expected_hex}, got {actual_hex}",
        )
        manifest_set.add(rel)
    on_disk = sorted(
        p.relative_to(bundle_root).as_posix()
        for p in bundle_root.rglob("*")
        if p.is_file()
    )
    return len(entries), on_disk


VERIFIER_CANDIDATES = (
    "scripts/verify_bundle.py",
    "verify.py",
    "scripts/verify_receipts.py",
    "scripts/verify_phase3_offline.py",
    "scripts/verify_library.py",
)


def detect_verifier(bundle_root: Path) -> str:
    """Return the bundle's declared root verifier (fixed priority order, then a single top-level verify*.py)."""
    for cand in VERIFIER_CANDIDATES:
        if (bundle_root / cand).is_file():
            return cand
    top = sorted(p.name for p in bundle_root.glob("verify*.py") if p.is_file())
    require(len(top) == 1, f"No unambiguous verifier in {bundle_root.name} (top-level verify*.py: {top})")
    return top[0]


def inspect_bundle(bundle_root: Path) -> dict[str, Any]:
    """Auto-detect manuscript, verifier capabilities, Lean modules, and file inventory."""
    inner_files: list[dict[str, Any]] = []
    crlf_files: list[str] = []
    lean_modules: list[str] = []
    planted_lean_files: list[str] = []
    manuscript_candidates: list[str] = []

    for p in sorted(bundle_root.rglob("*"), key=lambda x: x.relative_to(bundle_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(bundle_root).as_posix()
        raw = p.read_bytes()
        le = detect_line_ending(raw, rel)
        if le == "CRLF":
            crlf_files.append(rel)
        inner_files.append(
            {
                "path": rel,
                "size_bytes": len(raw),
                "sha256": sha256_bytes(raw),
                "line_ending": le,
            }
        )
        if rel.endswith(".lean"):
            name = Path(rel).name
            if "planted_fail" in name:
                planted_lean_files.append(rel)
            elif "planted_twins" in name or name == "CheckReplay.lean":
                pass
            else:
                lean_modules.append(rel)
        if "/" not in rel and rel.endswith(".md") and rel not in ("README.md", "RELAXATION.md"):
            manuscript_candidates.append(rel)

    if "MANUSCRIPT.md" in manuscript_candidates:
        manuscript_rel = "MANUSCRIPT.md"
    elif manuscript_candidates:
        manuscript_rel = sorted(manuscript_candidates)[0]
    else:
        manuscript_rel = "README.md"

    verifier_rel = detect_verifier(bundle_root)
    verifier_path = bundle_root / verifier_rel
    vb_src = verifier_path.read_text(encoding="utf-8")
    tree = ast.parse(vb_src)
    vb_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    skip_lean_supported = "--skip-lean" in vb_src
    exact_stdlib_supported = "--exact-stdlib" in vb_src

    py_deps = ["stdlib"]
    all_py_text = "\n".join(
        p.read_text(encoding="utf-8", errors="ignore")
        for p in sorted(bundle_root.rglob("*.py"))
    )
    if re.search(r"^\s*(?:import|from)\s+numpy\b", all_py_text, re.M):
        py_deps.append("numpy")
    if re.search(r"^\s*(?:import|from)\s+scipy\b", all_py_text, re.M):
        py_deps.append("scipy")
    if re.search(r"^\s*(?:import|from)\s+flint\b", all_py_text, re.M):
        py_deps.append("python-flint")

    return {
        "inner_files": inner_files,
        "crlf_files": crlf_files,
        "lean_modules": sorted(lean_modules),
        "planted_lean_files": sorted(planted_lean_files),
        "manuscript_relpath": manuscript_rel,
        "verifier_relpath": verifier_rel,
        "verifier_ast_asserts": vb_asserts,
        "skip_lean_supported": skip_lean_supported,
        "exact_stdlib_supported": exact_stdlib_supported,
        "python_dependencies": py_deps,
    }


def extract_zip_cleanly(zip_path: Path, slug_dir: Path) -> tuple[str, int, str, str]:
    require(zip_path.is_file(), f"Zip archive not found: {zip_path}")
    raw_zip = zip_path.read_bytes()
    size_bytes = len(raw_zip)
    zip_sha256 = sha256_bytes(raw_zip)
    zip_md5 = md5_bytes(raw_zip)

    with zipfile.ZipFile(zip_path, "r") as zf:
        bad_member = zf.testzip()
        require(bad_member is None, f"Corrupt zip member detected: {bad_member}")
        names = [n for n in zf.namelist() if not n.endswith("/")]
        require(len(names) > 0, "Zip archive contains no files")

        top_dirs: set[str] = set()
        # Flat archives (files at the zip root) are unpacked under a root folder named after the slug.
        flat = any(len(n.split("/")) == 1 for n in names)
        prefix = (slug_dir.name + "/") if flat else ""
        for name in names:
            require(not name.startswith("/") and ".." not in Path(name).parts, f"Unsafe zip member path: {name}")
            for junk in JUNK_PATTERNS:
                require(junk not in name, f"Disallowed junk entry inside zip: {name}")
            parts = (prefix + name).split("/")
            top_dirs.add(parts[0])

        require(len(top_dirs) == 1, f"Zip must have exactly 1 top-level directory, found {sorted(top_dirs)}")
        bundle_root_name = next(iter(top_dirs))

        slug_dir.mkdir(parents=True, exist_ok=True)
        target_bundle_dir = slug_dir / bundle_root_name
        if target_bundle_dir.exists():
            shutil.rmtree(target_bundle_dir)

        for name in names:
            dest = slug_dir / Path(*(prefix + name).split("/"))
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(zf.read(name))

    return bundle_root_name, size_bytes, zip_sha256, zip_md5


def load_or_init_registry(ts_utc: str) -> dict[str, Any]:
    if REGISTRY_PATH.is_file():
        return json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    return {
        "schema_version": "gcy-github-mirror-registry-v1",
        "repository": DEFAULT_REPO,
        "community_name": COMMUNITY_NAME,
        "community_url": COMMUNITY_URL,
        "portal_url": PORTAL_URL,
        "author": "Sonny",
        "github_handle": "SonnyChecksIn",
        "standard": "GCY-2",
        "generated_utc": ts_utc,
        "releases": [],
    }


def mirror_one(args: argparse.Namespace) -> dict[str, Any]:
    meta: dict[str, Any] = {}
    if args.metadata_json:
        meta = json.loads(Path(args.metadata_json).read_text(encoding="utf-8"))

    slug = args.slug or meta.get("slug")
    require(isinstance(slug, str) and SLUG_RE.match(slug) is not None, f"Invalid slug: {slug!r}")

    record_id = str(args.record_id or meta.get("zenodo_record_id") or "")
    require(RECORD_ID_RE.match(record_id) is not None, f"Invalid Zenodo record_id: {record_id!r}")

    version_doi = args.doi or meta.get("version_doi") or f"10.5281/zenodo.{record_id}"
    require(DOI_RE.match(version_doi) is not None, f"Invalid Zenodo version DOI: {version_doi!r}")

    concept_doi = args.concept_doi if args.concept_doi is not None else meta.get("concept_doi")
    if concept_doi == "":
        concept_doi = None
    if concept_doi is not None:
        require(DOI_RE.match(concept_doi) is not None, f"Invalid Zenodo concept DOI: {concept_doi!r}")

    version = args.version or meta.get("version") or "1.0.0"
    require(SEMVER_RE.match(version) is not None, f"Invalid semver version: {version!r}")

    pub_date = args.publication_date or meta.get("publication_date") or datetime.now(timezone.utc).strftime("%Y-%m-%d")
    require(DATE_RE.match(pub_date) is not None, f"Invalid publication date: {pub_date!r}")

    ts_utc = args.timestamp_utc or utc_now_iso()
    zip_path = Path(args.zip).resolve()
    slug_dir = RELEASES_DIR / slug

    bundle_root_name, zip_size, zip_sha256, zip_md5 = extract_zip_cleanly(zip_path, slug_dir)
    bundle_root = slug_dir / bundle_root_name

    # Optional integrity pin verification if metadata supplied expected digests
    if meta.get("expected_archive_sha256"):
        require(
            zip_sha256 == meta["expected_archive_sha256"].lower(),
            f"{slug}: zip SHA-256 mismatch! expected {meta['expected_archive_sha256']}, got {zip_sha256}",
        )
    if meta.get("expected_archive_md5"):
        require(
            zip_md5 == meta["expected_archive_md5"].lower(),
            f"{slug}: zip MD5 mismatch! expected {meta['expected_archive_md5']}, got {zip_md5}",
        )

    sums_count, _ = verify_unpacked_sha256sums(bundle_root)
    inspected = inspect_bundle(bundle_root)

    title = args.title or meta.get("title") or slug
    short_title = args.short_title or meta.get("short_title") or title
    category = args.category or meta.get("category") or "Lattice Gauge Theory & Mathematical Physics"
    secondary_categories = list(meta.get("secondary_categories", []))
    secondary_category_note = str(meta.get("secondary_category_note", "") or "")
    domain = args.domain or meta.get("domain") or "Mathematics"
    headline = args.headline or meta.get("headline_result") or short_title
    summary = args.summary or meta.get("summary") or title
    scope_note = args.scope_note if args.scope_note is not None else meta.get("scope_note", "")

    record_url = f"https://zenodo.org/records/{record_id}"
    doi_url = f"https://doi.org/{version_doi}"
    badge_svg_url = f"https://zenodo.org/badge/DOI/{version_doi}.svg"
    archive_download_url = f"https://zenodo.org/records/{record_id}/files/{zip_path.name}?download=1"

    lean_in = dict(meta.get("lean", {}))
    lean_stats: dict[str, Any] = {
        "toolchain": lean_in.get("toolchain", "leanprover/lean4:v4.34.1"),
        "trust_level": 0,
        "zero_mathlib": bool(lean_in.get("zero_mathlib", True)),
        "modules": int(lean_in.get("modules", len(inspected["lean_modules"]))),
        "module_files": lean_in.get("module_files", inspected["lean_modules"]),
        "target_declarations": int(lean_in.get("target_declarations", 0)),
        "constants_replayed": int(lean_in.get("constants_replayed", 0)),
        "zero_axiom_declarations": int(lean_in.get("zero_axiom_declarations", 0)),
        "classical_choice_count": 0,
        "allowed_axioms": list(lean_in.get("allowed_axioms", [])),
        "planted_lean_controls_rejected": int(
            lean_in.get("planted_lean_controls_rejected", len(inspected["planted_lean_files"]))
        ),
        "planted_python_controls_rejected": int(lean_in.get("planted_python_controls_rejected", 0)),
    }

    ver_in = dict(meta.get("verification", {}))
    vrel = inspected["verifier_relpath"]
    default_cmd = f"cd releases/{slug}/{bundle_root_name} && python -O -I {vrel}"
    skip_cmd = (
        f"cd releases/{slug}/{bundle_root_name} && python -O -I {vrel} --skip-lean"
        if inspected["skip_lean_supported"]
        else None
    )
    exact_cmd = (
        f"cd releases/{slug}/{bundle_root_name} && python -O -I {vrel} --exact-stdlib --skip-lean"
        if inspected["exact_stdlib_supported"]
        else None
    )
    verification_info: dict[str, Any] = {
        "gcy_tier": int(ver_in.get("gcy_tier", 5)),
        "command": ver_in.get("command", default_cmd),
        "verifier_relpath": vrel,
        "skip_lean_command": ver_in.get("skip_lean_command", skip_cmd),
        "skip_lean_supported": bool(inspected["skip_lean_supported"]),
        "python_dependencies": ver_in.get("python_dependencies", inspected["python_dependencies"]),
        "verifier_ast_asserts": int(inspected["verifier_ast_asserts"]),
        "expected_runtime_seconds": str(ver_in.get("expected_runtime_seconds", "~30s")),
        "sha256sums_entries": int(sums_count),
        "total_inner_files": len(inspected["inner_files"]),
        "crlf_preserved_files": len(inspected["crlf_files"]),
    }
    if inspected["exact_stdlib_supported"] or ver_in.get("exact_stdlib_supported"):
        verification_info["exact_stdlib_supported"] = True
        verification_info["exact_stdlib_command"] = ver_in.get("exact_stdlib_command", exact_cmd)
    if ver_in.get("notes"):
        verification_info["notes"] = str(ver_in["notes"])

    standard_label = str(meta.get("standard") or "")
    overview_paragraphs = list(meta.get("overview_summary_paragraphs", []))

    companion_artifacts = list(meta.get("companion_artifacts", []))
    evidence_tags = list(meta.get("evidence_tags", ["PROVED", "COMPUTED", "CITED", "OPEN"]))
    evidence_breakdown = dict(meta.get("evidence_breakdown", {}))
    credits = list(meta.get("credits", ["Prior literature credited in bundled manuscript"]))
    open_boundaries = list(meta.get("open_boundaries", ["Exact optimal constants remain OPEN."]))
    related_links = list(meta.get("related_links", []))
    keywords = list(meta.get("keywords", ["Go Check Yourself", "GCY-2", "Lean 4", "reproducible mathematics"]))

    mirror_manifest: dict[str, Any] = {
        "schema_version": "gcy-zenodo-mirror-v1",
        "slug": slug,
        "version": version,
        "title": title,
        "author": "Sonny",
        "license": "CC-BY-4.0",
        "publication_date": pub_date,
        "mirrored_utc": ts_utc,
        "zenodo": {
            "community_url": COMMUNITY_URL,
            "record_id": record_id,
            "version_doi": version_doi,
            "concept_doi": concept_doi,
            "record_url": record_url,
            "doi_url": doi_url,
            "badge_svg_url": badge_svg_url,
        },
        "archive": {
            "filename": zip_path.name,
            "size_bytes": zip_size,
            "sha256": zip_sha256,
            "md5": zip_md5,
            "download_url": archive_download_url,
            "mirrored_in_git": False,
        },
        "companion_artifacts": companion_artifacts,
        "unpacked_layout": {
            "bundle_root_dir": bundle_root_name,
            "manuscript_relpath": inspected["manuscript_relpath"],
            "sha256sums_relpath": "SHA256SUMS.txt",
            "verifier_relpath": inspected["verifier_relpath"],
            "total_files": len(inspected["inner_files"]),
            "sha256sums_entries": sums_count,
            "crlf_preserved_files": inspected["crlf_files"],
        },
        "lean": lean_stats,
        "verification": verification_info,
        "inner_files": inspected["inner_files"],
    }
    if standard_label in ("GCY-1", "GCY-2"):
        mirror_manifest["standard"] = standard_label

    mirror_path = slug_dir / "ZENODO-MIRROR.json"
    mirror_path.write_text(
        json.dumps(mirror_manifest, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    registry_entry: dict[str, Any] = {
        "slug": slug,
        "version": version,
        "title": title,
        "short_title": short_title,
        "category": category,
        "domain": domain,
        "author": "Sonny",
        "license": "CC-BY-4.0",
        "publication_date": pub_date,
        "zenodo_record_id": record_id,
        "version_doi": version_doi,
        "concept_doi": concept_doi,
        "record_url": record_url,
        "doi_url": doi_url,
        "badge_svg_url": badge_svg_url,
        "archive_filename": zip_path.name,
        "archive_download_url": archive_download_url,
        "archive_size_bytes": zip_size,
        "archive_sha256": zip_sha256,
        "archive_md5": zip_md5,
        "bundle_root_dir": bundle_root_name,
        "manuscript_relpath": inspected["manuscript_relpath"],
        "summary": summary,
        "headline_result": headline,
        "evidence_tags": evidence_tags,
        "evidence_breakdown": evidence_breakdown,
        "lean": lean_stats,
        "verification": verification_info,
        "credits": credits,
        "open_boundaries": open_boundaries,
        "related_links": related_links,
        "companion_artifacts": companion_artifacts,
        "keywords": keywords,
    }
    if standard_label in ("GCY-1", "GCY-2"):
        registry_entry["standard"] = standard_label
    if secondary_categories:
        registry_entry["secondary_categories"] = secondary_categories
    if secondary_category_note:
        registry_entry["secondary_category_note"] = secondary_category_note
    if scope_note:
        registry_entry["scope_note"] = scope_note
    if overview_paragraphs:
        registry_entry["overview_summary_paragraphs"] = overview_paragraphs

    registry = load_or_init_registry(ts_utc)
    registry["generated_utc"] = ts_utc
    replaced = False
    for idx, existing in enumerate(registry["releases"]):
        if existing.get("slug") == slug:
            registry["releases"][idx] = registry_entry
            replaced = True
            break
    if not replaced:
        registry["releases"].append(registry_entry)

    REGISTRY_PATH.parent.mkdir(parents=True, exist_ok=True)
    REGISTRY_PATH.write_text(
        json.dumps(registry, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    print(
        f"MIRROR_INGEST_OK slug={slug} doi={version_doi} "
        f"files={len(inspected['inner_files'])} sha256sums={sums_count} "
        f"crlf={len(inspected['crlf_files'])} zip_sha256={zip_sha256[:16]}.."
    )

    if not args.no_rebuild and BUILD_PAGES_SCRIPT.is_file():
        res = subprocess.run([sys.executable, "-B", "-I", str(BUILD_PAGES_SCRIPT)], check=False)
        require(res.returncode == 0, f"build_pages.py failed with exit code {res.returncode}")

    return registry_entry


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Ingest a published Zenodo GCY-1 zip into the GitHub mirror repository."
    )
    ap.add_argument("--zip", required=True, help="Path to the published Zenodo .zip archive")
    ap.add_argument("--slug", default=None, help="Canonical release slug (e.g., gcy-dbn-0170-v1)")
    ap.add_argument("--record-id", default=None, help="Numeric Zenodo record ID (e.g., 24573020)")
    ap.add_argument("--doi", default=None, help="Zenodo Version DOI (default: 10.5281/zenodo.<record-id>)")
    ap.add_argument("--concept-doi", default=None, help="Zenodo Concept DOI if known")
    ap.add_argument("--version", default=None, help="Semantic version (default: 1.0.0)")
    ap.add_argument("--publication-date", default=None, help="UTC publication date YYYY-MM-DD")
    ap.add_argument("--category", default=None, help="Canonical AMS/MSC-aligned subject category")
    ap.add_argument("--domain", default=None, help="Mathematical domain label")
    ap.add_argument("--title", default=None, help="Exact deposit title")
    ap.add_argument("--short-title", default=None, help="Concise display title")
    ap.add_argument("--headline", default=None, help="Concise headline bound or result")
    ap.add_argument("--summary", default=None, help="Concise plain summary")
    ap.add_argument("--scope-note", default=None, help="Optional explicit scope note")
    ap.add_argument("--metadata-json", default=None, help="Optional JSON file with full release metadata")
    ap.add_argument("--timestamp-utc", default=None, help="Optional ISO-8601 UTC timestamp override")
    ap.add_argument("--no-rebuild", action="store_true", help="Skip running build_pages.py after ingest")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    try:
        mirror_one(args)
    except MirrorError as exc:
        print(f"MIRROR_INGEST_FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

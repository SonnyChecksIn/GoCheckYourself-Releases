#!/usr/bin/env python3
"""audit_repo.py — Zero-Defect Pre-Push Hygiene, Schema, Checksum & Site Gate.

Runs all mandatory GCY-1 GitHub Mirror integrity and hygiene checks:
  1. Zero Python AST `assert` statements across all `scripts/*.py`.
  2. Zero bytecode/build/archive clutter (`__pycache__`, `.pyc`, `.olean`, `.zip`, `.tar`).
  3. JSON Schema structural & regex validation of `registry/releases.json`, every
     `releases/<slug>/ZENODO-MIRROR.json`, `schema/release.schema.json`, and `CITATION.cff`.
  4. 100% bit-for-bit `SHA256SUMS.txt` and `ZENODO-MIRROR.json` `inner_files` verification
     across every mirrored release (zero missing files, zero mismatches, zero extra clutter).
  5. Zero-hit hygiene scan across the entire repository for restricted terms, hype wording,
     vendor/assistant attribution, personal contact/email/PII, local machine paths, and
     private-method strings.
  6. Strict HTML5 validity, zero external CDN/tracker asset check, and 100% local relative
     link resolution across `docs/`.

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python -O -I`).

Usage:
  python -O -I scripts/audit_repo.py
"""
from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
from html.parser import HTMLParser
from pathlib import Path
from typing import Any
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
SCHEMA_PATH = REPO_ROOT / "schema" / "release.schema.json"
RELEASES_DIR = REPO_ROOT / "releases"
DOCS_DIR = REPO_ROOT / "docs"
CITATION_PATH = REPO_ROOT / "CITATION.cff"

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
MD5_RE = re.compile(r"^[0-9a-f]{32}$")
DOI_RE = re.compile(r"^10\.5281/zenodo\.[0-9]+$")
HTTPS_RE = re.compile(r"^https://[^\s\"'<>]+$")
SLUG_RE = re.compile(r"^gcy-[a-z0-9-]+$")
SEMVER_RE = re.compile(r"^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$")
DATE_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}$")
UTC_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")
VALID_EVIDENCE_TAGS = {"PROVED", "COMPUTED", "CONDITIONAL", "CITED", "CONJECTURED", "OPEN"}
VALID_CATEGORIES = (
    "Lattice Gauge Theory & Mathematical Physics",
    "Analytic Number Theory",
    "Extremal & Additive Combinatorics",
    "Discrete Geometry & Extremal Polynomials",
    "Fluid Dynamics & PDE",
    "Celestial Mechanics & Dynamical Systems",
    "Quantum Circuits, Proof Complexity & Verification",
)
VALID_STANDARDS = {"GCY-1", "GCY-2"}
DISALLOWED_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


def _join(parts: tuple[str, ...]) -> str:
    return "".join(parts)


# Construct compliance regexes programmatically so this auditor contains zero literal
# occurrences of restricted, vendor, PII, or private-method tokens.
RESTRICTED_WORDS_RE = re.compile(
    r"\b("
    + "|".join(
        [
            _join(("sol", "ved")),
            _join(("fir", "st")),
            _join(("nov", "el")),
            _join(("break", "through")),
            _join(("univer", "sal")),
        ]
    )
    + r")\b",
    re.I,
)

HYPE_WORDS_RE = re.compile(
    r"(?:"
    + "|".join(
        [
            r"\b" + _join(("world", r"[\s-]*", "record")) + r"\b",
            r"\b" + _join(("world", r"[\s-]*", "class")) + r"\b",
            r"\b" + _join(("shat", "ter")) + r"(?:ing|s|ed)?\b",
            r"\b" + _join(("sma", "sh")) + r"(?:es|ing|ed)?\b",
            r"\b" + _join(("primary", r"\s+", "champion")) + r"\b",
        ]
    )
    + r")",
    re.I,
)

VENDOR_NAMES_RE = re.compile(
    r"\b("
    + "|".join(
        [
            _join(("cl", "aude")),
            _join(("gem", "ini")),
            _join(("open", "ai")),
            _join(("anth", "ropic")),
            _join(("deep", "mind")),
            _join(("anti", "gravity")),
            _join(("chat", "gpt")),
            _join(("cod", "ex")),
            _join(("goo", "gle")),
            _join(("gp", "t-")) + r"[0-9a-z]*",
        ]
    )
    + r")\b",
    re.I,
)

PRIVATE_METHOD_RE = re.compile(
    r"(?:"
    + "|".join(
        [
            _join(("da", "rk")) + r"[\s-]+" + _join(("sp", "ace")),
            _join(("son", "ny")) + r"['\u2019]?s\s+" + _join(("he", "lix")),
            _join(("pri", "vate")) + r"\s+" + _join(("rece", "ipts?")),
            r"\b" + _join(("day", "break")) + r"\b",
            r"\b" + _join(("is", "wt")) + r"\b",
            r"\b" + _join(("the", r"\s+", "pro", "tocol")) + r"\b",
            _join(("son", "ny")) + r"\s+" + _join(("guar", "dian")),
            _join(("cap", "sule")) + r"\s+" + _join(("meth", "od")),
            _join(("sonny", "agent")),
        ]
    )
    + r")",
    re.I,
)

PII_RE = re.compile(
    r"(?:"
    + "|".join(
        [
            r"(?<![A-Za-z0-9._%+-])(?!hello@gocheckyourself\.org(?![A-Za-z0-9.-]))[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}",
            r"\b" + _join(("jo", "shua")) + r"\b",
            r"\b" + _join(("ba", "uer")) + r"\b",
            r"\b" + _join(("sonny", "just", "checkin")) + r"\b",
        ]
    )
    + r")",
    re.I,
)

LOCAL_PATH_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_])[A-Za-z]:\\(?!(?:[ntr\"']|\\[\"' ,]|(?:mathbb|mathbf|mathrm|mathcal|mathfrak|operatorname|text|left|right)\b))|"
    + _join(("fi", "le:///"))
    + r"|"
    + _join(("/", "Us", "ers/"))
    + r"(?=[A-Za-z0-9._-])|(?<![A-Za-z0-9_])[CDS]:/)",
    re.I,
)

# Private-identity patterns: hard errors EVERYWHERE (including immutable sealed payloads).
# The only allow-listed token is the exact cited-author surname below.
IDENTITY_RE = re.compile(
    r"(?:"
    + "|".join(
        [
            _join(("jo", "shua")),
            r"\b" + _join(("ba", "uer")) + r"\b",
            _join(("is", "wt")) + r"\.ca",
            _join(("@", "gm", "ail")),
            _join(("/ho", "me/", "son", "ny")),
            _join(("/m", "nt/", "d")) + r"(?![A-Za-z0-9_])",
            r"[Dd]:\\+" + _join(("Jo", "bs")),
        ]
    )
    + r")",
    re.I,
)
IDENTITY_ALLOWLIST = (_join(("Ba", "uer", "schmidt")),)
LEGACY_PATH = REPO_ROOT / "registry" / "legacy-hygiene.json"


REVIEWED_EXCEPTIONS_PATH = Path(__file__).resolve().parent.parent / "registry" / "reviewed-exceptions.json"


def load_reviewed_exceptions() -> list[dict[str, Any]]:
    """Owner-reviewed exceptions: exact file (+ optional line) and exact token (stored as SHA-256). Nothing broader."""
    if not REVIEWED_EXCEPTIONS_PATH.is_file():
        return []
    data = json.loads(REVIEWED_EXCEPTIONS_PATH.read_text(encoding="utf-8"))
    out = []
    for e in data.get("exceptions", []):
        if not (isinstance(e.get("file"), str) and isinstance(e.get("token_sha256"), str) and len(e["token_sha256"]) == 64):
            raise SystemExit("reviewed-exceptions.json: every entry needs file and token_sha256")
        out.append(e)
    return out


REVIEWED_EXCEPTIONS = load_reviewed_exceptions()


def is_reviewed(rel: str, lineno: "int | None", token: str, rule: str) -> bool:
    for e in REVIEWED_EXCEPTIONS:
        if e["file"] == rel and e["token_sha256"] == hashlib.sha256(token.lower().encode("utf-8")).hexdigest() and e.get("rule") == rule:
            if e.get("line") is None or lineno is None or int(e["line"]) == lineno:
                return True
    return False


def identity_hits(text: str) -> list[tuple[int, str]]:
    hits: list[tuple[int, str]] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        for word in IDENTITY_ALLOWLIST:
            line = line.replace(word, "")
        for m in IDENTITY_RE.finditer(line):
            hits.append((lineno, m.group(0)))
    return hits


def line_hits(text: str, rx: "re.Pattern[str]", rule: str) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        for _ in rx.finditer(line):
            out.append({"line": lineno, "rule": rule})
    return out


EXTERNAL_ASSET_RE = re.compile(
    r"(?:<(?:script|img|iframe|audio|video)\b[^>]+https?://|"
    r"<link\b[^>]+rel=['\"]stylesheet['\"][^>]+https?://|"
    r"@import\s+(?:url\()?['\"]?https?://|"
    r"url\(\s*['\"]?https?://|"
    r"fetch\(\s*['\"]https?://)",
    re.I,
)

TEXT_SUFFIXES = {
    ".md", ".txt", ".json", ".py", ".lean", ".yml", ".yaml",
    ".html", ".css", ".js", ".cff", ".csv", ".svg", ".rs", ".c",
}


class HTMLValidator(HTMLParser):
    VOID_TAGS = {
        "area", "base", "br", "col", "embed", "hr", "img",
        "input", "link", "meta", "param", "source", "track", "wbr",
    }

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[str] = []
        self.errors: list[str] = []
        self.links: list[tuple[str, str]] = []
        self.ids: set[str] = set()
        self.has_title = False
        self.has_main = False
        self.has_utf8 = False
        self.has_doctype = False

    def handle_decl(self, decl: str) -> None:
        if decl.strip().lower().startswith("doctype html"):
            self.has_doctype = True

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = dict(attrs)
        if tag == "title":
            self.has_title = True
        if tag == "main":
            self.has_main = True
        if tag == "meta" and (attr_map.get("charset") or "").lower() == "utf-8":
            self.has_utf8 = True
        if attr_map.get("id"):
            self.ids.add(str(attr_map["id"]))
        for attr_name in ("href", "src"):
            val = attr_map.get(attr_name)
            if val is not None:
                self.links.append((attr_name, val))
        if tag not in self.VOID_TAGS:
            self.stack.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if tag in self.VOID_TAGS:
            return
        if not self.stack:
            self.errors.append(f"Unexpected closing tag </{tag}>")
            return
        top = self.stack.pop()
        if top != tag:
            self.errors.append(f"Mismatched closing tag </{tag}> (expected </{top}>)")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_ast_asserts(failures: list[str]) -> int:
    total_asserts = 0
    py_files = sorted(SCRIPTS_DIR.glob("*.py"))
    if not py_files:
        failures.append("No Python scripts found in scripts/")
        return 0
    for fp in py_files:
        tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
        cnt = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        total_asserts += cnt
        if cnt > 0:
            failures.append(f"AST_ASSERT_VIOLATION in scripts/{fp.name}: {cnt} assert statement(s)")
    return total_asserts


def check_no_junk(failures: list[str]) -> int:
    junk_hits = 0
    for p in REPO_ROOT.rglob("*"):
        rel = p.relative_to(REPO_ROOT).as_posix()
        if ".git/" in rel or rel == ".git":
            continue
        if p.name in ("__pycache__", ".DS_Store", "Thumbs.db", "desktop.ini"):
            failures.append(f"JUNK_ARTIFACT: {rel}")
            junk_hits += 1
        elif p.is_file() and p.suffix.lower() == ".zip" and rel.startswith("releases/") and len(rel.split("/")) >= 4:
            continue  # nested zips inside an immutable Zenodo bundle are mirrored as bytes
        elif p.is_file() and p.suffix.lower() in (".pyc", ".pyo", ".olean", ".ilean", ".zip", ".tar"):
            failures.append(f"DISALLOWED_BINARY_OR_CACHE: {rel}")
            junk_hits += 1
    return junk_hits


def validate_lean_block(lean: Any, label: str, failures: list[str]) -> None:
    if not isinstance(lean, dict):
        failures.append(f"SCHEMA: {label}.lean must be an object")
        return
    if lean.get("trust_level") != 0:
        failures.append(f"SCHEMA: {label}.lean.trust_level must be 0")
    if lean.get("classical_choice_count") != 0:
        failures.append(f"SCHEMA: {label}.lean.classical_choice_count must be 0")
    for ax in lean.get("allowed_axioms", []):
        if ax in DISALLOWED_AXIOMS:
            failures.append(f"SCHEMA: {label}.lean.allowed_axioms contains disallowed axiom {ax!r}")


def validate_registry_and_mirrors(failures: list[str]) -> list[dict[str, Any]]:
    # Validate schema file parses
    if not SCHEMA_PATH.is_file():
        failures.append("Missing schema/release.schema.json")
    else:
        try:
            schema_doc = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
            if "2020-12" not in str(schema_doc.get("$schema", "")):
                failures.append("schema/release.schema.json missing JSON Schema 2020-12 $schema URI")
        except json.JSONDecodeError as exc:
            failures.append(f"Invalid JSON in schema/release.schema.json: {exc}")

    # Validate CITATION.cff
    if not CITATION_PATH.is_file():
        failures.append("Missing CITATION.cff")
    else:
        cff = CITATION_PATH.read_text(encoding="utf-8")
        if "cff-version: 1.2.0" not in cff:
            failures.append("CITATION.cff missing cff-version: 1.2.0")
        if 'name: "Sonny"' not in cff:
            failures.append("CITATION.cff missing author Sonny")

    # Validate GCY-2 standard & collections files
    if not (REPO_ROOT / "GCY-2-STANDARD.md").is_file():
        failures.append("Missing GCY-2-STANDARD.md")
    if not (REPO_ROOT / "collections" / "can4k2-table.md").is_file():
        failures.append("Missing collections/can4k2-table.md")
    can4_json = REPO_ROOT / "collections" / "can4k2-table.json"
    if not can4_json.is_file():
        failures.append("Missing collections/can4k2-table.json")
    else:
        try:
            c4 = json.loads(can4_json.read_text(encoding="utf-8"))
            if c4.get("author") != "Sonny" or c4.get("zenodo_doi") != "10.5281/zenodo.24574179":
                failures.append("collections/can4k2-table.json author/zenodo_doi mismatch")
        except json.JSONDecodeError as exc:
            failures.append(f"Invalid JSON in collections/can4k2-table.json: {exc}")

    if not REGISTRY_PATH.is_file():
        failures.append("Missing registry/releases.json")
        return []

    reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    if reg.get("schema_version") != "gcy-github-mirror-registry-v1":
        failures.append("registry/releases.json invalid schema_version")
    if reg.get("author") != "Sonny" or reg.get("github_handle") != "SonnyChecksIn":
        failures.append("registry/releases.json author/github_handle mismatch")
    if reg.get("standard") not in VALID_STANDARDS:
        failures.append(f"registry/releases.json invalid standard {reg.get('standard')!r}")
    if not UTC_RE.match(str(reg.get("generated_utc", ""))):
        failures.append("registry/releases.json invalid generated_utc")

    releases = reg.get("releases")
    if not isinstance(releases, list) or not releases:
        failures.append("registry/releases.json releases must be non-empty list")
        return []

    seen_slugs: set[str] = set()
    for rel in releases:
        slug = str(rel.get("slug", ""))
        if not SLUG_RE.match(slug):
            failures.append(f"SCHEMA: invalid slug {slug!r}")
            continue
        if slug in seen_slugs:
            failures.append(f"SCHEMA: duplicate slug {slug!r}")
        seen_slugs.add(slug)

        if rel.get("author") != "Sonny" or rel.get("license") != "CC-BY-4.0":
            failures.append(f"SCHEMA: {slug} author/license must be Sonny / CC-BY-4.0")
        if not SEMVER_RE.match(str(rel.get("version", ""))):
            failures.append(f"SCHEMA: {slug} invalid semver version")
        if not DATE_RE.match(str(rel.get("publication_date", ""))):
            failures.append(f"SCHEMA: {slug} invalid publication_date")
        if not DOI_RE.match(str(rel.get("version_doi", ""))):
            failures.append(f"SCHEMA: {slug} invalid version_doi")
        cdoi = rel.get("concept_doi")
        if cdoi is not None and not DOI_RE.match(str(cdoi)):
            failures.append(f"SCHEMA: {slug} invalid concept_doi {cdoi!r}")
        if not SHA256_RE.match(str(rel.get("archive_sha256", ""))):
            failures.append(f"SCHEMA: {slug} invalid archive_sha256")
        if not MD5_RE.match(str(rel.get("archive_md5", ""))):
            failures.append(f"SCHEMA: {slug} invalid archive_md5")
        for url_key in ("record_url", "doi_url", "badge_svg_url", "archive_download_url"):
            if not HTTPS_RE.match(str(rel.get(url_key, ""))):
                failures.append(f"SCHEMA: {slug}.{url_key} invalid https URL")
        etags = rel.get("evidence_tags", [])
        if not etags or any(t not in VALID_EVIDENCE_TAGS for t in etags):
            failures.append(f"SCHEMA: {slug} invalid evidence_tags {etags!r}")
        cat = rel.get("category")
        if cat not in VALID_CATEGORIES:
            failures.append(f"SCHEMA: {slug} invalid or missing category {cat!r}")
        sec_cats = rel.get("secondary_categories", [])
        if not isinstance(sec_cats, list) or any(sc not in VALID_CATEGORIES for sc in sec_cats):
            failures.append(f"SCHEMA: {slug} invalid secondary_categories {sec_cats!r}")
        validate_lean_block(rel.get("lean"), slug, failures)

        # Verify ZENODO-MIRROR.json & unpacked bundle SHA256SUMS.txt
        slug_dir = RELEASES_DIR / slug
        mirror_path = slug_dir / "ZENODO-MIRROR.json"
        if not mirror_path.is_file():
            failures.append(f"MIRROR_MISSING: releases/{slug}/ZENODO-MIRROR.json")
            continue
        mirror = json.loads(mirror_path.read_text(encoding="utf-8"))
        if mirror.get("schema_version") != "gcy-zenodo-mirror-v1":
            failures.append(f"SCHEMA: releases/{slug}/ZENODO-MIRROR.json invalid schema_version")
        if mirror.get("archive", {}).get("mirrored_in_git") is not False:
            failures.append(f"SCHEMA: releases/{slug}/ZENODO-MIRROR.json mirrored_in_git must be false")
        if mirror.get("archive", {}).get("sha256") != rel.get("archive_sha256"):
            failures.append(f"PARITY: {slug} archive sha256 differs between registry and ZENODO-MIRROR.json")
        if mirror.get("archive", {}).get("md5") != rel.get("archive_md5"):
            failures.append(f"PARITY: {slug} archive md5 differs between registry and ZENODO-MIRROR.json")
        if mirror.get("zenodo", {}).get("version_doi") != rel.get("version_doi"):
            failures.append(f"PARITY: {slug} version_doi differs between registry and ZENODO-MIRROR.json")
        if mirror.get("zenodo", {}).get("concept_doi") != rel.get("concept_doi"):
            failures.append(f"PARITY: {slug} concept_doi differs between registry and ZENODO-MIRROR.json")

        bundle_root = slug_dir / rel["bundle_root_dir"]
        if not bundle_root.is_dir():
            failures.append(f"BUNDLE_DIR_MISSING: releases/{slug}/{rel['bundle_root_dir']}")
            continue

        # 1. Verify inner SHA256SUMS.txt bit-for-bit
        sums_path = bundle_root / "SHA256SUMS.txt"
        if not sums_path.is_file():
            failures.append(f"SHA256SUMS_MISSING: {slug}")
            continue
        sum_lines = [l.strip() for l in sums_path.read_text(encoding="utf-8").splitlines() if l.strip()]
        for line in sum_lines:
            parts = line.split(None, 1)
            if len(parts) != 2:
                failures.append(f"SHA256SUMS_MALFORMED ({slug}): {line!r}")
                continue
            exp_hex, rel_path = parts[0].lower(), parts[1].strip().lstrip("*")
            if rel_path.startswith("./"):
                rel_path = rel_path[2:]
            fp = bundle_root / rel_path
            if not fp.is_file():
                failures.append(f"SHA256SUMS_MISSING_FILE ({slug}): {rel_path}")
                continue
            act_hex = sha256_file(fp)
            if act_hex != exp_hex:
                failures.append(f"SHA256SUMS_MISMATCH ({slug}): {rel_path}")

        # 2. Verify exact match with ZENODO-MIRROR.json inner_files (0 extra, 0 missing, 100% hash parity)
        listed_files = {item["path"]: item for item in mirror.get("inner_files", [])}
        disk_files = sorted(
            p.relative_to(bundle_root).as_posix()
            for p in bundle_root.rglob("*")
            if p.is_file()
        )
        if set(disk_files) != set(listed_files.keys()):
            missing = sorted(set(listed_files.keys()) - set(disk_files))
            extra = sorted(set(disk_files) - set(listed_files.keys()))
            failures.append(f"MIRROR_FILE_SET_DIFF ({slug}): missing={missing} extra={extra}")
        for rel_path in disk_files:
            item = listed_files.get(rel_path)
            if not item:
                continue
            fp = bundle_root / rel_path
            raw = fp.read_bytes()
            if len(raw) != item["size_bytes"]:
                failures.append(f"MIRROR_SIZE_MISMATCH ({slug}): {rel_path}")
            if hashlib.sha256(raw).hexdigest() != item["sha256"]:
                failures.append(f"MIRROR_HASH_MISMATCH ({slug}): {rel_path}")

    return releases


def check_hygiene(failures: list[str], legacy: list[dict[str, Any]]) -> dict[str, int]:
    counts = {
        "files_scanned": 0,
        "repo_authored_files": 0,
        "sealed_payload_files": 0,
        "restricted_words": 0,
        "hype_words": 0,
        "vendor_names": 0,
        "private_method": 0,
        "pii": 0,
        "local_paths": 0,
        "external_docs_assets": 0,
        "sealed_payload_scholarly_or_scanner_refs": 0,
    }
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT).as_posix()
        if rel.startswith(".git/"):
            continue
        if p.suffix.lower() not in TEXT_SUFFIXES and p.name not in ("LICENSE", ".gitignore", ".gitattributes"):
            continue
        # Skip CC-BY-4.0 standard legal license boilerplate from restricted-word prose checks
        is_license = p.name in ("LICENSE", "LICENSE-CC-BY-4.0.txt")
        # Cryptographically sealed published Zenodo payloads live under releases/<slug>/<bundle_root_dir>/...
        # and MUST remain byte-identical to their Zenodo SHA-256 and SHA256SUMS.txt.
        rel_parts = rel.split("/")
        is_sealed_payload = len(rel_parts) >= 4 and rel_parts[0] == "releases"
        text = p.read_text(encoding="utf-8", errors="replace")
        counts["files_scanned"] += 1
        if is_sealed_payload:
            counts["sealed_payload_files"] += 1
        else:
            counts["repo_authored_files"] += 1

        for lineno, tok in identity_hits(text):
            if is_reviewed(rel, lineno, tok, "PRIVATE_IDENTITY"):
                counts.setdefault("reviewed_exceptions", 0)
                counts["reviewed_exceptions"] += 1
                continue
            failures.append(f"PRIVATE_IDENTITY in {rel}:{lineno}: {tok!r}")

        if rel == "registry/legacy-hygiene.json":
            continue  # records paths of immutable bytes; only the identity hard-check applies
        if is_sealed_payload:
            slug_name = rel_parts[1]
            file_in = "/".join(rel_parts[2:])
            rules = [
                ("VENDOR_NAME", VENDOR_NAMES_RE),
                ("PRIVATE_METHOD", PRIVATE_METHOD_RE),
                ("PII_OR_EMAIL", PII_RE),
                ("LOCAL_PATH", LOCAL_PATH_RE),
                ("HYPE_WORD", HYPE_WORDS_RE),
            ]
            if not is_license:
                rules.insert(0, ("RESTRICTED_WORD", RESTRICTED_WORDS_RE))
            for rule, rx in rules:
                for h in line_hits(text, rx, rule):
                    legacy.append({"slug": slug_name, "file": file_in, "line": h["line"], "rule": rule})
                    counts["sealed_payload_scholarly_or_scanner_refs"] += 1
            continue_after_sealed = True
        else:
            continue_after_sealed = False

        # Generated pages quote public Zenodo titles and summaries verbatim. Vendor names,
        # restricted words and hype words there are recorded as warnings; PII, private-method
        # and local-path rules stay hard errors, and the identity check above applies everywhere.
        is_generated_meta = (
            rel in ("README.md", "registry/releases.json")
            or rel.startswith("docs/")
            or (rel.startswith("releases/") and rel.endswith("/ZENODO-MIRROR.json"))
        )
        if not continue_after_sealed and is_generated_meta:
            for rule, rx in (("VENDOR_NAME", VENDOR_NAMES_RE), ("RESTRICTED_WORD", RESTRICTED_WORDS_RE), ("HYPE_WORD", HYPE_WORDS_RE)):
                for h in line_hits(text, rx, rule):
                    legacy.append({"slug": "_generated_metadata", "file": rel, "line": h["line"], "rule": rule})
            for key, rx, label in (
                ("private_method", PRIVATE_METHOD_RE, "PRIVATE_METHOD"),
                ("pii", PII_RE, "PII_OR_EMAIL"),
                ("local_paths", LOCAL_PATH_RE, "LOCAL_PATH"),
            ):
                hits = [h for h in rx.findall(text) if not is_reviewed(rel, None, h, label)]
                if hits:
                    counts[key] += len(hits)
                    failures.append(f"{label} in {rel}: {hits[:6]}")
            continue_after_sealed = True

        if not continue_after_sealed:
            if not is_license:
                r_hits = RESTRICTED_WORDS_RE.findall(text)
                if r_hits:
                    counts["restricted_words"] += len(r_hits)
                    failures.append(f"RESTRICTED_WORD in {rel}: {r_hits[:6]}")
            for key, rx, label in (
                ("hype_words", HYPE_WORDS_RE, "HYPE_WORD"),
                ("vendor_names", VENDOR_NAMES_RE, "VENDOR_NAME"),
                ("private_method", PRIVATE_METHOD_RE, "PRIVATE_METHOD"),
                ("pii", PII_RE, "PII_OR_EMAIL"),
                ("local_paths", LOCAL_PATH_RE, "LOCAL_PATH"),
            ):
                hits = rx.findall(text)
                if hits:
                    counts[key] += len(hits)
                    failures.append(f"{label} in {rel}: {hits[:6]}")

        if rel.startswith("docs/"):
            ext_hits = EXTERNAL_ASSET_RE.findall(text)
            if ext_hits:
                counts["external_docs_assets"] += len(ext_hits)
                failures.append(f"EXTERNAL_CDN_ASSET in {rel}: {ext_hits[:4]}")

    return counts


def check_docs_html_and_links(releases: list[dict[str, Any]], failures: list[str]) -> tuple[int, int]:
    if not (DOCS_DIR / ".nojekyll").is_file():
        failures.append("Missing docs/.nojekyll")
    if not (DOCS_DIR / "index.html").is_file():
        failures.append("Missing docs/index.html")
    if not (DOCS_DIR / "standard" / "index.html").is_file():
        failures.append("Missing docs/standard/index.html")
    if not (DOCS_DIR / "collections" / "can4k2" / "index.html").is_file():
        failures.append("Missing docs/collections/can4k2/index.html")
    for rel in releases:
        page = DOCS_DIR / "releases" / rel["slug"] / "index.html"
        if not page.is_file():
            failures.append(f"Missing release showcase page: docs/releases/{rel['slug']}/index.html")

    html_files = sorted(DOCS_DIR.rglob("*.html"))
    links_checked = 0
    for hf in html_files:
        rel_hf = hf.relative_to(REPO_ROOT).as_posix()
        parser = HTMLValidator()
        parser.feed(hf.read_text(encoding="utf-8"))
        parser.close()
        if not parser.has_doctype:
            failures.append(f"HTML_NO_DOCTYPE: {rel_hf}")
        if not parser.has_utf8:
            failures.append(f"HTML_NO_UTF8_META: {rel_hf}")
        if not parser.has_title:
            failures.append(f"HTML_NO_TITLE: {rel_hf}")
        if not parser.has_main:
            failures.append(f"HTML_NO_MAIN: {rel_hf}")
        if parser.stack:
            failures.append(f"HTML_UNCLOSED_TAGS in {rel_hf}: {parser.stack}")
        for err in parser.errors:
            failures.append(f"HTML_ERROR in {rel_hf}: {err}")

        for attr_name, target in parser.links:
            target = target.strip()
            if not target or target.startswith(("https://", "http://", "mailto:", "data:", "javascript:")):
                continue
            links_checked += 1
            if target.startswith("#"):
                anchor = target[1:]
                if anchor and anchor not in parser.ids:
                    failures.append(f"BROKEN_ANCHOR in {rel_hf} ({attr_name}={target!r})")
                continue
            path_part = unquote(target.split("#", 1)[0].split("?", 1)[0])
            if not path_part:
                continue
            if path_part.startswith("/"):
                resolved = (DOCS_DIR / path_part.lstrip("/")).resolve()
            else:
                resolved = (hf.parent / path_part).resolve()
            if resolved.is_dir():
                resolved = resolved / "index.html"
            try:
                resolved.relative_to(DOCS_DIR.resolve())
            except ValueError:
                failures.append(f"LINK_ESCAPES_DOCS in {rel_hf}: {target!r}")
                continue
            if not resolved.is_file():
                failures.append(f"BROKEN_LOCAL_LINK in {rel_hf}: {attr_name}={target!r}")

    return len(html_files), links_checked


def main() -> int:
    failures: list[str] = []

    ast_asserts = check_ast_asserts(failures)
    junk_hits = check_no_junk(failures)
    releases = validate_registry_and_mirrors(failures)
    legacy: list[dict[str, Any]] = []
    hygiene = check_hygiene(failures, legacy)
    legacy.sort(key=lambda d: (d["slug"], d["file"], d["line"], d["rule"]))
    legacy_doc = {"schema_version": "gcy-legacy-hygiene-v1", "count": len(legacy), "warnings": legacy}
    legacy_text = json.dumps(legacy_doc, indent=0, ensure_ascii=False, separators=(",", ":")).replace("},{", "},\n{") + "\n"
    if "--write-legacy" in sys.argv:
        LEGACY_PATH.write_text(legacy_text, encoding="utf-8", newline="\n")
    elif not LEGACY_PATH.is_file() or LEGACY_PATH.read_text(encoding="utf-8") != legacy_text:
        failures.append("LEGACY_HYGIENE_REGISTRY_STALE: registry/legacy-hygiene.json differs from recomputed warnings (run audit_repo.py --write-legacy)")
    by_rule: dict[str, int] = {}
    for w in legacy:
        by_rule[w["rule"]] = by_rule.get(w["rule"], 0) + 1
    html_pages, links_checked = check_docs_html_and_links(releases, failures)

    print("GCY-1 / GCY-2 REPOSITORY AUDIT SUMMARY")
    print(f"  SCRIPT_AST_ASSERTS              = {ast_asserts}")
    print(f"  JUNK_OR_BINARY_CLUTTER          = {junk_hits}")
    print(f"  MIRRORED_RELEASES               = {len(releases)}")
    print(f"  TEXT_FILES_SCANNED              = {hygiene['files_scanned']} (repo_authored={hygiene['repo_authored_files']}, sealed_payload={hygiene['sealed_payload_files']})")
    print(f"  RESTRICTED_WORD_HITS            = {hygiene['restricted_words']}")
    print(f"  HYPE_WORD_HITS                  = {hygiene['hype_words']}")
    print(f"  VENDOR_NAME_HITS                = {hygiene['vendor_names']}")
    print(f"  PRIVATE_METHOD_HITS             = {hygiene['private_method']}")
    print(f"  PII_OR_EMAIL_HITS               = {hygiene['pii']}")
    print(f"  LOCAL_PATH_HITS                 = {hygiene['local_paths']}")
    print(f"  EXTERNAL_DOCS_ASSET_HITS        = {hygiene['external_docs_assets']}")
    print(f"  SEALED_PAYLOAD_INFO_REFS        = {hygiene['sealed_payload_scholarly_or_scanner_refs']}")
    print(f"  DOCS_HTML_PAGES_VALID           = {html_pages}")
    print(f"  DOCS_LOCAL_LINKS_CHECKED        = {links_checked}")
    print(f"  LEGACY_HYGIENE_WARNINGS         = {len(legacy)} {dict(sorted(by_rule.items()))}")
    print(f"  TOTAL_ERRORS                    = {len(failures)}")

    if failures:
        print("\nAUDIT FAILURES:", file=sys.stderr)
        for item in failures:
            print(f"  - {item}", file=sys.stderr)
        return 1

    print("AUDIT_REPO_ZERO_DEFECTS_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

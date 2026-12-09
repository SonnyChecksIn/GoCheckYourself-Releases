#!/usr/bin/env python3
"""Offline verifier for gcy-p92-krajicek-rank-obstruction-v1-r3.3 (version 1.2.3). Pure stdlib, zero-assert. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Honest residual:
- Re-derives finite design spaces, Lemma 4.1/4.1a/4.2 exact survival rates, Lemma 3.3a odd-prime witnesses,
  rational thresholds, AST zero-assert, endpoint tree snapshot invariance, closed JSON schemas, supplementary-output grammar,
  PDF structure and page-count consistency against Tectonic log, approved_text_digests, release_state,
  and gcy-claims-v2.5 / gcy-receipts-v1.2 parity with non-vacuity kill tests.
- Does not verify verbatim Proc. AMS 152 (2024) / arXiv LaTeX text reconciliation (OPEN).
- Visual typesetting inspection of the rendered PDF remains outside the offline Python verifier.
- Because verify.py and claims.json reside inside the archive, root cannot authenticate itself;
  obtain the external archive SHA-256 digest from a trusted channel (the Zenodo record or sidecar).

Invoked internally via root verify.py (`python3 -B -O -I -S verify.py`); direct execution is refused with exit 2 (B13-R10.1).
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n")
    raise SystemExit(2)

import ast
import datetime
import hashlib
import itertools
import json
import math
import os
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import zlib
from fractions import Fraction as Q
from pathlib import Path, PurePosixPath

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLUG = "gcy-p92-krajicek-rank-obstruction-v1-r3.3"
VERSION = "1.2.3"
EXPECTED_PDF_PAGES = 6
LN2_LO, LN2_HI = Q(693147, 10 ** 6), Q(693148, 10 ** 6)       # 0.693147 < ln 2 < 0.693148
E2_LO, E2_HI = Q(7389056, 10 ** 6), Q(7389057, 10 ** 6)       # 7.389056 < e^2 < 7.389057
# B13-R11: verify.py authenticates and preloads gcy_claims & gcy_receipts into sys.modules via importlib (no sys.path mutation).
import gcy_claims as gc
import gcy_receipts as gr

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

EXPECTED_DIRS = frozenset({"data", "paper", "scripts", "scripts/supplementary"})

EXPECTED_BUNDLE_FILES = (
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "NOTICE.md",
    "README.md",
    "REPORT.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/claims.json",
    f"paper/{SLUG}.log",
    f"paper/{SLUG}.pdf",
    f"paper/{SLUG}.tex",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/supplementary/php_rank_check-OUTPUT.txt",
    "scripts/supplementary/php_rank_check.py",
    "scripts/supplementary/php_rank_check_rref-OUTPUT.txt",
    "scripts/supplementary/php_rank_check_rref.py",
    "scripts/supplementary/r1_param_checks-OUTPUT.txt",
    "scripts/supplementary/r1_param_checks.py",
    "scripts/supplementary/second_read_params-OUTPUT.txt",
    "scripts/supplementary/second_read_params.py",
    "scripts/supplementary/second_read_rank1_hunt-OUTPUT.txt",
    "scripts/supplementary/second_read_rank1_hunt.py",
    "scripts/supplementary/second_read_rank_attack-EXTRA-OUTPUT.txt",
    "scripts/supplementary/second_read_rank_attack-OUTPUT.txt",
    "scripts/supplementary/second_read_rank_attack.py",
    "scripts/verify_bundle.py",
    "verify.py",
)

EXPECTED_STAGE2_CASES = [
    "rand-2CNF n=4 seed=3/F2/d2",
    "rand-2CNF n=4 seed=3/F3/d2",
    "rand-2CNF n=5 seed=8/F2/d2",
    "rand-2CNF n=5 seed=8/F3/d2",
    "rand-2CNF n=4 seed=11/F2/d2",
    "rand-2CNF n=4 seed=11/F3/d2",
    "PHP^3_2/F2/d2",
    "PHP^3_2/F2/d3",
    "PHP^3_2/F3/d2",
    "PHP^3_2/F3/d3",
    "K5 perfect matching/F3/d2",
]

FORBIDDEN_TRUST_KEYS = frozenset({
    "l3_extra_claim",
    "skip_checks",
    "skip_integrity",
    "allow_skip",
    "bypass",
    "ignore_errors",
    "disable_checks",
    "unsafe_mode",
    "allow_unverified",
})

MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  (\S.*)$")
ISO_TS_RE = re.compile(r"\b\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\b")
INJECTED_DIAG_RE = re.compile(
    r"(?:^|\n)\s*(?:error:\s*compilation failed|warning:\s*declaration uses ['`]?sorry['`]?)\s*(?:$|\n)",
    re.IGNORECASE,
)

PINNED_DATA_CLAIMS = {
    "label": "Constants stated in MANUSCRIPT.md and re-derived by scripts/verify_bundle.py",
    "f_2": "5/8",
    "f_p_odd": "(2p-1)/p^2",
    "problem35_threshold_base2": 11,
    "problem35_threshold_natural": 17,
    "slope_tree_p2": "2.9496",
    "slope_allowed_p2": "3.7725",
    "slope_rank1_p2": "4.819",
    "rank1_first_failure_S": 8,
    "thmA_checked_range": "primes p < 120; S <= 4999 and S = 2^t, t <= 196",
    "propC_prime_n_from": 4,
    "sources": ["arXiv:2301.10617v3 [K24]", "arXiv:2609.35927v2 [K26]"],
}

DATA_CLAIMS_INT_KEYS = (
    "problem35_threshold_base2",
    "problem35_threshold_natural",
    "rank1_first_failure_S",
    "propC_prime_n_from",
)


def eval_fp_formula(expr: str, p_val: int) -> Q:
    """Safely evaluate a rational expression in `p` (e.g. '(2p-1)/p^2') at integer p_val using exact Fractions."""
    if not isinstance(expr, str) or not expr.strip():
        raise ValueError(f"Empty f_p_odd expression: {expr!r}")
    s = expr.strip().replace("^", "**")
    s = re.sub(r"(\d|\))\s*(p|\()", r"\1*\2", s)
    s = re.sub(r"(p)\s*(\()", r"\1*\2", s)
    tree = ast.parse(s, mode="eval")

    def _ev(node):
        if isinstance(node, ast.Expression):
            return _ev(node.body)
        if isinstance(node, ast.Constant):
            if type(node.value) is int:
                return Q(node.value, 1)
            raise ValueError(f"Unsupported constant {node.value!r} in {expr!r}")
        if isinstance(node, ast.Name):
            if node.id == "p":
                return Q(p_val, 1)
            raise ValueError(f"Unsupported symbol {node.id!r} in {expr!r}")
        if isinstance(node, ast.UnaryOp):
            v = _ev(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return -v
            raise ValueError(f"Unsupported unary op in {expr!r}")
        if isinstance(node, ast.BinOp):
            l, r = _ev(node.left), _ev(node.right)
            if isinstance(node.op, ast.Add):
                return l + r
            if isinstance(node.op, ast.Sub):
                return l - r
            if isinstance(node.op, ast.Mult):
                return l * r
            if isinstance(node.op, ast.Div):
                if r == 0:
                    raise ValueError(f"Division by zero in {expr!r} at p={p_val}")
                return l / r
            if isinstance(node.op, ast.Pow):
                if r.denominator != 1 or r.numerator < 0:
                    raise ValueError(f"Non-negative integer exponent required in {expr!r}")
                return l ** r.numerator
        raise ValueError(f"Unsupported AST node {type(node).__name__} in {expr!r}")

    return _ev(tree)


def fail(stage: str, msg: str) -> bool:
    print(f"  [{stage}] FAIL: {msg}")
    return False


def primes_below(N: int) -> list[int]:
    return [q for q in range(2, N) if all(q % r for r in range(2, int(q ** 0.5) + 1))]


# ------------------------------------------------------------------ canonical manifest & inventory
def _is_canonical_relpath(rel: str) -> bool:
    if not rel or rel != rel.strip():
        return False
    if "\\" in rel or rel.startswith("/") or rel.endswith("/") or "//" in rel:
        return False
    parts = rel.split("/")
    if any(p in ("", ".", "..") for p in parts):
        return False
    return PurePosixPath(rel).as_posix() == rel


def _walk_actual_files(
    root: str | Path,
    *,
    walk_fn=os.walk,
    lstat_fn=os.lstat,
    check_dir_symlinks: bool = True,
    check_non_regular: bool = True,
    check_hardlinks: bool = True,
    check_dirs: bool = True,
    expected_dirs: frozenset[str] = EXPECTED_DIRS,
) -> tuple[list[str], list[str]]:
    base = Path(root)
    actual_dirs: set[str] = set()
    actual: list[str] = []
    errs: list[str] = []
    for dp, dns, fs in walk_fn(base, followlinks=False):
        dns.sort()
        keep_dns: list[str] = []
        for d in list(dns):
            dp_sub = os.path.join(dp, d)
            rel_d = os.path.relpath(dp_sub, base).replace(os.sep, "/")
            if d == "__pycache__":
                if check_dirs:
                    errs.append(f"forbidden __pycache__ directory {rel_d}")
                continue
            st_d = lstat_fn(dp_sub)
            is_d_link = stat.S_ISLNK(st_d.st_mode) or (lstat_fn is os.lstat and os.path.islink(dp_sub))
            if is_d_link:
                if check_dir_symlinks:
                    errs.append(f"forbidden symlink directory {rel_d}")
                continue
            if not stat.S_ISDIR(st_d.st_mode):
                if check_non_regular:
                    errs.append(f"forbidden non-directory entry {rel_d}")
                continue
            actual_dirs.add(rel_d)
            keep_dns.append(d)
        dns[:] = keep_dns
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, base).replace(os.sep, "/")
            st_f = lstat_fn(fp)
            is_f_link = stat.S_ISLNK(st_f.st_mode) or (lstat_fn is os.lstat and os.path.islink(fp))
            if is_f_link:
                if check_non_regular:
                    errs.append(f"forbidden symlink file {rel}")
                continue
            if not stat.S_ISREG(st_f.st_mode):
                if check_non_regular:
                    errs.append(f"forbidden non-regular file {rel}")
                continue
            if check_hardlinks and getattr(st_f, "st_nlink", 1) != 1:
                errs.append(f"forbidden hardlinked file (st_nlink={st_f.st_nlink}) {rel}")
                continue
            if f.endswith((".pyc", ".pyo")):
                errs.append(f"forbidden compiled Python artifact {rel}")
            actual.append(rel)
    if check_dirs:
        exp_d = set(expected_dirs)
        if actual_dirs != exp_d:
            errs.append(f"directory inventory mismatch missing={sorted(exp_d - actual_dirs)} extra={sorted(actual_dirs - exp_d)}")
    return actual, errs


def verify_sha256sums_manifest(
    root: str | Path,
    manifest_data: bytes | str,
    expected_files: tuple[str, ...] = EXPECTED_BUNDLE_FILES,
    *,
    check_digests: bool = True,
) -> tuple[bool, str]:
    """Production manifest verifier enforcing exact B13-R10.3 canonical grammar, sortedness, uniqueness, inventory, and digests."""
    base = Path(root)
    raw_bytes = manifest_data.encode("utf-8") if isinstance(manifest_data, str) else manifest_data
    listed, parse_errs = gr.parse_strict_sha256sums(raw_bytes, label="SHA256SUMS.txt")
    if parse_errs:
        return False, "; ".join(parse_errs[:4])
    if "SHA256SUMS.txt" in listed:
        return False, "SHA256SUMS.txt must not self-list"
    for rel in listed:
        if not _is_canonical_relpath(rel):
            return False, f"non-canonical relative path in SHA256SUMS.txt: {rel!r}"

    actual_files, walk_errs = _walk_actual_files(base)
    if walk_errs:
        return False, "; ".join(walk_errs[:4])

    inv_errs = gr.check_exact_file_inventory(
        actual_files,
        expected_files,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=True,
        label="Stage 0 Inventory",
    )
    if inv_errs:
        return False, "; ".join(inv_errs)

    exp_set = set(expected_files)
    listed_set = set(listed.keys())
    missing_in_manifest = sorted(exp_set - listed_set)
    extra_in_manifest = sorted(listed_set - exp_set)
    if missing_in_manifest:
        return False, f"missing from SHA256SUMS.txt: {missing_in_manifest}"
    if extra_in_manifest:
        return False, f"unexpected entry in SHA256SUMS.txt: {extra_in_manifest}"

    for rel in sorted(listed.keys()):
        fp = base / rel
        if not fp.is_file():
            return False, f"missing file {rel}"
        if check_digests:
            got = hashlib.sha256(fp.read_bytes()).hexdigest()
            if got != listed[rel]:
                return False, f"hash mismatch {rel}"

    return True, f"{len(listed)}/{len(expected_files)} sealed files, canonical unique inventory, no __pycache__"


def run_tamper_sha_control(root: str | Path = ROOT) -> tuple[bool, str, str]:
    """Non-vacuous tamper_sha control passing a real corrupted manifest through verify_sha256sums_manifest."""
    base = Path(root)
    pth = base / "SHA256SUMS.txt"
    if not pth.is_file():
        return False, "SHA256SUMS.txt missing", "SHA256SUMS.txt missing"
    orig_text = pth.read_text(encoding="utf-8")
    corrupted_lines: list[str] = []
    mutated = False
    for ln in orig_text.splitlines():
        if ln.endswith("  README.md") and not mutated:
            flip = "1" if ln[0] != "1" else "0"
            corrupted_lines.append(flip + ln[1:])
            mutated = True
        else:
            corrupted_lines.append(ln)
    if not mutated:
        return False, "README.md entry not found in SHA256SUMS.txt", "README.md missing"
    bad_text = "\n".join(corrupted_lines) + "\n"

    diag_box: list[str] = []

    def _on() -> tuple[bool, str]:
        ok, diag = verify_sha256sums_manifest(base, bad_text, EXPECTED_BUNDLE_FILES, check_digests=True)
        diag_box.append(diag)
        if not ok and "hash mismatch README.md" in diag:
            return False, diag
        return True, f"unexpected outcome ok={ok}, diag={diag}"

    def _off() -> tuple[bool, str]:
        return verify_sha256sums_manifest(base, bad_text, EXPECTED_BUNDLE_FILES, check_digests=False)

    kt_ok, kt_msg = gr.run_kill_test("tamper_sha", _on, _off)
    return kt_ok, (diag_box[0] if diag_box else ""), kt_msg


# ------------------------------------------------------------------ closed schemas & semantic checks
def _scan_forbidden_keys(obj, path: str = "<root>") -> list[str]:
    errs: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                errs.append(f"{path}: non-string JSON key {k!r}")
                continue
            if k in FORBIDDEN_TRUST_KEYS or k.startswith("L3X "):
                errs.append(f"{path}: forbidden trust-hole/mutated key {k!r}")
            errs.extend(_scan_forbidden_keys(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            errs.extend(_scan_forbidden_keys(item, f"{path}[{i}]"))
    return errs



def rational_ln2_bracket(terms: int = 16) -> tuple[Q, Q]:
    """Rigorous rational bracket (lo, hi) for ln(2) via 2 * sum_{k=0}^{terms-1} 1/((2k+1) * 3^(2k+1))."""
    lo = Q(0, 1)
    for k in range(terms):
        lo += Q(2, (2 * k + 1) * (3 ** (2 * k + 1)))
    # Positive tail <= 2 / ((2*terms+1) * 3^(2*terms+1)) * sum_{j>=0} (1/9)^j = 9 / (4 * (2*terms+1) * 3^(2*terms+1))
    rem = Q(9, 4 * (2 * terms + 1) * (3 ** (2 * terms + 1)))
    return lo, lo + rem


def _two_over_log2_ratio_le(num: int, den: int, bound: Q) -> bool:
    """Exact integer-power decision for 2 / log2(num / den) <= bound (num > den > 0, bound > 0)."""
    if bound <= 0 or num <= den or den <= 0:
        return False
    # 2 / log2(num/den) <= bound  <=>  2/bound <= log2(num/den)  <=>  2^(p/q) <= num/den  <=>  2^p * den^q <= num^q
    frac = Q(2, 1) / bound
    p_exp, q_exp = frac.numerator, frac.denominator
    return (1 << p_exp) * (den ** q_exp) <= (num ** q_exp)


def verify_p2_slope_bounds(
    slope_tree_str: str,
    slope_allowed_str: str,
    slope_rank1_str: str,
    *,
    check_outward: bool = True,
) -> list[str]:
    """Rigorous rational/integer-power verification of Theorem A and Remark 6.3 p=2 slopes (P92-R15-01)."""
    errs: list[str] = []
    if not check_outward:
        return errs
    try:
        u = Q(slope_tree_str)
        lo_a = Q(slope_allowed_str)
        r1 = Q(slope_rank1_str)
    except Exception as exc:
        return [f"invalid slope rational literal: {exc}"]

    ln2_lo, ln2_hi = rational_ln2_bracket(16)
    if not (LN2_LO < ln2_lo and ln2_hi < LN2_HI):
        errs.append("LN2_LO/LN2_HI constants inconsistent with rational Taylor bracket")

    # 1. Outward upper bound: 2 / log2(8/5) <= u, and tight within 1e-4 (2 / log2(8/5) > u - 1e-4)
    if not _two_over_log2_ratio_le(8, 5, u):
        errs.append(f"outward upper bound failed: 2/log2(8/5) > {slope_tree_str}")
    elif _two_over_log2_ratio_le(8, 5, u - Q(1, 10000)):
        errs.append(f"upper bound {slope_tree_str} is not tight to 4 decimals")

    # 2. Outward lower bound: 4*ln(2) + 1 >= lo_a, and tight within 1e-4 (4*ln(2) + 1 < lo_a + 1e-4)
    allowed_lo = 4 * ln2_lo + 1
    allowed_hi = 4 * ln2_hi + 1
    if allowed_lo < lo_a:
        errs.append(f"outward lower bound failed: 4*ln(2)+1 < {slope_allowed_str}")
    elif allowed_hi >= lo_a + Q(1, 10000):
        errs.append(f"lower bound {slope_allowed_str} is not tight to 4 decimals")

    # 3. Separation u < lo_a
    if not (u < lo_a):
        errs.append(f"outward slope bounds do not separate: {slope_tree_str} >= {slope_allowed_str}")

    # 4. Remark 6.3 rank-1 slope: 2/log2(4/3) in (r1 - 0.0005, r1 + 0.0005) and strictly exceeds 3.773 > 4*ln(2)+1
    r1_lo = r1 - Q(5, 10000)
    r1_hi = r1 + Q(5, 10000)
    if _two_over_log2_ratio_le(4, 3, r1_lo) or not _two_over_log2_ratio_le(4, 3, r1_hi):
        errs.append(f"rank-1 slope {slope_rank1_str} outside 3-decimal bracket for 2/log2(4/3)")
    if not (allowed_hi < Q(3773, 1000) < r1_lo):
        errs.append(f"rank-1 slope separation 4*ln(2)+1 < 3.773 < 2/log2(4/3) failed")
    return errs


def validate_data_claims_schema(claims: dict, *, check_math: bool = True) -> list[str]:
    """Closed-schema and exact-type validator for data/claims.json."""
    errs: list[str] = []
    if not isinstance(claims, dict):
        return ["data/claims.json root must be a JSON object"]
    errs.extend(_scan_forbidden_keys(claims, "data/claims.json"))

    expected_keys = set(PINNED_DATA_CLAIMS.keys())
    actual_keys = set(claims.keys())
    missing = sorted(expected_keys - actual_keys)
    extra = sorted(actual_keys - expected_keys)
    if missing:
        errs.append(f"data/claims.json missing required keys: {missing}")
    if extra:
        errs.append(f"data/claims.json unexpected extra keys: {extra}")

    for ik in DATA_CLAIMS_INT_KEYS:
        if ik in claims:
            val = claims[ik]
            if type(val) is not int or val < 0:
                errs.append(f"data/claims.json[{ik!r}] must be non-negative int, got {val!r} ({type(val).__name__})")

    for sk in ("label", "f_2", "f_p_odd", "slope_tree_p2", "slope_allowed_p2", "slope_rank1_p2", "thmA_checked_range"):
        if sk in claims and (type(claims[sk]) is not str or not claims[sk].strip()):
            errs.append(f"data/claims.json[{sk!r}] must be non-empty str")

    if "sources" in claims:
        srcs = claims["sources"]
        if not isinstance(srcs, list) or not all(type(x) is str and x.strip() for x in srcs):
            errs.append("data/claims.json['sources'] must be list of non-empty str")

    errs.extend(gr.check_pinned_json_fields(claims, PINNED_DATA_CLAIMS, label="data/claims.json"))

    if check_math and "f_2" in claims and type(claims["f_2"]) is str:
        try:
            if Q(claims["f_2"]) != formula(2, 2):
                errs.append(f"data/claims.json f_2={claims['f_2']!r} != 5/8")
        except Exception as exc:
            errs.append(f"data/claims.json f_2 parse error: {exc}")
    if check_math and "f_p_odd" in claims and type(claims["f_p_odd"]) is str:
        try:
            for pv in (3, 5, 7, 11):
                if eval_fp_formula(claims["f_p_odd"], pv) != formula(pv, 1):
                    errs.append(f"data/claims.json f_p_odd={claims['f_p_odd']!r} != (2p-1)/p^2 at p={pv}")
                    break
        except Exception as exc:
            errs.append(f"data/claims.json f_p_odd parse error: {exc}")
    if check_math and all(type(claims.get(k)) is str for k in ("slope_tree_p2", "slope_allowed_p2", "slope_rank1_p2")):
        errs.extend(verify_p2_slope_bounds(claims["slope_tree_p2"], claims["slope_allowed_p2"], claims["slope_rank1_p2"]))
    return errs


def _check_exact_keys(obj, allowed: set[str], required: set[str], label: str) -> list[str]:
    if not isinstance(obj, dict):
        return [f"{label}: expected JSON object"]
    got = set(obj.keys())
    errs: list[str] = []
    miss = sorted(required - got)
    ext = sorted(got - allowed)
    if miss:
        errs.append(f"{label}: missing required key(s) {miss}")
    if ext:
        errs.append(f"{label}: unexpected extra key(s) {ext}")
    return errs


def validate_claims_manifest_schema(manifest: dict) -> list[str]:
    """Closed-schema validator at every nesting level of claims.json."""
    errs: list[str] = []
    if not isinstance(manifest, dict):
        return ["claims.json root must be a JSON object"]
    errs.extend(_scan_forbidden_keys(manifest, "claims.json"))

    top_keys = {
        "schema_version",
        "bundle_id",
        "version",
        "required_files",
        "receipts",
        "claims",
        "tex_logs",
        "generated_blocks",
        "doc_coverage",
        "non_claim_allowlist",
        "release_state",
        "publication_authorized",
        "external_specialist_review",
        "approved_text_digests",
    }
    errs.extend(_check_exact_keys(manifest, top_keys, top_keys, "claims.json"))

    errs.extend(
        gr.check_pinned_json_fields(
            manifest,
            {
                "schema_version": "gcy-claims-v2.5",
                "bundle_id": SLUG,
                "version": VERSION,
                "release_state": "DRAFT",
                "publication_authorized": False,
                "external_specialist_review": "OPEN",
            },
            label="claims.json",
        )
    )

    exp_req_files = sorted(set(EXPECTED_BUNDLE_FILES) | {"SHA256SUMS.txt"})
    if manifest.get("required_files") != exp_req_files:
        errs.append("claims.json required_files does not match exact sorted bundle inventory")

    receipts = manifest.get("receipts")
    errs.extend(_check_exact_keys(receipts, {"stage2_design_cases"}, {"stage2_design_cases"}, "claims.json.receipts"))
    if isinstance(receipts, dict) and isinstance(receipts.get("stage2_design_cases"), dict):
        s2 = receipts["stage2_design_cases"]
        errs.extend(_check_exact_keys(s2, {"expected_ids"}, {"expected_ids"}, "claims.json.receipts.stage2_design_cases"))
        if s2.get("expected_ids") != EXPECTED_STAGE2_CASES:
            errs.append("claims.json.receipts.stage2_design_cases.expected_ids mismatch")

    claims_list = manifest.get("claims")
    if not isinstance(claims_list, list) or len(claims_list) != 6:
        errs.append(f"claims.json.claims must be a list of length 6, got {type(claims_list).__name__}")
    else:
        claim_allowed = {
            "id", "status", "forbidden_statuses", "statement", "locations",
            "evidence", "bounds",
        }
        claim_req = {"id", "status", "statement", "locations", "evidence"}
        for idx, cl in enumerate(claims_list):
            lbl = f"claims.json.claims[{idx}]"
            errs.extend(_check_exact_keys(cl, claim_allowed, claim_req, lbl))
            if not isinstance(cl, dict):
                continue
            locs = cl.get("locations", [])
            if isinstance(locs, list):
                for lidx, loc in enumerate(locs):
                    errs.extend(_check_exact_keys(loc, {"file", "pattern"}, {"file", "pattern"}, f"{lbl}.locations[{lidx}]"))
            bounds = cl.get("bounds", [])
            if isinstance(bounds, list):
                for bidx, b in enumerate(bounds):
                    b_allowed = {"id", "direction", "endpoint", "data_file", "data_path", "locations"}
                    b_req = {"id", "direction", "locations"}
                    errs.extend(_check_exact_keys(b, b_allowed, b_req, f"{lbl}.bounds[{bidx}]"))
                    if isinstance(b, dict) and isinstance(b.get("endpoint"), dict):
                        errs.extend(_check_exact_keys(b["endpoint"], {"exact", "lo", "hi", "arb"}, set(), f"{lbl}.bounds[{bidx}].endpoint"))
                    if isinstance(b, dict) and isinstance(b.get("locations"), list):
                        for blidx, bloc in enumerate(b["locations"]):
                            errs.extend(_check_exact_keys(bloc, {"file", "pattern"}, {"file", "pattern"}, f"{lbl}.bounds[{bidx}].locations[{blidx}]"))
            ev = cl.get("evidence")
            ev_allowed = {"data_file", "data_checks", "note"}
            errs.extend(_check_exact_keys(ev, ev_allowed, set(), f"{lbl}.evidence"))
            if isinstance(ev, dict) and "data_checks" in ev:
                dcs = ev["data_checks"]
                if not isinstance(dcs, list):
                    errs.append(f"{lbl}.evidence.data_checks must be a list")
                else:
                    for didx, dc in enumerate(dcs):
                        errs.extend(_check_exact_keys(dc, {"path", "equals"}, {"path", "equals"}, f"{lbl}.evidence.data_checks[{didx}]"))

    tlogs = manifest.get("tex_logs")
    if tlogs != [{"file": f"paper/{SLUG}.log"}]:
        errs.append(f"claims.json.tex_logs must equal [{{'file': 'paper/{SLUG}.log'}}]")

    gblocks = manifest.get("generated_blocks")
    if not isinstance(gblocks, list) or len(gblocks) != 2:
        errs.append("claims.json.generated_blocks must be list of length 2")
    else:
        gb_keys = {"id", "file", "format", "marker_style", "claim_ids"}
        for idx, gb in enumerate(gblocks):
            errs.extend(_check_exact_keys(gb, gb_keys, gb_keys, f"claims.json.generated_blocks[{idx}]"))

    dc = manifest.get("doc_coverage")
    dc_keys = {"docs", "strict_allowlist", "v2_1", "v2_2"}
    errs.extend(_check_exact_keys(dc, dc_keys, dc_keys, "claims.json.doc_coverage"))
    if isinstance(dc, dict):
        for bk in ("strict_allowlist", "v2_1", "v2_2"):
            if dc.get(bk) is not True:
                errs.append(f"claims.json.doc_coverage.{bk} must be true")
        if isinstance(dc.get("docs"), list):
            for didx, item in enumerate(dc["docs"]):
                if isinstance(item, dict):
                    errs.extend(_check_exact_keys(item, {"file", "mode"}, {"file", "mode"}, f"claims.json.doc_coverage.docs[{didx}]"))
                elif type(item) is not str:
                    errs.append(f"claims.json.doc_coverage.docs[{didx}] must be str or dict")

    al = manifest.get("non_claim_allowlist")
    if not isinstance(al, list) or not al:
        errs.append("claims.json.non_claim_allowlist must be non-empty list")
    else:
        al_keys = {"file", "match", "reason", "occurrences"}
        for idx, entry in enumerate(al):
            errs.extend(_check_exact_keys(entry, al_keys, al_keys, f"claims.json.non_claim_allowlist[{idx}]"))
            if isinstance(entry, dict):
                occ = entry.get("occurrences")
                if type(occ) is not int or occ < 1:
                    errs.append(f"claims.json.non_claim_allowlist[{idx}].occurrences must be positive int, got {occ!r}")

    atd = manifest.get("approved_text_digests")
    expected_atd_keys = {
        "README.md",
        "CITATION.cff",
        "MANUSCRIPT.md",
        "REPORT.md",
        "NOTICE.md",
        "REVIEW-ALLOWLIST.md",
        "FINDINGS-CLOSURE.md",
        f"paper/{SLUG}.tex",
    }
    errs.extend(_check_exact_keys(atd, expected_atd_keys, expected_atd_keys, "claims.json.approved_text_digests"))
    return errs


def extract_pdf_page_count(pdf_bytes: bytes) -> tuple[int | None, int, str]:
    """Extract PDF page count purely in stdlib (supporting FlateDecode object streams)."""
    if not pdf_bytes.startswith(b"%PDF-"):
        return None, 0, "PDF missing %PDF- header"
    if b"%%EOF" not in pdf_bytes[-1024:]:
        return None, 0, "PDF missing %%EOF trailer"
    chunks = [pdf_bytes]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.S):
        try:
            chunks.append(zlib.decompress(m.group(1)))
        except Exception:
            pass
    merged = b"\n".join(chunks)
    counts = [int(x) for x in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", merged, re.S)]
    counts += [int(x) for x in re.findall(rb"/Count\s+(\d+)[^>]*?/Type\s*/Pages\b", merged, re.S)]
    page_objs = len(re.findall(rb"/Type\s*/Page(?![a-zA-Z])", merged))
    if not counts or page_objs == 0:
        return None, page_objs, "PDF missing /Type /Pages /Count or /Type /Page objects"
    return max(counts), page_objs, ""


def validate_pdf_and_tex_log(
    pdf_bytes: bytes,
    log_text: str,
    *,
    expected_pages: int = EXPECTED_PDF_PAGES,
    slug: str = SLUG,
    check_pdf_structure: bool = True,
    check_log_structure: bool = True,
) -> list[str]:
    """Production PDF and Tectonic compile-log validator (header, EOF, exact page count, log integrity)."""
    errs: list[str] = []
    if check_pdf_structure:
        if len(pdf_bytes) <= 1024:
            errs.append(f"paper/{slug}.pdf too small ({len(pdf_bytes)} bytes)")
        pages_count, page_objs, perr = extract_pdf_page_count(pdf_bytes)
        if perr:
            errs.append(perr)
        elif pages_count != expected_pages or page_objs != expected_pages:
            errs.append(
                f"paper/{slug}.pdf page count mismatch: /Count={pages_count}, /Page objs={page_objs}, expected {expected_pages}"
            )

    if check_log_structure:
        errs.extend(gc.check_tex_pdf_log(log_text, label=f"paper/{slug}.log"))
        if INJECTED_DIAG_RE.search(log_text):
            errs.append(f"paper/{slug}.log contains forbidden error/sorry diagnostic line")
        nonempty = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
        if len(nonempty) < 10:
            errs.append(f"paper/{slug}.log appears truncated ({len(nonempty)} non-empty lines)")
        else:
            tail_joined = " ".join(nonempty[-2:])
            m_out = re.search(
                rf"Output written on {re.escape(slug)}\.xdv \((\d+) pages,\s*(\d+)\s*bytes\)\.",
                tail_joined,
            )
            if not m_out:
                errs.append(f"paper/{slug}.log missing final Output written trailer: {tail_joined[-120:]!r}")
            else:
                log_pages = int(m_out.group(1))
                if log_pages != expected_pages:
                    errs.append(f"paper/{slug}.log page count {log_pages} != expected {expected_pages}")
        seen_pkg: set[str] = set()
        prev_line = ""
        for lineno, ln in enumerate(log_text.splitlines(), 1):
            cur = ln.strip()
            if ln.startswith("Package: "):
                if cur in seen_pkg:
                    errs.append(f"paper/{slug}.log:{lineno}: duplicate Package header {cur[:60]!r}")
                seen_pkg.add(cur)
            if ln.startswith(("Package: ", "File: ")) and cur == prev_line:
                errs.append(f"paper/{slug}.log:{lineno}: consecutive duplicate Package/File header {cur[:60]!r}")
            prev_line = cur
    return errs


def validate_citation_cff(cff_text: str) -> list[str]:
    """Strict duplicate-key and pinned-metadata check on CITATION.cff."""
    errs: list[str] = []
    top_seen: dict[str, str] = {}
    for lineno, raw in enumerate(cff_text.splitlines(), 1):
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        if not raw[0].isspace():
            m = re.match(r"^([A-Za-z0-9_-]+):\s*(.*)$", raw)
            if not m:
                errs.append(f"CITATION.cff:{lineno}: malformed top-level YAML line")
                continue
            k, v = m.group(1), m.group(2).strip()
            if k in top_seen:
                errs.append(f"CITATION.cff:{lineno}: duplicate top-level key {k!r}")
            top_seen[k] = v
    pinned_top = {
        "cff-version": "1.2.0",
        "version": f'"{VERSION}"',
        "type": "dataset",
        "license": "CC-BY-4.0",
    }
    for k, exp in pinned_top.items():
        if top_seen.get(k) != exp:
            errs.append(f"CITATION.cff: {k}={top_seen.get(k)!r} != expected {exp!r}")
    if f"GCY bundle {SLUG}" not in cff_text:
        errs.append(f"CITATION.cff missing pinned bundle note for {SLUG}")
    if len(re.findall(r"^\s+type:\s+report$", cff_text, re.M)) != 1:
        errs.append("CITATION.cff must contain exactly one preferred-citation type: report")
    if len(re.findall(r"^\s+year:\s+2026$", cff_text, re.M)) != 1:
        errs.append("CITATION.cff must contain exactly one preferred-citation year: 2026")
    return errs


def validate_iso_timestamps(texts: dict[str, str]) -> list[str]:
    """Validate every ISO-8601 UTC timestamp across bundle text files represents a real calendar instant."""
    errs: list[str] = []
    for rel, txt in sorted(texts.items()):
        for m in ISO_TS_RE.finditer(txt):
            ts = m.group(0)
            try:
                datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
            except ValueError as exc:
                errs.append(f"{rel}: invalid ISO timestamp {ts!r} ({exc})")
    return errs


def validate_supplementary_outputs(root: str | Path) -> list[str]:
    """Strict grammar, line-count, duplicate-line, and numeric consistency checks on scripts/supplementary/*-OUTPUT.txt."""
    base = Path(root) / "scripts" / "supplementary"
    errs: list[str] = []

    def _read_lines(name: str, expected_count: int) -> list[str] | None:
        fp = base / name
        if not fp.is_file():
            errs.append(f"missing supplementary output {name}")
            return None
        txt = fp.read_text(encoding="utf-8")
        if INJECTED_DIAG_RE.search(txt):
            errs.append(f"{name}: forbidden error/sorry diagnostic line")
        lines = txt.splitlines()
        if len(lines) != expected_count:
            errs.append(f"{name}: expected {expected_count} lines, got {len(lines)}")
            return None
        return lines

    # 1. r1_param_checks-OUTPUT.txt
    l1 = _read_lines("r1_param_checks-OUTPUT.txt", 12)
    if l1 is not None:
        if l1[0] != "(a) n in [2,2e5] violating ceil(log2 n(n+1)) <= 3log2 n - 1: [2, 3] count 2":
            errs.append("r1_param_checks-OUTPUT.txt: line 1 mismatch")
        if l1[1] != "(b) violations of 2+4log2(n+1) >= 2ceil(log2 n(n+1)): 0":
            errs.append("r1_param_checks-OUTPUT.txt: line 2 mismatch")
        if l1[11] != "(e) d=1 conflict pairs found among (constant, linear) pairs: 0":
            errs.append("r1_param_checks-OUTPUT.txt: line 12 mismatch")
        exp_fp = [(2, "5/8"), (3, "5/9"), (5, "9/25"), (7, "13/49"), (11, "21/121")]
        for idx, (pv, frac_s) in enumerate(exp_fp, 6):
            if f"(d) p={pv} f_p={frac_s} " not in l1[idx]:
                errs.append(f"r1_param_checks-OUTPUT.txt: line {idx+1} expected p={pv} f_p={frac_s}")

    # 2. php_rank_check-OUTPUT.txt & php_rank_check_rref-OUTPUT.txt
    l2 = _read_lines("php_rank_check-OUTPUT.txt", 16)
    if l2 is not None:
        if "m=5 n=4 d=3: vars=20 monomials=1351 design-space dim=95 (200 sampled) rank histogram={15: 200}" not in l2[9]:
            errs.append("php_rank_check-OUTPUT.txt: line 10 cell mismatch")
    l3 = _read_lines("php_rank_check_rref-OUTPUT.txt", 11)
    if l3 is not None:
        if "m=5 n=4 d=3: vars=20 monomials=1351 design-space dim=95 (200 sampled) rank histogram={15: 200}" not in l3[5]:
            errs.append("php_rank_check_rref-OUTPUT.txt: line 6 cell mismatch")

    # 3. second_read_params-OUTPUT.txt
    l4 = _read_lines("second_read_params-OUTPUT.txt", 32)
    if l4 is not None:
        if l4[1] != "Cor.1 failures (p<120, S up to 2^197): [] count 0":
            errs.append("second_read_params-OUTPUT.txt: line 2 mismatch")
        if l4[5] != "rank-1-only at F2 smallest failing S = 2^t, t = 3":
            errs.append("second_read_params-OUTPUT.txt: line 6 mismatch")
        ps12 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
        for offset, thresh in ((7, 11), (20, 17)):
            seen_p: set[int] = set()
            for j, pv in enumerate(ps12):
                ln = l4[offset + j]
                m = re.match(r"^\s+p = (\d+) 1/f = [0-9.]+ refuted for all tested \(r,n\)\? (True|False)$", ln)
                if not m or int(m.group(1)) != pv or (m.group(2) == "True") != (pv >= thresh):
                    errs.append(f"second_read_params-OUTPUT.txt: line {offset+j+1} mismatch")
                if pv in seen_p:
                    errs.append(f"second_read_params-OUTPUT.txt: duplicate prime p={pv}")
                seen_p.add(pv)

    # 4. second_read_rank1_hunt-OUTPUT.txt
    l5 = _read_lines("second_read_rank1_hunt-OUTPUT.txt", 4)
    if l5 is not None:
        if l5[1] != "tried 11 with designs 2 rank-1 hits 2":
            errs.append("second_read_rank1_hunt-OUTPUT.txt: line 2 summary mismatch")
        for idx, exp_nd in ((2, 81), (3, 9)):
            pos = l5[idx].find(" {'name':")
            if pos < 0:
                errs.append(f"second_read_rank1_hunt-OUTPUT.txt: line {idx+1} missing dict")
                continue
            try:
                rec = ast.literal_eval(l5[idx][pos + 1 :])
            except Exception as exc:
                errs.append(f"second_read_rank1_hunt-OUTPUT.txt: line {idx+1} parse error: {exc}")
                continue
            if rec.get("ndesigns") != exp_nd or sum(rec.get("hist", {}).values()) != exp_nd or rec.get("minrank") != 1:
                errs.append(f"second_read_rank1_hunt-OUTPUT.txt: line {idx+1} count/rank mismatch")

    # 5. second_read_rank_attack-OUTPUT.txt & EXTRA
    l6 = _read_lines("second_read_rank_attack-OUTPUT.txt", 31)
    if l6 is not None:
        ok_cnt = 0
        for idx in range(1, 29):
            try:
                rec = ast.literal_eval(l6[idx])
            except Exception as exc:
                errs.append(f"second_read_rank_attack-OUTPUT.txt: line {idx+1} parse error: {exc}")
                continue
            if rec.get("status") == "ok":
                ok_cnt += 1
                nd = rec.get("ndesigns")
                hist = rec.get("hist", {})
                if sum(hist.values()) != nd:
                    errs.append(f"second_read_rank_attack-OUTPUT.txt: line {idx+1} hist sum != ndesigns")
                if rec.get("mode") == "all" and nd != rec["p"] ** rec["dim"]:
                    errs.append(f"second_read_rank_attack-OUTPUT.txt: line {idx+1} ndesigns != p**dim")
        if ok_cnt != 18 or l6[29] != "SUMMARY: systems with designs: 18 | lemma violations (fit-hypothesis cases, d>=2): 0 | exact survival mismatches: 0":
            errs.append("second_read_rank_attack-OUTPUT.txt: summary count mismatch")

    l7 = _read_lines("second_read_rank_attack-EXTRA-OUTPUT.txt", 13)
    if l7 is not None:
        ok_cnt = 0
        for idx in range(1, 12):
            try:
                rec = ast.literal_eval(l7[idx])
            except Exception as exc:
                errs.append(f"second_read_rank_attack-EXTRA-OUTPUT.txt: line {idx+1} parse error: {exc}")
                continue
            if rec.get("status") == "ok":
                ok_cnt += 1
                if sum(rec.get("hist", {}).values()) != rec.get("ndesigns"):
                    errs.append(f"second_read_rank_attack-EXTRA-OUTPUT.txt: line {idx+1} hist sum != ndesigns")
        if ok_cnt != 8 or not l7[12].startswith("EXTRA SUMMARY: with designs 8 |"):
            errs.append("second_read_rank_attack-EXTRA-OUTPUT.txt: summary count mismatch")

    return errs


# ------------------------------------------------------------------ linear algebra mod p
def rank_mod(rows, p):
    A = [[x % p for x in r] for r in rows]
    if not A:
        return 0
    rk, ncol = 0, len(A[0])
    for c in range(ncol):
        piv = next((r for r in range(rk, len(A)) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p - 2, p)
        A[rk] = [x * inv % p for x in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[rk])]
        rk += 1
    return rk


def solve_affine(rows, rhs, ncol, p):
    """Solutions of rows * w = rhs mod p: (particular, basis) or None if inconsistent."""
    A = [[x % p for x in r] + [b % p] for r, b in zip(rows, rhs)]
    pivots, rk = [], 0
    for c in range(ncol):
        piv = next((r for r in range(rk, len(A)) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p - 2, p)
        A[rk] = [x * inv % p for x in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[rk])]
        pivots.append(c)
        rk += 1
    for r in range(rk, len(A)):
        if A[r][ncol]:
            return None
    free = [c for c in range(ncol) if c not in pivots]
    part = [0] * ncol
    for i, c in enumerate(pivots):
        part[c] = A[i][ncol]
    basis = []
    for fcol in free:
        v = [0] * ncol
        v[fcol] = 1
        for i, c in enumerate(pivots):
            v[c] = (-A[i][fcol]) % p
        basis.append(v)
    return part, basis


# ------------------------------------------------------------------ polynomials as {exponent tuple: coeff}
def monos(n, d):
    out = [e for e in itertools.product(range(d + 1), repeat=n) if sum(e) <= d]
    out.sort(key=lambda e: (sum(e), e))
    return out


def padd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def pmul(f, g, p=None):
    r = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = padd(m1, m2)
            r[m] = r.get(m, 0) + c1 * c2
            if p is not None:
                r[m] %= p
    return {m: c for m, c in r.items() if c}


def deg(f):
    return max((sum(m) for m in f), default=-1)


def ev(f, x, p):
    return sum(c * math.prod(xi ** ei for xi, ei in zip(x, m)) for m, c in f.items()) % p


def booleans(n, p):
    out = []
    for i in range(n):
        e2 = tuple(2 if j == i else 0 for j in range(n))
        e1 = tuple(1 if j == i else 0 for j in range(n))
        out.append({e2: 1, e1: p - 1})
    return out


def design_space(axioms, n, d, p):
    M = monos(n, d)
    idx = {m: i for i, m in enumerate(M)}
    rows, rhs = [], []
    z = tuple([0] * n)
    r0 = [0] * len(M)
    r0[idx[z]] = 1
    rows.append(r0)
    rhs.append(1)
    for f in axioms:
        df = deg(f)
        if df > d:
            continue
        for g in M:
            if sum(g) + df <= d:
                r = [0] * len(M)
                for m, c in f.items():
                    r[idx[padd(m, g)]] = (r[idx[padd(m, g)]] + c) % p
                rows.append(r)
                rhs.append(0)
    return M, idx, rows, rhs, solve_affine(rows, rhs, len(M), p)


def is_design(w, rows, rhs, p):
    return all(sum(a * b for a, b in zip(r, w)) % p == b0 % p for r, b0 in zip(rows, rhs))


def omega(w, idx, f, p):
    return sum(c * w[idx[m]] for m, c in f.items()) % p


def defect_matrix(w, idx, n, d, p):
    cols = [m for m in idx if 1 <= sum(m) <= d - 1 and max(m) <= 1]
    a = [w[idx[tuple(1 if j == i else 0 for j in range(n))]] for i in range(n)]
    B = []
    for i in range(n):
        ei = tuple(1 if j == i else 0 for j in range(n))
        B.append([(w[idx[padd(ei, m)]] - a[i] * w[idx[m]]) % p for m in cols])
    return a, cols, B


def survival_from_definition(w, idx, n, cols, p):
    """Pr_{u,v}[(g,h) not a conflict pair], expanding g*h; also checks the two-query identity (Lemma 4.2)."""
    zero, tot, lemma42_ok = 0, 0, True
    xs = [tuple(1 if j == i else 0 for j in range(n)) for i in range(n)]
    for u in itertools.product(range(p), repeat=n):
        g = {}
        for ui, x in zip(u, xs):
            if ui:
                g[x] = ui
        wg = omega(w, idx, g, p)
        for v in itertools.product(range(p), repeat=len(cols)):
            h = {m: vi for m, vi in zip(cols, v) if vi}
            gh = pmul(g, h, p)
            conflict = (omega(w, idx, gh, p) - wg * omega(w, idx, h, p)) % p != 0
            qa = dict(gh)
            for m, c in h.items():
                qa[m] = (qa.get(m, 0) - wg * c) % p
            b = omega(w, idx, qa, p)
            if (b != 0) != conflict:
                lemma42_ok = False
            zero += not conflict
            tot += 1
    return Q(zero, tot), lemma42_ok


def formula(p, R):
    return Q(1, p) + (1 - Q(1, p)) * Q(1, p ** R)


def nonzero_rect_formula(p: int, nr: int, nc: int, r: int) -> Q:
    return 1 - Q((p ** nr - p ** (nr - r)) * (p ** nc - p ** (nc - 1)), (p ** nr - 1) * (p ** nc - 1))


def nonzero_square_formula(p: int, r: int) -> Q:
    return Q(p ** (r - 1) - 1, p ** r - 1)


def validate_nonzero_sampling(
    rect_formula=nonzero_rect_formula,
    square_formula=nonzero_square_formula,
    *,
    check_square: bool = True,
    check_rect: bool = True,
) -> tuple[bool, int, str]:
    """Production Stage 1b validator for Lemma 4.1a nonzero-sampling rectangular & local-minor formulas."""
    nz_cnt = 0
    for p in (2, 3, 5):
        for nr, nc in ((2, 2), (2, 3), (3, 2)):
            for r in range(1, min(nr, nc) + 1):
                u_nz = [u for u in itertools.product(range(p), repeat=nr) if any(u)]
                v_nz = [v for v in itertools.product(range(p), repeat=nc) if any(v)]
                obs = Q(sum(sum(u[i] * v[i] for i in range(r)) % p == 0 for u in u_nz for v in v_nz), len(u_nz) * len(v_nz))
                exp = rect_formula(p, nr, nc, r)
                if check_rect and obs != exp:
                    return False, nz_cnt, f"rectangular p={p} {nr}x{nc} r={r}: {obs} != {exp}"
                if check_square and nr == nc == r and obs != square_formula(p, r):
                    return False, nz_cnt, f"square block p={p} r={r} mismatch: {obs} != {square_formula(p, r)}"
                nz_cnt += 1
    for p in (2, 3, 5, 7, 11, 17):
        for r in (1, 2, 3):
            if check_square and rect_formula(p, r, r, r) != square_formula(p, r):
                return False, nz_cnt, f"identity p={p} r={r} failed"
            nz_cnt += 1
    return True, nz_cnt, f"{nz_cnt} exact nonzero-sampling rectangular & local-minor checks"


def validate_odd_prime_witness(
    p: int,
    a: int,
    *,
    check_h2: bool = True,
    check_rank: bool = True,
) -> tuple[bool, str]:
    """Production Stage 3b validator for Lemma 3.3a odd-prime rank-one system/design witness pair (p, a)."""
    if check_h2:
        if not all((x * y - (a + 1) * y + 1) % p for x, y in itertools.product(range(2), repeat=2)):
            return False, f"H(2) failed at p={p}, a={a}"
    if check_rank:
        if (a - (a + 1) + 1) % p != 0 or rank_mod([[a * (1 - a) % p, 0], [0, 0]], p) != 1:
            return False, f"rank-1 witness failed at p={p}, a={a}"
    return True, f"p={p}, a={a} verified"


def h_holds(axioms, n, d, p):
    low = [f for f in axioms if deg(f) <= d]
    return not any(all(ev(f, x, p) == 0 for f in low) for x in itertools.product((0, 1), repeat=n))


# ------------------------------------------------------------------ systems
def clause_poly(lits, n):
    """clause (OR of literals) fails iff product of 'literal false' indicators is 1: x for -x, (1-x) for +x."""
    f = {tuple([0] * n): 1}
    for v, pos in lits:
        e = tuple(1 if j == v else 0 for j in range(n))
        lit = {tuple([0] * n): 1, e: -1} if pos else {e: 1}
        f = pmul(f, lit)
    return f


def modp(f, p):
    g = {m: c % p for m, c in f.items()}
    return {m: c for m, c in g.items() if c}


def random_unsat_2cnf(n, seed):
    rnd = random.Random(seed)
    while True:
        cls = []
        while True:
            a, b = rnd.sample(range(n), 2)
            cls.append(((a, rnd.random() < 0.5), (b, rnd.random() < 0.5)))
            sat = any(all(any((x[v] == 1) == pos for v, pos in c) for c in cls) for x in itertools.product((0, 1), repeat=n))
            if not sat:
                return cls


def php(m, k):
    """not-PHP^m_k: pigeons i < m, holes j < k, var index i*k + j."""
    n = m * k
    ax = []
    for i in range(m):
        ax.append([(i * k + j, True) for j in range(k)])
    for j in range(k):
        for i1 in range(m):
            for i2 in range(i1 + 1, m):
                ax.append([(i1 * k + j, False), (i2 * k + j, False)])
    return n, ax


def k5_matching(p):
    """perfect matching of K5 (odd vertex count, no 0/1 solution): sum_{e at v} x_e - 1 = 0, x_e x_f = 0."""
    E = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    n = len(E)
    unit = lambda i: tuple(1 if j == i else 0 for j in range(n))
    ax = booleans(n, p)
    for v in range(5):
        inc = [i for i, e in enumerate(E) if v in e]
        f = {tuple([0] * n): p - 1}
        for i in inc:
            f[unit(i)] = 1
        ax.append(f)
        for x in range(len(inc)):
            for y in range(x + 1, len(inc)):
                ax.append({padd(unit(inc[x]), unit(inc[y])): 1})
    return n, ax


def system(n, clauses, p):
    return booleans(n, p) + [modp(clause_poly(c, n), p) for c in clauses]


# ------------------------------------------------------------------ stages
def stage0():
    pth = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(pth):
        return fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
    raw = Path(pth).read_bytes()
    ok, msg = verify_sha256sums_manifest(ROOT, raw, EXPECTED_BUNDLE_FILES, check_digests=True)
    if not ok:
        return fail("Stage 0 Integrity", msg)
    print(f"  [Stage 0 Integrity] PASS: {msg}")
    return True


def lemma41_check(p, B):
    R = rank_mod(B, p)
    nr, nc = len(B), len(B[0])
    z = t = 0
    for u in itertools.product(range(p), repeat=nr):
        uB = [sum(u[i] * B[i][j] for i in range(nr)) % p for j in range(nc)]
        for v in itertools.product(range(p), repeat=nc):
            z += sum(a * b for a, b in zip(uB, v)) % p == 0
            t += 1
    return Q(z, t), formula(p, R), R


def stage1():
    rnd = random.Random(41)
    n = 0
    for p in (2, 3, 5):
        for _ in range(40 if p < 5 else 12):
            nr, nc = rnd.randint(1, 3), rnd.randint(1, 3)
            B = [[rnd.randrange(p) if rnd.random() < 0.7 else 0 for _ in range(nc)] for _ in range(nr)]
            got, want, R = lemma41_check(p, B)
            if got != want:
                return fail("Stage 1 Lemma 4.1", f"p={p} B={B}: enumeration {got} != formula {want}")
            n += 1
    print(f"  [Stage 1 Lemma 4.1] PASS: {n} random matrices over F_2, F_3, F_5: Pr[u^T B v = 0] = 1/p + (1-1/p) p^-rank exactly")
    ok_nz, nz_cnt, nz_msg = validate_nonzero_sampling()
    if not ok_nz:
        return fail("Stage 1b Lemma 4.1a", nz_msg)
    print(f"  [Stage 1b Lemma 4.1a] PASS: {nz_msg}")
    return True


def check_system(name, axioms, n, d, p, rnd, max_enum=729, n_surv=2, surv_cap=20000):
    M, idx, rows, rhs, sol = design_space(axioms, n, d, p)
    rec = dict(name=name, p=p, d=d, n=n, H=h_holds(axioms, n, d, p))
    if sol is None:
        rec["status"] = "no design"
        return rec, None
    part, basis = sol
    dim = len(basis)
    if p ** dim <= max_enum:
        coefs = list(itertools.product(range(p), repeat=dim))
        mode = "exhaustive"
    else:
        coefs = [tuple(rnd.randrange(p) for _ in range(dim)) for _ in range(60)]
        mode = "sampled"
    ranks, nsurv, err = [], 0, None
    for c in coefs:
        w = [(x + sum(ci * b[k] for ci, b in zip(c, basis))) % p for k, x in enumerate(part)]
        if not is_design(w, rows, rhs, p):
            return rec, "solver produced a non-design"
        a, cols, B = defect_matrix(w, idx, n, d, p)
        R = rank_mod(B, p) if cols else 0
        ranks.append(R)
        if rec["H"]:
            if R < 1:
                err = f"{name} p={p} d={d}: rank 0 under H(d)"
            if all(x in (0, 1) for x in a) and R < 2:
                err = f"{name} p={p} d={d}: Boolean a with rank {R} < 2 under H(d)"
        if nsurv < n_surv and cols and p ** (n + len(cols)) <= surv_cap:
            s, ok42 = survival_from_definition(w, idx, n, cols, p)
            nsurv += 1
            if s != formula(p, R):
                err = f"{name} p={p}: survival {s} != formula {formula(p, R)}"
            if not ok42:
                err = f"{name} p={p}: two-query identity failed"
    rec.update(status="ok", dim=dim, mode=mode, ndesigns=len(coefs), minrank=min(ranks), nsurv=nsurv)
    return rec, err


def stage2():
    rnd = random.Random(7)
    systems = []
    for n, seed in ((4, 3), (5, 8), (4, 11)):
        cls = random_unsat_2cnf(n, seed)
        systems.append((f"rand-2CNF n={n} seed={seed}", n, cls))
    n, cls = php(3, 2)
    systems.append(("PHP^3_2", n, cls))
    systems.append(("K5 perfect matching", 10, "K5"))
    ok_sys, exh_sys, samp_sys, nd_tot, surv_tot = 0, 0, 0, 0, 0
    summary, checked_cases = [], []
    for name, n, cls in systems:
        for p in (2, 3):
            for d in (2, 3):
                if n > 6 and d == 3:
                    continue
                axs = k5_matching(p)[1] if cls == "K5" else system(n, cls, p)
                rec, err = check_system(name, axs, n, d, p, rnd)
                if err:
                    return fail("Stage 2 Rank floor", err), []
                if not rec["H"]:
                    return fail("Stage 2 Rank floor", f"{name}: H(d) unexpectedly fails"), []
                if rec["status"] == "ok":
                    ok_sys += 1
                    if rec["mode"] == "exhaustive":
                        exh_sys += 1
                        mode_tag = "exhaustive"
                    else:
                        samp_sys += 1
                        mode_tag = f"sampled 60 of {p}^{rec['dim']}"
                    nd_tot += rec["ndesigns"]
                    surv_tot += rec["nsurv"]
                    cid = f"{name}/F{p}/d{d}"
                    checked_cases.append(cid)
                    summary.append(f"{cid}: {rec['ndesigns']} designs ({mode_tag}), min rank {rec['minrank']}")
    case_errs = gc.check_receipt_set(checked_cases, EXPECTED_STAGE2_CASES, label="Stage 2 design cases")
    if case_errs or ok_sys != 11 or exh_sys != 9 or samp_sys != 2 or nd_tot != 176 or surv_tot != 10:
        return fail(
            "Stage 2 Rank floor",
            f"exact case/count mismatch: ok_sys={ok_sys}, exh={exh_sys}, samp={samp_sys}, nd={nd_tot}, surv={surv_tot}, errs={case_errs}",
        ), []
    print(
        f"  [Stage 2 Rank floor] PASS: exact {ok_sys}/11 cases ({exh_sys} exhaustive, {samp_sys} sampled at 60 tuples each; "
        f"{nd_tot} designs total), 0 violations of Lemma 3.2; {surv_tot} exact survival enumerations equal the Lemma 4.1 formula; two-query identity holds"
    )
    for s in summary:
        print("      " + s)
    return True, checked_cases


def example33():
    p, n, d = 3, 2, 2
    f = {(0, 0): 1, (0, 1): 1, (1, 1): 2}
    ax = booleans(n, p) + [f]
    M, idx, rows, rhs, sol = design_space(ax, n, d, p)
    part, basis = sol
    res = []
    for c in itertools.product(range(p), repeat=len(basis)):
        w = [(x + sum(ci * b[k] for ci, b in zip(c, basis))) % p for k, x in enumerate(part)]
        a, cols, B = defect_matrix(w, idx, n, d, p)
        R = rank_mod(B, p)
        s, ok = survival_from_definition(w, idx, n, cols, p)
        cx, cy = cols.index((1, 0)), cols.index((0, 1))
        B_xy = [[B[0][cx], B[0][cy]], [B[1][cx], B[1][cy]]]
        res.append((tuple(a), R, s, ok, w[idx[(1, 1)]], B_xy, omega(w, idx, f, p)))
    return h_holds(ax, n, d, p), res


def stage3():
    H, res = example33()
    r1 = [x for x in res if x[1] == 1]
    ok = (
        H
        and len(res) == 9
        and len(r1) == 3
        and all(any(v not in (0, 1) for v in x[0]) for x in r1)
        and all(x[1] == 2 for x in res if all(v in (0, 1) for v in x[0]))
        and all(x[3] for x in res)
    )
    d21 = [x for x in res if x[0] == (2, 1)]
    d22 = [x for x in res if x[0] == (2, 2)]
    if not ok or not d21 or d21[0][1] != 1 or d21[0][2] != Q(5, 9) or d21[0][4] != 2:
        return fail("Stage 3 Example 3.3", "design count, rank-1 count or survival 5/9 not reproduced at (2,1)")
    # P92-R15-02 explicit F3 (2,2) rank-1 counterexample to unqualified design-specific headline:
    # omega(x)=omega(y)=2, omega(xy)=0, omega(1+y+2xy)=0, B=[[1,2],[2,1]], rank=1, survival=5/9 > 11/27
    if (
        not d22
        or d22[0][1] != 1
        or d22[0][2] != Q(5, 9)
        or d22[0][2] <= formula(3, 2)
        or d22[0][4] != 0
        or d22[0][5] != [[1, 2], [2, 1]]
        or d22[0][6] != 0
        or ((d22[0][4] - 2 * 2) % 3) != 2
    ):
        return fail("Stage 3 Example 3.3 (2,2)", "F3 (2,2) rank-1 counterexample B=[[1,2],[2,1]] survival 5/9 > 11/27 not reproduced")
    n, p, d = 3, 2, 2
    cls = [[(i, s[i]) for i in range(3)] for s in itertools.product((True, False), repeat=3)]
    rec, err = check_system("8 width-3 clauses", system(n, cls, p), n, d, p, random.Random(1))
    if rec["H"] or rec["status"] != "ok" or rec["minrank"] != 0:
        return fail("Stage 3 Control", "expected H(2) to fail and a rank-0 design to exist")
    print(
        "  [Stage 3 Example 3.3] PASS: 9 designs, 3 of rank 1 (all non-Boolean a), Boolean designs rank 2 (survival 11/27),"
        " survival 5/9 at (2,1) and (2,2) [B=[[1,2],[2,1]], omega(xy)=0, omega(1+y+2xy)=0, 5/9 > 11/27];"
        " control (8 width-3 clauses, d=2): H(2) fails and a rank-0 design exists"
    )
    odd_w = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        cnt_p = 0
        for a in range(2, p):
            ok_w, diag_w = validate_odd_prime_witness(p, a)
            if not ok_w:
                return fail("Stage 3b Lemma 3.3a", diag_w)
            cnt_p += 1
        if cnt_p != p - 2:
            return fail("Stage 3b Lemma 3.3a", f"wrong witness count {cnt_p} at p={p}")
        odd_w += cnt_p
    print(
        f"  [Stage 3b Lemma 3.3a] PASS: {odd_w} explicit rank-1 system/design witness pairs verified across odd primes p in {{3,5,7,11,13,17,19}}"
    )
    return True


def log2_lo(S, bits=64):
    """rigorous lower bound on log2 S: floor(64 log2 S)/64, exact for powers of 2."""
    return Q((S ** bits).bit_length() - 1, bits)


def kmin(f, S):
    a, b = f.numerator, f.denominator
    K = max(1, int(math.log(S) / math.log(b / a)) - 2) if S > 1 else 1
    while not (a ** K * S < b ** K):
        K += 1
    while K > 1 and a ** (K - 1) * S < b ** (K - 1):
        K -= 1
    return K


def f_of(p, rank1=False):
    if p == 2:
        return Q(3, 4) if rank1 else Q(5, 8)
    return Q(2 * p - 1, p * p)


def thmA_ok(p, S, f):
    K = kmin(f, S)
    L = log2_lo(S)
    rhs_lo = p * LN2_LO * (1 + 2 * L) + L
    return 2 * (K - 1) <= rhs_lo


def thmA_fails_rigorously(p, t, f):
    S = 2 ** t
    K = kmin(f, S)
    rhs_hi = p * LN2_HI * (1 + 2 * t) + t
    return 2 * (K - 1) > rhs_hi


def ceil_log2(m):
    return (m - 1).bit_length()


def thresholds(base2_claim, nat_claim):
    ps = primes_below(1000)
    b2 = [p for p in ps if p * p >= 4 * (2 * p - 1)]
    nat_pass = [p for p in ps if p > 2 and Q(p * p, 2 * p - 1) > E2_HI]
    nat_fail = [p for p in ps if p == 2 or Q(p * p, 2 * p - 1) < E2_LO]
    ok = (
        b2 == [p for p in ps if p >= base2_claim]
        and nat_pass == [p for p in ps if p >= nat_claim]
        and nat_fail == [p for p in ps if p < nat_claim]
    )
    return ok


def propC_ok(n_from):
    bad_a = [n for n in range(2, 200001) if 2 ** (ceil_log2(n * (n + 1)) + 1) > n ** 3]
    bad_b = [n for n in range(1, 200001) if 2 ** (2 * ceil_log2(n * (n + 1)) - 2) > (n + 1) ** 4]
    return all(n < n_from for n in bad_a) and not bad_b, bad_a


def stage4(claims):
    t0 = time.time()
    nchk = 0
    for p in primes_below(120):
        f = f_of(p)
        for S in list(range(1, 5000)) + [2 ** t for t in range(13, 197)]:
            nchk += 1
            if not thmA_ok(p, S, f):
                return fail("Stage 4 Arithmetic", f"Theorem A comparison fails at p={p}, S={S}")
    if not (thmA_ok(2, 2, Q(3, 4)) and thmA_ok(2, 4, Q(3, 4)) and thmA_fails_rigorously(2, 3, Q(3, 4))):
        return fail("Stage 4 Arithmetic", "Remark 6.3 (rank-1 fails initially at S = 2^3) not reproduced")
    if not thresholds(claims["problem35_threshold_base2"], claims["problem35_threshold_natural"]):
        return fail("Stage 4 Arithmetic", "Corollary B thresholds not reproduced")
    for p in primes_below(40):
        f = f_of(p)
        allr = all(
            f.numerator ** (r * t // 2 + 1) * 2 ** (r * t) < f.denominator ** (r * t // 2 + 1)
            for r in (1, 2, 3, 5)
            for t in range(4, 300)
        )
        if allr != (p >= claims["problem35_threshold_base2"]):
            return fail("Stage 4 Arithmetic", f"Problem 3.5 instance check disagrees at p={p}")
    ok, bad_a = propC_ok(claims["propC_prime_n_from"])
    if not ok or bad_a != [2, 3]:
        return fail("Stage 4 Arithmetic", f"Proposition C' parameter inequality: exceptions {bad_a[:5]}")
    rnd = random.Random(1)
    p = 3
    for _ in range(100):
        w = [1] + [rnd.randrange(p) for _ in range(2)]
        for c in range(p):
            for g in itertools.product(range(p), repeat=3):
                if sum(a * b for a, b in zip([c * x % p for x in g], w)) % p != c * sum(a * b for a, b in zip(g, w)) % p:
                    return fail("Stage 4 Arithmetic", "conflict pair at d = 1")
    slope_errs = verify_p2_slope_bounds(claims["slope_tree_p2"], claims["slope_allowed_p2"], claims["slope_rank1_p2"])
    if slope_errs:
        return fail("Stage 4 Arithmetic", "; ".join(slope_errs))
    print(
        f"  [Stage 4 Arithmetic] PASS: Theorem A comparison holds in {nchk} exact cases (primes < 120, S <= 4999, S = 2^t, t <= 196);"
        f" rank-1 constant fails initially at S = 2^3; thresholds p >= {claims['problem35_threshold_base2']} (base 2),"
        f" p >= {claims['problem35_threshold_natural']} (natural log); Prop C' inequalities for 4 <= n <= 200000 (exceptions n = 2, 3);"
        f" d <= 1 has no conflict pairs; rigorous outward slopes <= {claims['slope_tree_p2']} < {claims['slope_allowed_p2']} <= ({time.time()-t0:.0f}s)"
    )
    return True


LOCAL_MARKERS = tuple(x.replace("|", "") for x in ("d|:\\", "c|:\\users", "/ho|me/", "/m|nt/", "/us|ers/", "/t|mp/"))
BANNED = tuple(x.replace("|", "") for x in (" sol|ved", " nov|el", "break|through", "uni|versal", "fi|rst "))
ALLOWED_QUOTES = ()


def stage5(claims, checked_cases):
    root_p = Path(ROOT)
    tex_rel = f"paper/{SLUG}.tex"
    log_rel = f"paper/{SLUG}.log"
    pdf_rel = f"paper/{SLUG}.pdf"
    texts = {
        "MANUSCRIPT.md": (root_p / "MANUSCRIPT.md").read_text(encoding="utf-8"),
        "README.md": (root_p / "README.md").read_text(encoding="utf-8"),
        "REPORT.md": (root_p / "REPORT.md").read_text(encoding="utf-8"),
        "NOTICE.md": (root_p / "NOTICE.md").read_text(encoding="utf-8"),
        "REVIEW-ALLOWLIST.md": (root_p / "REVIEW-ALLOWLIST.md").read_text(encoding="utf-8"),
        "FINDINGS-CLOSURE.md": (root_p / "FINDINGS-CLOSURE.md").read_text(encoding="utf-8"),
        "CITATION.cff": (root_p / "CITATION.cff").read_text(encoding="utf-8"),
        "claims.json": (root_p / "claims.json").read_text(encoding="utf-8"),
        tex_rel: (root_p / tex_rel).read_text(encoding="utf-8"),
    }
    if texts["REPORT.md"] != texts["MANUSCRIPT.md"]:
        return fail("Stage 5 Parity", "REPORT.md differs from MANUSCRIPT.md")

    # Strict duplicate-key JSON parse + closed schema check on claims.json
    try:
        manifest = gr.load_strict_json(root_p / "claims.json", label="claims.json")
    except Exception as exc:
        return fail("Stage 5 Schema", f"claims.json strict JSON parse failed: {exc}")
    schema_errs = validate_claims_manifest_schema(manifest)
    if schema_errs:
        return fail("Stage 5 Schema", "; ".join(schema_errs[:6]))

    # Strict CITATION.cff metadata & duplicate check
    cff_errs = validate_citation_cff(texts["CITATION.cff"])
    if cff_errs:
        return fail("Stage 5 CITATION", "; ".join(cff_errs[:6]))

    # PDF structure, page count, and Tectonic log strict checks
    if not (root_p / pdf_rel).is_file() or not (root_p / log_rel).is_file():
        return fail("Stage 5 Paper", f"missing {pdf_rel} or {log_rel}")
    pdf_bytes = (root_p / pdf_rel).read_bytes()
    log_text = (root_p / log_rel).read_text(encoding="utf-8", errors="replace")
    pdf_log_errs = validate_pdf_and_tex_log(pdf_bytes, log_text, expected_pages=EXPECTED_PDF_PAGES, slug=SLUG)
    if pdf_log_errs:
        return fail("Stage 5 Paper", "; ".join(pdf_log_errs[:6]))

    # Strict supplementary outputs grammar & numeric integrity
    supp_errs = validate_supplementary_outputs(root_p)
    if supp_errs:
        return fail("Stage 5 Supplementary", "; ".join(supp_errs[:6]))

    tex_logs = {log_rel: log_text}
    rep = gc.verify_claims(
        manifest,
        texts,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    if not rep.ok:
        return fail("Stage 5 Parity", "gcy_claims errors: " + "; ".join(rep.errors[:6]))

    # Author & slug parity
    cff_names = re.findall(r"^\s*-\s*name:\s*\"([^\"]+)\"", texts["CITATION.cff"], re.M)
    if cff_names != ["Sonny", "Sonny"]:
        return fail("Stage 5 Parity", f"CITATION.cff authors mismatch: {cff_names}")
    for need in (SLUG, "2301.10617", "2609.35927", "(2p-1)/p^2"):
        if need not in texts["MANUSCRIPT.md"] or need not in texts["README.md"] or need not in texts[tex_rel]:
            return fail("Stage 5 Parity", f"'{need}' missing from MANUSCRIPT.md, README.md, or .tex")
    for req_n in (SLUG, "CC-BY-4.0", "Jan Krajíček", "arXiv:2301.10617v3", "arXiv:2609.35927v2", "TomzxCode/p-np"):
        if req_n not in texts["NOTICE.md"]:
            return fail("Stage 5 Parity", f"NOTICE.md missing required entry: {req_n}")
    for req_fc in (
        SLUG,
        "P92-01", "P92-02", "P92-03", "P92-04", "P92-05", "P92-06",
        "P92-R3-01", "P92-R3-02", "P92-R3-03", "P92-R3-04", "P92-R3-05",
        "P92-R3-06", "P92-R3-07", "P92-R3-08", "P92-R3-09",
        "P92-R12-01", "P92-R12-02", "P92-R12-03", "P92-R12-04",
        "P92-R12-05", "P92-R12-06", "P92-R12-07", "P92-R12-08",
        "P92-R14-01", "P92-R14-02", "P92-R14-03", "P92-R14-04", "P92-R14-05", "P92-R14-06", "B13-R9",
        "P92-R15-01", "P92-R15-02", "P92-R15-03", "P92-R15-04", "P92-R15-05", "P92-R15-06", "B13-R10",
        "P92-R16-01", "P92-R16-02", "P92-R16-03", "B13-R11",
        "P92-R17-01", "P92-R17-02", "P92-R17-03", "P92-R17-04", "B13-R12",
        "P92-R17-B12-5", "B13-R12-5",
        "P92-R18-01", "B13-R13",
        "DEFERRED: post-MJOLNIR research queue",
    ):
        if req_fc not in texts["FINDINGS-CLOSURE.md"]:
            return fail("Stage 5 Parity", f"FINDINGS-CLOSURE.md missing required entry: {req_fc}")

    # Hygiene, ISO timestamp validation, & AST=0 check across all text/script/tex files
    py_sources = {}
    all_texts = dict(texts)
    all_texts[log_rel] = log_text
    for dp, dns, fs in os.walk(ROOT, followlinks=False):
        dns.sort()
        for d in dns:
            dp_sub = os.path.join(dp, d)
            rel_d = os.path.relpath(dp_sub, ROOT).replace(os.sep, "/")
            if d == "__pycache__":
                return fail("Stage 5 Hygiene", f"forbidden cache directory {rel_d}")
            st_d = os.lstat(dp_sub)
            if os.path.islink(dp_sub) or stat.S_ISLNK(st_d.st_mode):
                return fail("Stage 5 Hygiene", f"forbidden symlink directory {rel_d}")
            if not stat.S_ISDIR(st_d.st_mode):
                return fail("Stage 5 Hygiene", f"forbidden non-directory entry {rel_d}")
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, ROOT).replace(os.sep, "/")
            st_f = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st_f.st_mode):
                return fail("Stage 5 Hygiene", f"forbidden symlink file {rel}")
            if not stat.S_ISREG(st_f.st_mode):
                return fail("Stage 5 Hygiene", f"forbidden non-regular file {rel}")
            if "__pycache__" in dp or f.endswith((".pyc", ".pyo")):
                return fail("Stage 5 Hygiene", f"forbidden cache artifact {rel}")
            if f.endswith(".py"):
                py_sources[rel] = open(fp, encoding="utf-8").read()
            if f.endswith((".md", ".py", ".cff", ".txt", ".json", ".tex")):
                t = open(fp, encoding="utf-8").read()
                all_texts[rel] = t
                low = t.lower()
                for bad in LOCAL_MARKERS:
                    if bad in low:
                        return fail("Stage 5 Parity", f"local path marker '{bad}' in {rel}")
                if f.endswith((".md", ".tex")):
                    for q in ALLOWED_QUOTES:
                        low = low.replace(q, "")
                    for bad in BANNED:
                        if bad in low:
                            return fail("Stage 5 Parity", f"forbidden wording '{bad.strip()}' in {rel}")

    ts_errs = validate_iso_timestamps(all_texts)
    if ts_errs:
        return fail("Stage 5 Timestamps", "; ".join(ts_errs[:6]))

    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        return fail("Stage 5 AST", "; ".join(ast_errs))
    for py_rel, py_src in sorted(py_sources.items()):
        tree = ast.parse(py_src, filename=py_rel)
        has_struct = any(isinstance(node, (ast.Import, ast.ImportFrom, ast.FunctionDef)) for node in tree.body)
        if not has_struct:
            return fail("Stage 5 AST", f"{py_rel}: missing Python imports/definitions (corrupted source)")
    hyg_errs = gc.check_hygiene(
        {k: v for k, v in all_texts.items() if k.endswith((".md", ".tex", ".cff")) or k == "claims.json"}
    )
    if hyg_errs:
        return fail("Stage 5 Hygiene", "; ".join(hyg_errs[:6]))
    print(
        f"  [Stage 5 Parity] PASS: canonical claims ({rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipts),"
        f" closed schemas, PDF ({EXPECTED_PDF_PAGES}p) + .tex/.log + supplementary outputs, AST=0 ({len(py_sources)} .py), hygiene clean"
    )
    return True, texts, manifest


def stage6(claims, texts, manifest, checked_cases):
    ctrl_results: list[tuple[str, bool, str, str]] = []

    def _record(name: str, ok: bool, reason: str, rc_str: str = "in-proc") -> None:
        ctrl_results.append((name, bool(ok), rc_str, reason))

    # P1 a perturbed vector off the design space is rejected as a design
    n, cls = php(3, 2)
    p, d = 3, 2
    M, idx, rows, rhs, sol = design_space(system(n, cls, p), n, d, p)
    p1_ok = False
    if sol is not None:
        w = list(sol[0])
        k = idx[tuple([1, 1] + [0] * (n - 2))]
        w[k] = (w[k] + 1) % p
        p1_ok = not is_design(w, rows, rhs, p)
    _record("P01_perturbed_design", p1_ok, "off-space vector rejected by is_design")

    # P2 survival constant 3/4 claimed for a rank-2 design over F_2 (true value 5/8)
    got, want, R = lemma41_check(2, [[1, 0], [0, 1]])
    _record("P02_f2_rank2_survival", got != Q(3, 4) and R == 2, f"got={got}, want={want}, rank={R}")

    # P3 Problem 3.5 threshold claimed at p >= 7 (base 2)
    _record("P03_thresh_base2_p7", not thresholds(7, claims["problem35_threshold_natural"]), "p>=7 rejected")

    # P4 natural-log threshold claimed at p >= 13
    _record("P04_thresh_nat_p13", not thresholds(claims["problem35_threshold_base2"], 13), "p>=13 rejected")

    # P5 Theorem A comparison claimed for the rank-1 constant 3/4 at p = 2 for all S
    _record("P05_thmA_rank1_f2", any(not thmA_ok(2, 2 ** t, Q(3, 4)) for t in range(1, 12)), "rank-1 constant fails at S=2^3")

    # P6 rank floor applied without H(d): the eight-clause control must show a violation
    cls8 = [[(i, s[i]) for i in range(3)] for s in itertools.product((True, False), repeat=3)]
    M8, idx8, rows8, rhs8, sol8 = design_space(system(3, cls8, 2), 3, 2, 2)
    w8 = sol8[0]
    p6_ok = rank_mod(defect_matrix(w8, idx8, 3, 2, 2)[2], 2) < 2 or any(
        rank_mod(
            defect_matrix([(x + sum(ci * b[k] for ci, b in zip(c, sol8[1]))) % 2 for k, x in enumerate(w8)], idx8, 3, 2, 2)[2],
            2,
        )
        < 2
        for c in itertools.product(range(2), repeat=len(sol8[1]))
    )
    _record("P06_no_Hd_control", p6_ok, "width-3 control exposes rank < 2 design")

    # P7 Proposition C' inequality claimed from n >= 2
    p7_ok, p7_bad = propC_ok(2)
    _record("P07_propC_n2", not p7_ok, f"exceptions={p7_bad}")

    # P8 data/claims.json with f_2 = 3/4 rejected by production validate_data_claims_schema
    bad_f2 = dict(claims, f_2="3/4")
    e_p8 = validate_data_claims_schema(bad_f2)
    _record("P08_bad_f2_schema", bool(e_p8), e_p8[0] if e_p8 else "not rejected")

    # P9 data/claims.json f_p_odd mutated to '(2p+1)/p^2' rejected by production validate_data_claims_schema
    bad_fp = dict(claims, f_p_odd="(2p+1)/p^2")
    e_p9 = validate_data_claims_schema(bad_fp)
    _record("P09_bad_fp_odd_schema", bool(e_p9), e_p9[0] if e_p9 else "not rejected")

    # P10 .tex threshold tamper caught by gcy_claims
    root_p = Path(ROOT)
    tex_rel = f"paper/{SLUG}.tex"
    log_rel = f"paper/{SLUG}.log"
    pdf_rel = f"paper/{SLUG}.pdf"
    tex_logs = {log_rel: (root_p / log_rel).read_text(encoding="utf-8", errors="replace")}
    t_bad_tex = dict(texts)
    t_bad_tex[tex_rel] = texts[tex_rel].replace(r"Let $p \ge 11$ be prime", r"Let $p \ge 7$ be prime", 1)
    rep_tex = gc.verify_claims(
        manifest, t_bad_tex,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    p10_ok = (t_bad_tex[tex_rel] != texts[tex_rel]) and (not rep_tex.ok)
    _record("P10_tex_threshold_tamper", p10_ok, rep_tex.errors[0] if rep_tex.errors else "not rejected")

    # P11 Stage 2 duplicated case count 11 != exact 11 distinct IDs
    duped_cases = checked_cases[:-1] + [checked_cases[0]]
    e_p11 = gc.check_receipt_set(duped_cases, EXPECTED_STAGE2_CASES)
    _record("P11_duped_stage2_receipts", bool(e_p11), e_p11[0] if e_p11 else "not rejected")

    # P12 Automated gcy_claims negative controls
    nc_ok, nc_out = gc.run_negative_controls(
        manifest, texts,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        extra_check=lambda case: gc.verify_claims(
            manifest, case.texts_by_file,
            data_by_file=case.data_by_file,
            actual_receipts=case.actual_receipts,
            tex_logs=tex_logs,
            bundle_root=root_p,
        ),
        require_stage_diag_match=True,
    )
    _record("P12_gcy_claims_neg_controls", nc_ok, f"{len(nc_out)} automated gcy_claims controls")

    # P13 Generated summary block tamper in CITATION.cff caught with GCY-CONF-GENERATED-BLOCK-MISMATCH
    t_bad_gen = dict(texts)
    t_bad_gen["CITATION.cff"] = texts["CITATION.cff"].replace("[CLAIM:P92-RANK-FLOOR] (PROVED)", "[CLAIM:P92-RANK-FLOOR] (OPEN)", 1)
    rep_gen = gc.verify_claims(
        manifest, t_bad_gen,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    ok_gen_diag, gen_diag_msg = gc.verify_control_diagnostic(
        rep_gen.errors,
        expected_stage="S2-COVERAGE",
        expected_diag_id="GCY-CONF-GENERATED-BLOCK-MISMATCH",
        manifest=manifest,
    )
    _record("P13_generated_block_tamper", (t_bad_gen["CITATION.cff"] != texts["CITATION.cff"]) and (not rep_gen.ok) and ok_gen_diag, str(gen_diag_msg))

    # P14 Regex allowlist control rejected under v2.1+
    bad_reg_manifest = json.loads(json.dumps(manifest))
    bad_reg_manifest["non_claim_allowlist"].append({
        "file": "README.md",
        "match": r"^Additional result: [\s\S]+",
        "is_regex": True,
        "occurrences": 1,
        "reason": "Planted regex allowlist control test",
    })
    rep_reg = gc.verify_claims(
        bad_reg_manifest, texts,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    ok_reg_diag, reg_diag_msg = gc.verify_control_diagnostic(
        rep_reg.errors,
        expected_stage="S2-COVERAGE",
        expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST",
        manifest=bad_reg_manifest,
    )
    _record("P14_regex_allowlist", (not rep_reg.ok) and ok_reg_diag, str(reg_diag_msg))

    # P15 Appended negative prose drift rejected by approved_text_digests
    t_bad_app = dict(texts)
    t_bad_app["REPORT.md"] = texts["REPORT.md"] + "\nThe preceding conclusion is false.\n"
    rep_app = gc.verify_claims(
        manifest, t_bad_app,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    ok_app_diag, app_diag_msg = gc.verify_control_diagnostic(
        rep_app.errors,
        expected_stage="S2-COVERAGE",
        expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT",
        manifest=manifest,
    )
    _record("P15_approved_text_drift", (not rep_app.ok) and ok_app_diag, str(app_diag_msg))

    # P16 Tampered REVIEW-ALLOWLIST.md rejected
    t_bad_al = dict(texts)
    t_bad_al["REVIEW-ALLOWLIST.md"] = "# Empty allowlist\n"
    rep_al = gc.verify_claims(
        manifest, t_bad_al,
        data_by_file={"data/claims.json": claims},
        actual_receipts={"stage2_design_cases": checked_cases},
        tex_logs=tex_logs,
        bundle_root=root_p,
    )
    ok_al_diag, al_diag_msg = gc.verify_control_diagnostic(
        rep_al.errors,
        expected_stage="S2-COVERAGE",
        expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT",
        manifest=manifest,
    )
    _record("P16_review_allowlist_tamper", (not rep_al.ok) and ok_al_diag, str(al_diag_msg))

    # P17 Confounded negative-control log rejected by verify_negative_control_log
    bogus_log = "EXIT_CODE=1\nValueError: unrelated crash\n"
    e_p17 = gc.verify_negative_control_log(
        bogus_log, expected_diagnostics=[r"GCY-CONF-APPROVED-TEXT-DRIFT"], expected_rc=1, label="p17.log"
    )
    _record("P17_confounded_neg_log", bool(e_p17), e_p17[0] if e_p17 else "not rejected")

    # P18 (P92-R12-04) Bad witness a=1 passes through production Stage 3b validate_odd_prime_witness + R2 kill test
    kt_p18, msg_p18 = gr.run_kill_test(
        "P18_odd_witness",
        lambda: (lambda ok, d: (False, d) if (not ok and "H(2) failed at p=3, a=1" in d) else (True, d))(
            *validate_odd_prime_witness(3, 1, check_h2=True, check_rank=True)
        ),
        lambda: validate_odd_prime_witness(3, 1, check_h2=False, check_rank=False),
    )
    _record("P18_odd_witness", kt_p18, msg_p18)

    # P19 (P92-R12-03) Wrong nonzero-sampling formula passes through production Stage 1b validate_nonzero_sampling + R2 kill test
    bad_sq = lambda p_v, r_v: Q(p_v ** r_v - 1, p_v ** r_v)
    kt_p19, msg_p19 = gr.run_kill_test(
        "P19_nonzero_formula",
        lambda: (lambda ok, _, d: (False, d) if (not ok and "square block p=2 r=2 mismatch" in d) else (True, d))(
            *validate_nonzero_sampling(square_formula=bad_sq, check_square=True)
        ),
        lambda: (lambda ok, _, d: (ok, d))(*validate_nonzero_sampling(square_formula=bad_sq, check_square=False)),
    )
    _record("P19_nonzero_formula", kt_p19, msg_p19)

    # P20 (P92-R12-01) Real tamper_sha manifest corruption through production verify_sha256sums_manifest + R2 kill test
    kt_p20, diag_p20, msg_p20 = run_tamper_sha_control(ROOT)
    _record("P20_tamper_sha", kt_p20, f"{diag_p20}; {msg_p20}")

    # P21 (P92-R12-05 + B13-R10.3) Exact canonical SHA256SUMS.txt grammar kills all 9 manifest format mutations
    orig_sums_b = (root_p / "SHA256SUMS.txt").read_bytes()
    orig_lines = orig_sums_b.decode("utf-8").splitlines()
    p21_cases = [
        (orig_sums_b + (orig_lines[0] + "\n").encode("utf-8"), "duplicate path"),
        (orig_sums_b.replace(b"  README.md", b"  ./README.md", 1), "non-canonical path"),
        (orig_sums_b.replace(b"  ", b"\t", 1), "non-canonical manifest line grammar"),
        (orig_sums_b.replace(b"  ", b" ", 1), "non-canonical manifest line grammar"),
        ((orig_lines[0][:64].upper() + orig_lines[0][64:] + "\n" + "\n".join(orig_lines[1:]) + "\n").encode("utf-8"), "non-canonical manifest line grammar"),
        (orig_sums_b.replace(b"  ", b" *", 1), "non-canonical manifest line grammar"),
        (orig_sums_b.replace(b"\n", b"\r\n"), "CR/CRLF line endings forbidden"),
        ((orig_lines[0] + " \n" + "\n".join(orig_lines[1:]) + "\n").encode("utf-8"), "non-canonical manifest line grammar"),
        (("\n".join([orig_lines[1], orig_lines[0]] + orig_lines[2:]) + "\n").encode("utf-8"), "not strictly sorted"),
    ]
    p21_ok = True
    p21_reason = f"all {len(p21_cases)} manifest grammar mutations rejected"
    for idx_m, (bad_b, exp_sub) in enumerate(p21_cases, 1):
        ok_m, diag_m = verify_sha256sums_manifest(ROOT, bad_b, EXPECTED_BUNDLE_FILES)
        if ok_m or exp_sub not in diag_m:
            p21_ok = False
            p21_reason = f"case {idx_m} expected {exp_sub!r}, got ok={ok_m} diag={diag_m!r}"
            break
    _record("P21_manifest_grammar", p21_ok, p21_reason)

    # P22 (B13-R7) Closed-schema unknown key, int->str, negative count rejected + R2 kill test
    bad_extra = dict(claims, l3_extra_claim=True)
    bad_str_int = dict(claims, propC_prime_n_from="4")
    bad_neg_int = dict(claims, propC_prime_n_from=-1)
    kt_p22, msg_p22 = gr.run_kill_test(
        "P22_closed_schema",
        lambda: (
            False if (validate_data_claims_schema(bad_extra) and validate_data_claims_schema(bad_str_int) and validate_data_claims_schema(bad_neg_int)) else True,
            "closed schema rejected unknown key, int->str, and negative count",
        ),
        lambda: (not validate_data_claims_schema(claims), "clean data/claims.json accepted"),
    )
    _record("P22_closed_schema", kt_p22, msg_p22)

    # P23 (B13-R7) Corrupted binary PDF and truncated Tectonic log rejected by production validate_pdf_and_tex_log + R2 kill test
    orig_pdf = (root_p / pdf_rel).read_bytes()
    orig_log = tex_logs[log_rel]
    junk_pdf = b"X" * len(orig_pdf)
    trunc_log = "\n".join(orig_log.splitlines()[:-1]) + "\n"
    kt_p23, msg_p23 = gr.run_kill_test(
        "P23_pdf_and_log",
        lambda: (
            False
            if (
                validate_pdf_and_tex_log(junk_pdf, orig_log, check_pdf_structure=True, check_log_structure=True)
                and validate_pdf_and_tex_log(orig_pdf, trunc_log, check_pdf_structure=True, check_log_structure=True)
            )
            else True,
            "corrupted PDF and truncated log rejected",
        ),
        lambda: (
            not validate_pdf_and_tex_log(junk_pdf, trunc_log, check_pdf_structure=False, check_log_structure=False),
            "checks disabled",
        ),
    )
    _record("P23_pdf_and_log", kt_p23, msg_p23)

    # P24 (Tools v3 symlink + non-regular object guard) Isolated symlinked directory in os.walk dns + non-regular FIFO + R2 kill test
    fake_link_dir = os.path.join(str(root_p), "l3_link_dir")
    fake_fifo = os.path.join(str(root_p), "l3_fifo")

    def _walk_with_dir_symlink(base_p, followlinks=False):
        for dp, dns, fs in os.walk(base_p, followlinks=followlinks):
            if os.path.abspath(str(dp)) == os.path.abspath(str(base_p)):
                yield dp, list(dns) + ["l3_link_dir"], list(fs)
            else:
                yield dp, dns, fs

    def _walk_with_fifo(base_p, followlinks=False):
        for dp, dns, fs in os.walk(base_p, followlinks=followlinks):
            if os.path.abspath(str(dp)) == os.path.abspath(str(base_p)):
                yield dp, list(dns), list(fs) + ["l3_fifo"]
            else:
                yield dp, dns, fs

    def _lstat_with_fakes(pth):
        ap = os.path.abspath(str(pth))
        if ap == os.path.abspath(fake_link_dir):
            return os.stat_result((stat.S_IFLNK | 0o777, 0, 0, 1, 0, 0, 0, 0, 0, 0))
        if ap == os.path.abspath(fake_fifo):
            return os.stat_result((stat.S_IFIFO | 0o644, 0, 0, 1, 0, 0, 0, 0, 0, 0))
        return os.lstat(pth)

    kt_p24_dir, msg_p24_dir = gr.run_kill_test(
        "P24_dir_symlink",
        lambda: (lambda _, errs: (False, "; ".join(errs)) if any("forbidden symlink directory l3_link_dir" in e for e in errs) else (True, str(errs)))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_dir_symlink, lstat_fn=_lstat_with_fakes, check_dir_symlinks=True)
        ),
        lambda: (lambda _, errs: (not bool(errs), "; ".join(errs) or "dir symlink guard disabled"))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_dir_symlink, lstat_fn=_lstat_with_fakes, check_dir_symlinks=False)
        ),
    )
    kt_p24_fifo, msg_p24_fifo = gr.run_kill_test(
        "P24_non_regular_fifo",
        lambda: (lambda _, errs: (False, "; ".join(errs)) if any("forbidden non-regular file l3_fifo" in e for e in errs) else (True, str(errs)))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_fifo, lstat_fn=_lstat_with_fakes, check_non_regular=True)
        ),
        lambda: (lambda _, errs: (not bool(errs), "; ".join(errs) or "non-regular guard disabled"))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_fifo, lstat_fn=_lstat_with_fakes, check_non_regular=False)
        ),
    )
    _record("P24_symlink_and_fifo", kt_p24_dir and kt_p24_fifo, f"dir=({msg_p24_dir}); fifo=({msg_p24_fifo})")

    # P25 (B13-R9 filesystem-shape guards: empty ordinary dir, empty __pycache__, hardlinked file)
    fake_empty_dir = os.path.join(str(root_p), "l3_empty_dir")
    fake_pyc_dir = os.path.join(str(root_p), "__pycache__")
    fake_hl_file = os.path.join(str(root_p), "CITATION.cff")

    def _walk_with_empty_dir(base_p, followlinks=False):
        for dp, dns, fs in os.walk(base_p, followlinks=followlinks):
            if os.path.abspath(str(dp)) == os.path.abspath(str(base_p)):
                yield dp, list(dns) + ["l3_empty_dir"], list(fs)
            else:
                yield dp, dns, fs

    def _walk_with_pyc_dir(base_p, followlinks=False):
        for dp, dns, fs in os.walk(base_p, followlinks=followlinks):
            if os.path.abspath(str(dp)) == os.path.abspath(str(base_p)):
                yield dp, list(dns) + ["__pycache__"], list(fs)
            else:
                yield dp, dns, fs

    def _lstat_r9(pth):
        ap = os.path.abspath(str(pth))
        if ap in (os.path.abspath(fake_empty_dir), os.path.abspath(fake_pyc_dir)):
            return os.stat_result((stat.S_IFDIR | 0o755, 0, 0, 2, 0, 0, 0, 0, 0, 0))
        return os.lstat(pth)

    def _lstat_hl(pth):
        ap = os.path.abspath(str(pth))
        if ap == os.path.abspath(fake_hl_file):
            return os.stat_result((stat.S_IFREG | 0o644, 0, 0, 2, 0, 0, 0, 0, 0, 0))
        return os.lstat(pth)

    kt_p25_ed, msg_p25_ed = gr.run_kill_test(
        "P25_empty_dir",
        lambda: (lambda _, errs: (False, "; ".join(errs)) if any("directory inventory mismatch" in e for e in errs) else (True, str(errs)))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_empty_dir, lstat_fn=_lstat_r9, check_dirs=True)
        ),
        lambda: (lambda _, errs: (not bool(errs), "; ".join(errs) or "dir check disabled"))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_empty_dir, lstat_fn=_lstat_r9, check_dirs=False)
        ),
    )
    kt_p25_pyc, msg_p25_pyc = gr.run_kill_test(
        "P25_pycache_dir",
        lambda: (lambda _, errs: (False, "; ".join(errs)) if any("forbidden __pycache__ directory" in e for e in errs) else (True, str(errs)))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_pyc_dir, lstat_fn=_lstat_r9, check_dirs=True)
        ),
        lambda: (lambda _, errs: (not bool(errs), "; ".join(errs) or "dir check disabled"))(
            *_walk_actual_files(root_p, walk_fn=_walk_with_pyc_dir, lstat_fn=_lstat_r9, check_dirs=False)
        ),
    )
    kt_p25_hl, msg_p25_hl = gr.run_kill_test(
        "P25_hardlink",
        lambda: (lambda _, errs: (False, "; ".join(errs)) if any("forbidden hardlinked file" in e for e in errs) else (True, str(errs)))(
            *_walk_actual_files(root_p, lstat_fn=_lstat_hl, check_hardlinks=True)
        ),
        lambda: (lambda _, errs: (not bool(errs), "; ".join(errs) or "hardlink check disabled"))(
            *_walk_actual_files(root_p, lstat_fn=_lstat_hl, check_hardlinks=False)
        ),
    )
    _record("P25_fsshape_guards", kt_p25_ed and kt_p25_pyc and kt_p25_hl, f"ed=({msg_p25_ed}); pyc=({msg_p25_pyc}); hl=({msg_p25_hl})")

    # P26 (P92-R15-01) Inward-rounded p=2 slopes rejected by rigorous verify_p2_slope_bounds + R2 kill test
    inward_tree = str(Q(claims["slope_tree_p2"]) - Q(1, 10000))
    inward_allowed = str(Q(claims["slope_allowed_p2"]) + Q(1, 10000))
    kt_p26, msg_p26 = gr.run_kill_test(
        "P26_outward_slopes",
        lambda: (
            False
            if (
                any("outward upper bound failed" in e for e in verify_p2_slope_bounds(inward_tree, claims["slope_allowed_p2"], claims["slope_rank1_p2"], check_outward=True))
                and any("outward lower bound failed" in e for e in verify_p2_slope_bounds(claims["slope_tree_p2"], inward_allowed, claims["slope_rank1_p2"], check_outward=True))
            )
            else True,
            "inward-rounded slopes rejected",
        ),
        lambda: (
            not verify_p2_slope_bounds(inward_tree, inward_allowed, claims["slope_rank1_p2"], check_outward=False),
            "outward check disabled",
        ),
    )
    _record("P26_outward_slopes", kt_p26, msg_p26)

    # P27 (P92-R15-02) F3 (2,2) rank-1 counterexample refutes unqualified design-specific survival <= 11/27 without Boolean first moments
    _, res_ex33 = example33()

    def _check_design_specific_headline(require_boolean_a: bool) -> tuple[bool, str]:
        for a_vec, rk, surv, _, wxy, B_mat, _ in res_ex33:
            if require_boolean_a and not all(v in (0, 1) for v in a_vec):
                continue
            discrep = (wxy - a_vec[0] * a_vec[1]) % 3
            if discrep != 0 and (rk < 2 or surv > formula(3, 2)):
                return False, f"non-Boolean design {a_vec} has B={B_mat}, rank={rk}, survival={surv} > 11/27"
        return True, "all checked designs satisfy rank >= 2 and survival <= 11/27"

    kt_p27, msg_p27 = gr.run_kill_test(
        "P27_f3_22_boolean_hypothesis",
        lambda: _check_design_specific_headline(require_boolean_a=False),
        lambda: _check_design_specific_headline(require_boolean_a=True),
    )
    _record("P27_f3_22_boolean_hypothesis", kt_p27, msg_p27)

    # Shared helpers for B13-R12/R13 cache-independent external-sentinel controls (P28, P29, P30)
    def _clean_child_env(extra: dict[str, str] | None = None) -> dict[str, str]:
        env = {
            k: v
            for k, v in os.environ.items()
            if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
        }
        if extra:
            env.update(extra)
        return env

    def _sentinel_payload(sentinel_path: str, tag: str) -> str:
        return (
            "import os\n"
            f"with open({sentinel_path!r}, 'a', encoding='utf-8') as _sf:\n"
            f"    _sf.write({tag!r} + '\\n')\n"
            "os._exit(0)\n"
        )

    def _sentinel_noexit_payload(sentinel_path: str, tag: str) -> str:
        return (
            "import os\n"
            f"with open({sentinel_path!r}, 'a', encoding='utf-8') as _sf:\n"
            f"    _sf.write({tag!r} + '\\n')\n"
        )

    def _copy_writable_bundle(dst_dir: str) -> None:
        shutil.copytree(str(root_p), dst_dir)
        for dp_w, dns_w, fns_w in os.walk(dst_dir, followlinks=False):
            os.chmod(dp_w, 0o755)
            for fn_w in fns_w:
                os.chmod(os.path.join(dp_w, fn_w), 0o644)

    # P28 (B13-R12 / P92-R17-01 / P92-R17-03) Cache-independent external-sentinel shadow-module kill test
    p28_rcs: list[str] = []

    def _check_b13_r12_shadow(enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory(prefix="p92-r12-shadow-") as td_s:
            if not enforce:
                for mod_name in ("hashlib", "ast", "json"):
                    pkg_off = os.path.join(td_s, f"off_{mod_name}")
                    os.makedirs(pkg_off, exist_ok=True)
                    sentinel_off = os.path.join(td_s, f"sentinel_off_{mod_name}.txt")
                    with open(os.path.join(pkg_off, f"{mod_name}.py"), "w", encoding="utf-8") as fh:
                        fh.write(_sentinel_payload(sentinel_off, f"off:{mod_name}"))
                    probe = (
                        "import sys\n"
                        f"if {mod_name!r} in sys.modules:\n"
                        f"    sys.stderr.write('INVALID: {mod_name} already cached in sys.modules\\n')\n"
                        "    raise SystemExit(88)\n"
                        "sys.path.insert(0, '.')\n"
                        f"import {mod_name}\n"
                        "raise SystemExit(9)\n"
                    )
                    proc_off = subprocess.run(
                        [sys.executable, "-I", "-S", "-B", "-c", probe],
                        cwd=pkg_off,
                        env=_clean_child_env(),
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    p28_rcs.append(f"off:{mod_name}={proc_off.returncode}")
                    if proc_off.returncode == 88 or "INVALID:" in proc_off.stderr:
                        return False, f"INVALID: {mod_name} pre-cached in sys.modules (rc={proc_off.returncode})"
                    sent_hit = os.path.isfile(sentinel_off) and f"off:{mod_name}" in open(sentinel_off, encoding="utf-8").read()
                    if not sent_hit:
                        return False, f"VACUOUS: disabled planted {mod_name}.py did not write external sentinel (rc={proc_off.returncode})"
                return True, "disabled sentinels written for hashlib,ast,json after verifying uncached"

            cases = (
                ("hashlib.py", False),
                ("ast.py", True),
                ("json.py", False),
                ("scripts/ast.py", False),
                ("scripts/json.py", True),
            )
            checked_runs = 0
            for rel_f, is_listed in cases:
                tag_c = rel_f.replace("/", "_") + ("_L" if is_listed else "_U")
                case_pkg = os.path.join(td_s, "c_" + tag_c)
                sentinel_on = os.path.join(td_s, f"sentinel_on_{tag_c}.txt")
                _copy_writable_bundle(case_pkg)
                payload_on = _sentinel_payload(sentinel_on, f"on:{rel_f}")
                with open(os.path.join(case_pkg, rel_f), "w", encoding="utf-8") as fh:
                    fh.write(payload_on)
                if is_listed:
                    h_sh = hashlib.sha256(payload_on.encode("utf-8")).hexdigest()
                    sums_p = os.path.join(case_pkg, "SHA256SUMS.txt")
                    with open(sums_p, "r", encoding="utf-8") as fh:
                        s_lines = [ln for ln in fh.read().splitlines() if ln]
                    s_lines.append(f"{h_sh}  {rel_f}")
                    s_lines.sort(key=lambda s: s.split("  ", 1)[1])
                    with open(sums_p, "wb") as fh:
                        fh.write(("\n".join(s_lines) + "\n").encode("utf-8"))
                for mode_tag, cmd_s in (
                    ("ISB", [sys.executable, "-I", "-S", "-B", "verify.py"]),
                    ("IS", [sys.executable, "-I", "-S", "verify.py"]),
                ):
                    proc_s = subprocess.run(
                        cmd_s,
                        cwd=case_pkg,
                        env=_clean_child_env(),
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    p28_rcs.append(f"on:{rel_f}:{mode_tag}={proc_s.returncode}")
                    checked_runs += 1
                    if os.path.exists(sentinel_on):
                        return True, f"SENTINEL WRITTEN for {rel_f} ({mode_tag}, listed={is_listed}, rc={proc_s.returncode})"
                    if proc_s.returncode == 0 or "[Stage 0 Bootstrap] FAIL" not in proc_s.stderr:
                        return True, f"shadow {rel_f} ({mode_tag}, listed={is_listed}) not rejected at Stage 0 (rc={proc_s.returncode})"
            return False, f"all {checked_runs} shadow runs rejected at Stage 0 with sentinel absent"

    kt_p28, msg_p28 = gr.run_kill_test(
        "P28_b13_r12_shadow_module",
        lambda: _check_b13_r12_shadow(True),
        lambda: _check_b13_r12_shadow(False),
    )
    _record("P28_b13_r12_shadow_module", kt_p28, msg_p28, rc_str=",".join(p28_rcs))

    # P29 (B13-R13 / P92-R18-01) Environment-independent PYTHONPATH control (sitecustomize/usercustomize/ast/json/hashlib)
    p29_rcs: list[str] = []

    def _check_b13_r13_pythonpath(enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory(prefix="p92-r13-pypath-") as td_e:
            plant_dir = os.path.join(td_e, "plant")
            os.makedirs(plant_dir, exist_ok=True)
            planted_mods = ("sitecustomize", "usercustomize", "ast", "json", "hashlib")
            sentinels = {m: os.path.join(td_e, f"sentinel_pypath_{m}.txt") for m in planted_mods}
            for mod_name in planted_mods:
                with open(os.path.join(plant_dir, f"{mod_name}.py"), "w", encoding="utf-8") as fh:
                    fh.write(_sentinel_noexit_payload(sentinels[mod_name], f"pypath:{mod_name}"))
            env_pypath = _clean_child_env({"PYTHONPATH": plant_dir})
            if not enforce:
                for mod_name in ("ast", "json", "hashlib"):
                    if os.path.exists(sentinels[mod_name]):
                        os.unlink(sentinels[mod_name])
                    probe = (
                        "import sys\n"
                        f"if {mod_name!r} in sys.modules:\n"
                        f"    sys.stderr.write('INVALID: {mod_name} already cached in sys.modules\\n')\n"
                        "    raise SystemExit(88)\n"
                        f"import {mod_name}\n"
                    )
                    proc_off = subprocess.run(
                        [sys.executable, "-S", "-B", "-c", probe],
                        cwd=td_e,
                        env=env_pypath,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    p29_rcs.append(f"off:{mod_name}={proc_off.returncode}")
                    if proc_off.returncode == 88 or "INVALID:" in proc_off.stderr:
                        return False, f"INVALID: {mod_name} pre-cached under -S (rc={proc_off.returncode})"
                    sent_hit = os.path.isfile(sentinels[mod_name]) and f"pypath:{mod_name}" in open(sentinels[mod_name], encoding="utf-8").read()
                    if not sent_hit:
                        return False, f"VACUOUS: PYTHONPATH planted {mod_name}.py did not write sentinel (rc={proc_off.returncode})"
                for cust_mod in ("sitecustomize", "usercustomize"):
                    if os.path.exists(sentinels[cust_mod]):
                        os.unlink(sentinels[cust_mod])
                proc_cust = subprocess.run(
                    [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
                    cwd=td_e,
                    env=env_pypath,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                p29_rcs.append(f"off:customize={proc_cust.returncode}")
                sc_hit = os.path.isfile(sentinels["sitecustomize"]) and "pypath:sitecustomize" in open(sentinels["sitecustomize"], encoding="utf-8").read()
                uc_hit = os.path.isfile(sentinels["usercustomize"]) and "pypath:usercustomize" in open(sentinels["usercustomize"], encoding="utf-8").read()
                if not (sc_hit and uc_hit):
                    return False, f"VACUOUS: -S import sitecustomize, usercustomize missing sentinel(s) sc={sc_hit} uc={uc_hit} (rc={proc_cust.returncode})"
                return True, "positive control wrote all 5 unique sentinels (sitecustomize,usercustomize,ast,json,hashlib)"

            neg_code = (
                "import json, ast, hashlib, sys; "
                "print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))"
            )
            proc_neg = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", neg_code],
                cwd=td_e,
                env=env_pypath,
                capture_output=True,
                text=True,
                timeout=30,
            )
            p29_rcs.append(f"on:probe={proc_neg.returncode}")
            hit_mods = [m for m in planted_mods if os.path.exists(sentinels[m])]
            if hit_mods or proc_neg.returncode != 0 or "CUSTOMIZE_LOADED=False" not in proc_neg.stdout:
                return True, (
                    f"isolated probe failed: rc={proc_neg.returncode}, hits={hit_mods}, "
                    f"stdout={proc_neg.stdout[-120:]!r}, stderr={proc_neg.stderr[-120:]!r}"
                )

            abs_verify = os.path.abspath(os.path.join(ROOT, "verify.py"))
            proc_on = subprocess.run(
                [sys.executable, "-I", "-S", "-B", abs_verify, "--stage0-only"],
                cwd=ROOT,
                env=env_pypath,
                capture_output=True,
                text=True,
                timeout=30,
            )
            p29_rcs.append(f"on:stage0={proc_on.returncode}")
            hit_mods = [m for m in planted_mods if os.path.exists(sentinels[m])]
            if hit_mods:
                return True, f"SENTINEL WRITTEN under PYTHONPATH -I -S -B verify.py for {','.join(hit_mods)} (rc={proc_on.returncode})"
            clean_stage0 = (
                proc_on.returncode == 0
                and f"STAGE0_ONLY_OK: {SLUG}" in proc_on.stdout
                and "INTERPRETER:" in proc_on.stdout
                and "flags=I,S,B" in proc_on.stdout
            )
            if not clean_stage0:
                return True, (
                    f"unexpected PYTHONPATH -I -S -B verify.py outcome rc={proc_on.returncode} "
                    f"stdout={proc_on.stdout[-160:]!r} stderr={proc_on.stderr[-160:]!r}"
                )
            return False, f"0/5 sentinels written; CUSTOMIZE_LOADED=False; -I -S -B STAGE0_ONLY_OK rc={proc_on.returncode}"

    kt_p29, msg_p29 = gr.run_kill_test(
        "P29_b13_r13_pythonpath_env",
        lambda: _check_b13_r13_pythonpath(True),
        lambda: _check_b13_r13_pythonpath(False),
    )
    _record("P29_b13_r13_pythonpath_env", kt_p29, msg_p29, rc_str=",".join(p29_rcs))

    # P30 (B13-R13) Entry flag enforcement: missing -I (keeping -S so .pth never loads) exits 3 with exact INCOMPATIBLE_ENVIRONMENT retry line
    p30_rcs: list[str] = []
    _abs_verify_p30 = os.path.abspath(os.path.join(ROOT, "verify.py"))
    _expected_incompat = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"

    def _check_p30_entry_flags(missing_isolated: bool) -> tuple[bool, str]:
        cmd_p30 = (
            [sys.executable, "-S", "-B", _abs_verify_p30, "--stage0-only"]
            if missing_isolated
            else [sys.executable, "-I", "-S", "-B", _abs_verify_p30, "--stage0-only"]
        )
        proc_p30 = subprocess.run(
            cmd_p30,
            cwd=ROOT,
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        tag = "on:no_I" if missing_isolated else "off:ISB"
        p30_rcs.append(f"{tag}={proc_p30.returncode}")
        if missing_isolated:
            if proc_p30.returncode == 3 and _expected_incompat in proc_p30.stdout:
                return False, f"missing -I (-S -B) rejected with rc=3 and exact INCOMPATIBLE_ENVIRONMENT line"
            return True, f"missing -I (-S -B) not rejected with rc=3: rc={proc_p30.returncode}, stdout={proc_p30.stdout[:160]!r}"
        if proc_p30.returncode == 0 and f"STAGE0_ONLY_OK: {SLUG}" in proc_p30.stdout:
            return True, f"-I -S -B accepted with rc=0 and STAGE0_ONLY_OK"
        return False, f"-I -S -B unexpectedly failed: rc={proc_p30.returncode}, stderr={proc_p30.stderr[:160]!r}"

    kt_p30, msg_p30 = gr.run_kill_test(
        "P30_b13_r13_entry_flags_exit3",
        lambda: _check_p30_entry_flags(True),
        lambda: _check_p30_entry_flags(False),
    )
    _record("P30_b13_r13_entry_flags_exit3", kt_p30, msg_p30, rc_str=",".join(p30_rcs))

    total = len(ctrl_results)
    caught = sum(1 for _, ok_c, _, _ in ctrl_results if ok_c)
    failed_ctrls = [(n_c, rc_c, r_c) for n_c, ok_c, rc_c, r_c in ctrl_results if not ok_c]
    for n_c, ok_c, rc_c, r_c in ctrl_results:
        status_c = "PASS" if ok_c else "FAIL"
        print(f"      [Stage 6 Ctrl] {n_c}: {status_c} (rc={rc_c}; {r_c})")
    if caught != total:
        fail_summary = "; ".join(f"{n_c}(rc={rc_c}): {r_c}" for n_c, rc_c, r_c in failed_ctrls)
        return fail("Stage 6 Planted", f"only {caught}/{total} planted faults rejected [{fail_summary}]")
    print(
        f"  [Stage 6 Planted] PASS: {caught}/{total} planted faults rejected "
        f"(incl. cache-independent B13-R12/R13 shadow P28, environment-independent PYTHONPATH P29, entry-flags exit-3 P30, R2 kill tests for tamper_sha, odd witness, "
        f"nonzero formula, closed schema, PDF/log, dir-symlink/FIFO/fsshape/hardlink guards, duplicate/non-canonical manifest, "
        f"{len(nc_out)} automated gcy_claims controls; all individual diagnostics preserved)"
    )
    return True


def _snapshot(root):
    snap = {}
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns.sort()
        for d in dns:
            dp_sub = os.path.join(dp, d)
            st_d = os.lstat(dp_sub)
            if os.path.islink(dp_sub) or stat.S_ISLNK(st_d.st_mode) or not stat.S_ISDIR(st_d.st_mode):
                raise RuntimeError(f"Snapshot rejected symlink/non-directory: {dp_sub}")
            rel_d = os.path.relpath(dp_sub, root).replace(os.sep, "/")
            snap[f"DIR:{rel_d}"] = (0, "dir")
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            st_f = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st_f.st_mode) or not stat.S_ISREG(st_f.st_mode):
                raise RuntimeError(f"Snapshot rejected symlink/non-regular file: {fp}")
            if st_f.st_nlink != 1:
                raise RuntimeError(f"Snapshot rejected hardlinked file: {fp}")
            rel = os.path.relpath(fp, root).replace(os.sep, "/")
            with open(fp, "rb") as fh:
                raw = fh.read()
            snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
    return snap


def main(argv, interp_line=""):
    t0 = time.time()
    print(f"Verifying bundle: {SLUG} (endpoint snapshot invariance)")
    snap0 = _snapshot(ROOT)
    if not stage0():
        print("VERIFICATION_FAILED")
        return 1
    try:
        claims = gr.load_strict_json(os.path.join(ROOT, "data", "claims.json"), label="data/claims.json")
    except Exception as exc:
        print(f"  [Claims] FAIL: data/claims.json strict JSON parse error: {exc}")
        print("VERIFICATION_FAILED")
        return 1
    dc_errs = validate_data_claims_schema(claims, check_math=True)
    if dc_errs:
        print(f"  [Claims] FAIL: {'; '.join(dc_errs[:6])}")
        print("VERIFICATION_FAILED")
        return 1
    s1 = stage1()
    s2_ok, checked_cases = stage2()
    s3 = stage3()
    s4 = stage4(claims)
    s5_res = stage5(claims, checked_cases)
    if not s5_res:
        print("VERIFICATION_FAILED")
        return 1
    s5_ok, texts, manifest = s5_res
    s6 = stage6(claims, texts, manifest, checked_cases)
    snap1 = _snapshot(ROOT)
    zw_ok = (snap0 == snap1) and not any("__pycache__" in k for k in snap1)
    if not zw_ok:
        print("  [Endpoint Snapshot] FAIL: bundle tree modified during verification")
        print("VERIFICATION_FAILED")
        return 1
    print(f"  [Endpoint Snapshot] PASS: {len(snap1)} dir+file entries identical before and after run (endpoint snapshot only)")
    stages = [s1, s2_ok, s3, s4, s5_ok, s6, zw_ok]
    print(f"  elapsed {time.time() - t0:.0f}s")
    if all(stages):
        if interp_line:
            print(f"RECEIPT_PREAMBLE: {interp_line}")
        print("ALL_STAGES_PASSED")
        return 0
    print("VERIFICATION_FAILED")
    return 1



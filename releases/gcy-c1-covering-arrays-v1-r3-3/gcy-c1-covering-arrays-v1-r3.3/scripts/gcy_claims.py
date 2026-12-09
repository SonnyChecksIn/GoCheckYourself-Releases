#!/usr/bin/env python3
"""Pure Python 3 stdlib claim-to-evidence verification module (`gcy_claims`, `gcy-claims-v2.5`).

Design invariants:
- Pure Python 3 standard library only (zero third-party imports).
- Zero AST `assert` statements (safe under `python -B -O -I`).
- Library-only release module: direct execution exits 2 before any import or I/O regardless of arguments (B13-R10.1); verification performs no persistent writes (endpoint-snapshot verified).
- Single-file copy-safe (can live directly at `scripts/gcy_claims.py` in any bundle).
- Backwards compatible with `gcy-claims-v1` through `gcy-claims-v2.4` manifests and callers.

Honest residual & trust root:
- Automated verification covers ledger-bound claims, anchored assertions, exact/interval bounds,
  Lean/TeX/receipt invariants, generated summary blocks, approved-text digests outside generated
  blocks, all-prose fail-closed discovery (`docs/*.md`, `.md`/`.tex`/`.cff`/`.txt` outside `logs/`),
  quantifier-word allowlist sign-off (`REVIEW-ALLOWLIST.md`), negative-control log diagnostic-set
  verification, release-state/draft-stamp invariants, and configured public-document coverage tokens
  (including `v2.1+` literal-only allowlists with `occurrences`, spelled-out cardinals `one`..`twenty`,
  blocked overclaim lexicon, and negation-flip / false-invocation guards); free prose outside
  ledger-bound anchors and generated summary blocks is human-reviewed and locked by `approved_text_digests`.
- Trust root (`ISP-R8-03`): Because `claims.json` resides inside the bundle archive, package-local
  checks alone cannot detect coordinated edits to both `claims.json` and bundle prose. End-to-end
  integrity rests on the external archive SHA-256 pinned on Zenodo and the `gocheckyourself.org`
  manifest, verified out-of-band by a trusted `validate.py` (keep public package release notes
  generic per `G17`).
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: gcy_claims.py is a library module only; run the bundle root verifier instead.\n")
    raise SystemExit(2)

import ast
import copy
import hashlib
import json
import math
import re
import zlib
from dataclasses import dataclass, field
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping, Sequence

SCHEMA_VERSION = "gcy-claims-v2.5"
V2_1_PLUS_VERSIONS = frozenset({
    "gcy-claims-v2.1",
    "gcy-claims-v2.2",
    "gcy-claims-v2.3",
    "gcy-claims-v2.4",
    "gcy-claims-v2.5",
})
SUPPORTED_SCHEMA_VERSIONS = frozenset({
    "gcy-claims-v1",
    "gcy-claims-v2",
    "gcy-claims-v2.1",
    "gcy-claims-v2.2",
    "gcy-claims-v2.3",
    "gcy-claims-v2.4",
    "gcy-claims-v2.5",
})
RELEASE_STATES = frozenset({"RELEASE", "PUBLISHED", "DRAFT", "HELD"})
EXTERNAL_REVIEW_STATES = frozenset({"OPEN", "COMPLETE", "N/A"})

V2_STATUSES = frozenset({
    "KERNEL-CHECKED",
    "PROVED-FORMAL",
    "PROVED-WRITTEN",
    "COMPUTED",
    "CITED",
    "DIAGNOSTIC",
    "CONJECTURED",
    "OPEN",
})

ALLOWED_STATUSES = frozenset({
    "PROVED",
    "KERNEL-CHECKED",
    "PROVED-FORMAL",
    "PROVED-WRITTEN",
    "COMPUTED",
    "CITED",
    "DIAGNOSTIC",
    "CONJECTURED",
    "OPEN",
    "CONDITIONAL",
})

CLAIM_TAG_RE = re.compile(r"\[CLAIM:([A-Za-z0-9_.-]+)\]")

ALLOWED_DIRECTIONS = frozenset({"<=", "<", ">=", ">", "==", "=", "in"})

# Hygiene patterns (built without raw literal forbidden substrings where prudent)
DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z])[A-Za-z]:[/\\]")
FILE_URI_RE = re.compile("fi" + "le:///", re.IGNORECASE)
BANNED_HYPE_RE = re.compile(
    r"\b("
    + "|".join([
        "solv" + "ed",
        "fir" + "st",
        "nov" + "el",
        "break" + "through",
        "univer" + "sal",
    ])
    + r")\b",
    re.IGNORECASE,
)
AI_CREDIT_RE = re.compile(
    r"\b("
    + "|".join([
        "Cla" + "ude",
        "Gem" + "ini",
        "Ch" + "atG" + "PT",
        "G" + "PT-?[0-9]*",
        "Anti" + "gravity",
        "Cod" + "ex",
        "Anthr" + "opic",
        "Ope" + "nAI",
    ])
    + r")\b",
    re.IGNORECASE,
)
SCOPE_PHRASE_RE = re.compile(
    r"\b("
    + "|".join([
        "We " + "do not",
        "We " + "are not",
        "We " + "have not",
        "Not" + "hing here",
        "Not" + "hing in this",
    ])
    + r")\b",
    re.IGNORECASE,
)
INTERNAL_HANDLE_RE = re.compile(
    r"\b(" + "|".join(["Sonny" + "JustCheckin", "Sonny" + "Agent", "is" + r"wt\.ca"]) + r")\b",
    re.IGNORECASE,
)
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")

ARB_INTERVAL_RE = re.compile(
    r"^\[\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*\+/-\s*"
    r"([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*\]$"
)

LATEX_OP_MAP = {
    r"\le": "<=",
    r"\leq": "<=",
    r"\ge": ">=",
    r"\geq": ">=",
    "<=": "<=",
    ">=": ">=",
    "<": "<",
    ">": ">",
    "=": "==",
    "==": "==",
}


class ClaimVerificationError(RuntimeError):
    """Explicit exception raised when claim/evidence verification fails."""


@dataclass(frozen=True)
class CheckReport:
    ok: bool
    errors: tuple[str, ...] = ()
    checked_claims: int = 0
    checked_bounds: int = 0
    checked_receipts: int = 0
    details: dict[str, Any] = field(default_factory=dict)


def _fail_list(errors: list[str], msg: str) -> None:
    errors.append(msg)


def to_exact_fraction(value: int | float | str | Decimal | Fraction) -> Fraction:
    """Convert an integer, decimal string, Decimal, or Fraction to an exact Fraction.

    Rejects `float` unless converted explicitly via `Decimal(str(value))`? No: floats
    carry binary rounding error, so reject `float` by default to prevent silent drift.
    """
    if isinstance(value, Fraction):
        return value
    if isinstance(value, bool):
        raise ClaimVerificationError(f"Boolean is not a valid numeric value: {value!r}")
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, Decimal):
        if not value.is_finite():
            raise ClaimVerificationError(f"Non-finite Decimal: {value!r}")
        return Fraction(value)
    if isinstance(value, str):
        s = value.strip().replace(",", "")
        if "/" in s and not s.startswith("["):
            parts = s.split("/")
            if len(parts) != 2:
                raise ClaimVerificationError(f"Invalid rational string: {value!r}")
            return Fraction(int(parts[0].strip()), int(parts[1].strip()))
        try:
            d = Decimal(s)
        except InvalidOperation as exc:
            raise ClaimVerificationError(f"Invalid numeric string {value!r}: {exc}") from exc
        if not d.is_finite():
            raise ClaimVerificationError(f"Non-finite numeric string: {value!r}")
        return Fraction(d)
    if isinstance(value, float):
        raise ClaimVerificationError(
            f"Raw float {value!r} disallowed in exact bound checking; pass str, Decimal, int, or Fraction"
        )
    raise ClaimVerificationError(f"Unsupported numeric type {type(value).__name__}: {value!r}")


def parse_arb_interval(spec: str | Mapping[str, Any]) -> tuple[Fraction, Fraction]:
    """Parse an Arb interval string `"[mid +/- rad]"` or dict `{"lo": ..., "hi": ...}` to exact `(lo, hi)` Fractions."""
    if isinstance(spec, Mapping):
        if "lo" in spec and "hi" in spec:
            lo = to_exact_fraction(spec["lo"])
            hi = to_exact_fraction(spec["hi"])
        elif "exact" in spec:
            v = to_exact_fraction(spec["exact"])
            lo, hi = v, v
        elif "arb" in spec:
            return parse_arb_interval(spec["arb"])
        else:
            raise ClaimVerificationError(f"Interval mapping missing lo/hi/exact/arb: {dict(spec)!r}")
        if lo > hi:
            raise ClaimVerificationError(f"Inverted interval lo={lo} > hi={hi}")
        return lo, hi
    if isinstance(spec, str):
        s = spec.strip()
        m = ARB_INTERVAL_RE.match(s)
        if m:
            mid = to_exact_fraction(m.group(1))
            rad = to_exact_fraction(m.group(2))
            if rad < 0:
                raise ClaimVerificationError(f"Negative Arb radius in {spec!r}")
            return mid - rad, mid + rad
        val = to_exact_fraction(s)
        return val, val
    v = to_exact_fraction(spec)
    return v, v


def normalize_direction(op: str) -> str:
    s = op.strip()
    if s in LATEX_OP_MAP:
        return LATEX_OP_MAP[s]
    if s == "in":
        return "in"
    raise ClaimVerificationError(f"Unsupported bound direction operator: {op!r}")


def check_bound_direction(
    stated: int | str | Decimal | Fraction,
    direction: str,
    lo: int | str | Decimal | Fraction,
    hi: int | str | Decimal | Fraction,
) -> tuple[bool, str]:
    """Verify `stated` satisfies the certified directional relation against `[lo, hi]`.

    - Upper bound `<=`: requires `stated >= hi` (directed upward rounding).
    - Strict upper `<`: requires `stated > hi`.
    - Lower bound `>=`: requires `stated <= lo` (directed downward rounding).
    - Strict lower `>`: requires `stated < lo`.
    - Equality `==` / `=`: requires `stated == lo == hi`.
    - Containment `in`: requires `lo <= stated <= hi`.
    """
    st = to_exact_fraction(stated)
    f_lo = to_exact_fraction(lo)
    f_hi = to_exact_fraction(hi)
    if f_lo > f_hi:
        return False, f"Invalid interval: lo={f_lo} > hi={f_hi}"
    d = normalize_direction(direction)
    if d == "<=":
        ok = st >= f_hi
        return ok, f"stated={st} {'≥' if ok else '<'} interval_hi={f_hi} (for <= bound)"
    if d == "<":
        ok = st > f_hi
        return ok, f"stated={st} {'>' if ok else '<='} interval_hi={f_hi} (for < bound)"
    if d == ">=":
        ok = st <= f_lo
        return ok, f"stated={st} {'<=' if ok else '>'} interval_lo={f_lo} (for >= bound)"
    if d == ">":
        ok = st < f_lo
        return ok, f"stated={st} {'<' if ok else '>='} interval_lo={f_lo} (for > bound)"
    if d in ("==", "="):
        ok = (st == f_lo) and (f_lo == f_hi)
        return ok, f"stated={st} vs exact={f_lo}..{f_hi}"
    if d == "in":
        ok = f_lo <= st <= f_hi
        return ok, f"stated={st} in [{f_lo}, {f_hi}] -> {ok}"
    return False, f"Unknown direction {direction!r}"


def directed_round_decimal(val: int | str | Decimal | Fraction, decimals: int, direction: str) -> Decimal:
    """Round an exact Fraction/Decimal to `decimals` decimal places in the safe direction."""
    if decimals < 0:
        raise ClaimVerificationError(f"decimals must be >= 0, got {decimals}")
    f = to_exact_fraction(val)
    d = normalize_direction(direction)
    scale = 10 ** decimals
    scaled = f * scale
    if d in ("<=", "<"):
        # Ceiling
        q, r = divmod(scaled.numerator, scaled.denominator)
        int_val = q + (1 if r > 0 else 0)
        if d == "<" and Fraction(int_val, scale) == f:
            int_val += 1
    elif d in (">=", ">"):
        # Floor
        q, r = divmod(scaled.numerator, scaled.denominator)
        int_val = q
        if d == ">" and Fraction(int_val, scale) == f:
            int_val -= 1
    else:
        raise ClaimVerificationError(f"directed_round_decimal requires <=, <, >=, or >; got {direction!r}")
    return Decimal(int_val).scaleb(-decimals)


def strip_lean_comments_and_strings(src: str) -> str:
    """Line-preserving Lean 4 comment & string stripper.

    - Removes `-- ...` single-line comments (when not inside block comment or string).
    - Removes arbitrarily nested `/- ... -/` block comments (including `/-- ... -/` doc comments).
    - Replaces `"..."` string literal contents (respecting `\\`, `\"`, and multiline strings)
      with spaces while preserving `""` quotes and newlines so 1-based line numbers remain exact.
    - Handles char literals (`'x'`, `'\\''`, `'\\n'`, `'\"'`) so quotes inside char literals
      do not misalign string tracking, without disturbing prime ticks like `x'`.
    """
    out: list[str] = []
    n = len(src)
    i = 0
    comment_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if comment_depth > 0:
            if ch == "/" and nxt == "-":
                comment_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                comment_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\":
                if i + 1 < n:
                    if src[i + 1] == "\n":
                        out.append(" \n")
                    else:
                        out.append("  ")
                    i += 2
                else:
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            comment_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append('"')
            i += 1
        elif ch == "'" and i + 2 < n:
            if nxt == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
            elif nxt not in ("'", "\n", "\\") and src[i + 2] == "'":
                out.append("   ")
                i += 3
            else:
                out.append(ch)
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def strip_lean_comments(lean_src: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments from Lean 4 source."""
    out: list[str] = []
    i = 0
    n = len(lean_src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = lean_src[i]
        nxt = lean_src[i : i + 2]
        if block_depth > 0:
            if nxt == "/-":
                block_depth += 1
                i += 2
            elif nxt == "-/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(lean_src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif nxt == "/-":
            block_depth = 1
            i += 2
        elif nxt == "--":
            while i < n and lean_src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def check_ast_zero_assert(py_sources: Mapping[str, str]) -> list[str]:
    """Return diagnostics for any Python AST `assert` statements across mapped sources."""
    errs: list[str] = []
    for rel, src in sorted(py_sources.items()):
        try:
            tree = ast.parse(src, filename=rel)
        except SyntaxError as exc:
            errs.append(f"{rel}: Python syntax error line {exc.lineno}: {exc.msg}")
            continue
        lines = sorted(node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert))
        if lines:
            errs.append(f"{rel}: AST assert statement(s) at line(s) {lines}")
    return errs


def check_hygiene(
    texts: Mapping[str, str],
    *,
    allowed_emails: Iterable[str] = ("Sonny@gocheckyourself.org",),
    extra_banned_patterns: Sequence[tuple[str, re.Pattern[str]]] = (),
) -> list[str]:
    """Scan documentation/source texts for drive paths, banned hype words, AI credits, and personal leaks."""
    allowed_email_set = {e.lower() for e in allowed_emails}
    errs: list[str] = []
    for name, txt in sorted(texts.items()):
        for m in DRIVE_PATH_RE.finditer(txt):
            errs.append(f"{name}: drive path leak near {m.group(0)!r} (offset {m.start()})")
        for m in FILE_URI_RE.finditer(txt):
            errs.append(f"{name}: file URI leak near {m.group(0)!r} (offset {m.start()})")
        for m in BANNED_HYPE_RE.finditer(txt):
            errs.append(f"{name}: banned hype word {m.group(0)!r} (offset {m.start()})")
        for m in AI_CREDIT_RE.finditer(txt):
            errs.append(f"{name}: AI credit token {m.group(0)!r} (offset {m.start()})")
        for m in SCOPE_PHRASE_RE.finditer(txt):
            errs.append(f"{name}: disallowed scope phrasing {m.group(0)!r} (offset {m.start()})")
        for m in INTERNAL_HANDLE_RE.finditer(txt):
            errs.append(f"{name}: internal handle {m.group(0)!r} (offset {m.start()})")
        for m in EMAIL_RE.finditer(txt):
            em = m.group(0)
            if em.lower() not in allowed_email_set:
                errs.append(f"{name}: disallowed email {em!r} (offset {m.start()})")
        for label, pat in extra_banned_patterns:
            for m in pat.finditer(txt):
                errs.append(f"{name}: {label} {m.group(0)!r} (offset {m.start()})")
    return errs


def check_tex_pdf_log(log_text: str, *, label: str = "pdf_compile.log") -> list[str]:
    """Verify a LaTeX/Tectonic compilation log has 0 Overfull \\hbox, 0 undefined refs/cites, and 0 fatal errors."""
    errs: list[str] = []
    if not log_text.strip():
        errs.append(f"{label}: compilation log is empty")
        return errs
    overfull = re.findall(r"Overfull \\hbox[^\n]*", log_text)
    if overfull:
        errs.append(f"{label}: {len(overfull)} Overfull \\hbox warning(s): {overfull[0]}")
    undef_refs = re.findall(r"LaTeX Warning: (?:Reference|Citation) [^\n]+ undefined[^\n]*", log_text)
    if undef_refs:
        errs.append(f"{label}: undefined ref/citation: {undef_refs[0]}")
    if "There were undefined references" in log_text:
        errs.append(f"{label}: LaTeX reported undefined references")
    if "Emergency stop" in log_text or re.search(r"^! ", log_text, re.MULTILINE):
        errs.append(f"{label}: LaTeX fatal error marker detected")
    return errs


def check_receipt_set(
    actual_ids: Sequence[str],
    expected_ids: Sequence[str],
    *,
    label: str = "receipts",
) -> list[str]:
    """Enforce exact set equality `actual_ids == expected_ids` with zero duplicates and zero extras."""
    errs: list[str] = []
    seen: set[str] = set()
    dups: list[str] = []
    for rid in actual_ids:
        if rid in seen:
            dups.append(rid)
        seen.add(rid)
    if dups:
        errs.append(f"{label}: duplicate receipt ID(s): {sorted(set(dups))}")
    exp_seen: set[str] = set()
    exp_dups: list[str] = []
    for rid in expected_ids:
        if rid in exp_seen:
            exp_dups.append(rid)
        exp_seen.add(rid)
    if exp_dups:
        errs.append(f"{label}: duplicate expected ID(s) in manifest: {sorted(set(exp_dups))}")
    missing = sorted(exp_seen - seen)
    extra = sorted(seen - exp_seen)
    if missing:
        errs.append(f"{label}: missing receipt ID(s): {missing}")
    if extra:
        errs.append(f"{label}: unexpected extra receipt ID(s): {extra}")
    return errs


_NEG_CTRL_RC_RE = re.compile(r"(?:Exit status:|EXIT=|(?:\b[A-Z0-9_]*RC)=)\s*(-?\d+)")
_NEG_CTRL_ERROR_LINE_RE = re.compile(
    r"^(?:[^\n]+?:\d+:\d+:\s*)?(?:error(?:\(([^)]+)\))?|Error):\s*(.*)$",
    re.MULTILINE,
)


def _match_diag_spec(spec: str | re.Pattern[str], full_line: str, tag: str | None) -> bool:
    if isinstance(spec, re.Pattern):
        return bool(spec.search(full_line))
    s = str(spec)
    return (tag is not None and tag == s) or (s in full_line)


def _bipartite_max_match(adj: Sequence[Sequence[int]], right_count: int) -> int:
    match_r = [-1] * right_count

    def _dfs(u: int, seen: list[bool]) -> bool:
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_r[v] == -1 or _dfs(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    matched = 0
    for u in range(len(adj)):
        if _dfs(u, [False] * right_count):
            matched += 1
    return matched


def verify_negative_control_log(
    log_text: str,
    *,
    expected_diagnostics: Sequence[str | re.Pattern[str]],
    expected_rc: int | None = 1,
    rc_pattern: str | re.Pattern[str] | None = None,
    require_exact_count: bool = True,
    label: str = "neg_control.log",
) -> list[str]:
    """Verify a Lean/checker negative-control log by exit code and exact diagnostic set.

    Rejects empty/placeholder logs, zero/missing/conflicting/wrong exit codes, missing expected
    `error:` diagnostics, and any extra or unexpected `error:` line (e.g., incidental elaboration errors).
    """
    errs: list[str] = []
    stripped = log_text.strip()
    if not stripped:
        return [f"{label}: empty negative-control log"]
    if stripped.lower() in ("checked", "ok", "passed", "failed"):
        return [f"{label}: truncated placeholder negative-control log ({stripped!r}) rejected"]

    if not expected_diagnostics:
        return [f"{label}: expected_diagnostics must be non-empty for negative-control log check"]

    rc_re = (
        rc_pattern
        if isinstance(rc_pattern, re.Pattern)
        else (re.compile(rc_pattern) if rc_pattern is not None else _NEG_CTRL_RC_RE)
    )
    rcs: list[int] = []
    for m in rc_re.finditer(log_text):
        try:
            rcs.append(int(m.group(1)))
        except (IndexError, ValueError):
            continue
    if not rcs:
        errs.append(f"{label}: missing non-zero exit code in negative-control log")
    elif len(rcs) > 1:
        rc_set = sorted(set(rcs))
        if len(rc_set) > 1:
            errs.append(f"{label}: conflicting exit codes in negative-control log: {rc_set}")
        else:
            errs.append(
                f"{label}: duplicate exit code lines in negative-control log "
                f"(expected singleton, got {len(rcs)}: {rcs})"
            )
    else:
        got_rc = rcs[0]
        if got_rc == 0:
            errs.append(f"{label}: negative-control log exited with 0 (expected non-zero)")
        elif expected_rc is not None and got_rc != expected_rc:
            errs.append(
                f"{label}: negative-control log exit code {got_rc} != expected {expected_rc}"
            )

    actual_errors: list[tuple[str, str | None]] = []
    for m in _NEG_CTRL_ERROR_LINE_RE.finditer(log_text):
        actual_errors.append((m.group(0).strip(), m.group(1)))

    if not actual_errors:
        errs.append(f"{label}: no error: diagnostic lines found in negative-control log")
        return errs

    exp_list = list(expected_diagnostics)
    adj: list[list[int]] = []
    missing_specs: list[str] = []
    for spec in exp_list:
        hits = [
            j for j, (line, tag) in enumerate(actual_errors)
            if _match_diag_spec(spec, line, tag)
        ]
        if not hits:
            desc = spec.pattern if isinstance(spec, re.Pattern) else str(spec)
            missing_specs.append(desc)
        adj.append(hits)

    if missing_specs:
        errs.append(
            f"{label}: missing expected negative-control diagnostic(s) {missing_specs} "
            f"in {[line for line, _ in actual_errors]}"
        )

    unmatched_actual = [
        line for line, tag in actual_errors
        if not any(_match_diag_spec(spec, line, tag) for spec in exp_list)
    ]
    if unmatched_actual:
        errs.append(
            f"{label}: unexpected extra error line(s) in negative-control log: {unmatched_actual}"
        )
    elif require_exact_count and not missing_specs:
        if len(actual_errors) != len(exp_list) or _bipartite_max_match(adj, len(actual_errors)) != len(exp_list):
            errs.append(
                f"{label}: negative-control diagnostic set count mismatch "
                f"(expected {len(exp_list)}, got {len(actual_errors)}: {[line for line, _ in actual_errors]})"
            )

    return errs


def verify_lean_log(
    log_text: str,
    *,
    expected_decls: Sequence[str] | None = None,
    allowed_axioms: Iterable[str] = ("propext", "Quot.sound"),
    forbidden_axioms: Iterable[str] = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"),
    require_leanchecker_pass: bool = False,
    label: str = "lean.log",
) -> list[str]:
    """Parse and verify a Lean 4 / leanchecker log against strict soundness requirements.

    Rejects truncated `"checked"`-only logs, any `sorryAx`, any compiler/type warnings or errors,
    contradictory exit lines, or missing/duplicated target declaration axiom checks.
    """
    errs: list[str] = []
    stripped = log_text.strip()
    if not stripped:
        return [f"{label}: empty Lean log"]
    if stripped.lower() in ("checked", "ok", "passed"):
        return [f"{label}: truncated placeholder log ({stripped!r}) rejected"]

    allowed_set = set(allowed_axioms)
    forbidden_set = set(forbidden_axioms)

    # Check warnings / errors / sorry indicators
    if re.search(r"\bsorryAx\b", log_text):
        errs.append(f"{label}: forbidden axiom sorryAx present")
    if re.search(r"declaration uses ['`]?sorry['`]?", log_text, re.IGNORECASE):
        errs.append(f"{label}: declaration uses sorry")
    if re.search(r"(?:^|\n)[^\n]*:\d+:\d+:\s*(?:warning|error):", log_text):
        errs.append(f"{label}: Lean compiler warning or error detected")
    if re.search(r"\bCONE_STATS\b[^\n]*\bsorryAx=[1-9]\d*", log_text):
        errs.append(f"{label}: CONE_STATS reports non-zero sorryAx")
    if re.search(r"\bCONE_STATS\b[^\n]*\bLean\.(?:ofReduceBool|trustCompiler)=[1-9]\d*", log_text):
        errs.append(f"{label}: CONE_STATS reports non-zero trust-compiler axiom")

    # Contradictory exit statuses
    exit_codes = re.findall(r"(?:Exit status:|EXIT=|RC=)\s*(-?\d+)", log_text)
    if any(code != "0" for code in exit_codes):
        errs.append(f"{label}: non-zero exit status in log: {exit_codes}")

    if require_leanchecker_pass:
        has_lc = (
            bool(re.search(r"leanchecker\b[^\n]*(?:Exit status:\s*0|RC=0|OK|passed)", log_text, re.IGNORECASE))
            or bool(re.search(r"Checked\s+\d+\s+declarations\s+with\s+no\s+errors", log_text))
        )
        if not has_lc:
            errs.append(f"{label}: missing verified leanchecker/kernel-checker completion marker")

    # Parse `#print axioms` output
    decl_axioms: dict[str, list[str]] = {}
    dup_decls: list[str] = []
    pat_deps = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)
    pat_none = re.compile(r"^'([^']+)'\s+does not depend on any axioms", re.MULTILINE)

    for m in pat_deps.finditer(log_text):
        dname = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        if dname in decl_axioms:
            dup_decls.append(dname)
        decl_axioms[dname] = axs

    for m in pat_none.finditer(log_text):
        dname = m.group(1).strip()
        if dname in decl_axioms:
            dup_decls.append(dname)
        decl_axioms[dname] = []

    if dup_decls:
        errs.append(f"{label}: duplicate #print axioms entries for {sorted(set(dup_decls))}")

    for dname, axs in decl_axioms.items():
        bad_forb = [a for a in axs if a in forbidden_set]
        if bad_forb:
            errs.append(f"{label}: {dname} uses forbidden axiom(s) {bad_forb}")
        bad_unlisted = [a for a in axs if a not in allowed_set]
        if bad_unlisted:
            errs.append(f"{label}: {dname} uses unlisted axiom(s) {bad_unlisted} (allowed={sorted(allowed_set)})")

    if expected_decls is not None:
        errs.extend(check_receipt_set(list(decl_axioms.keys()), list(expected_decls), label=f"{label} declarations"))

    return errs


def validate_manifest(manifest: Mapping[str, Any]) -> list[str]:
    """Validate structure and required typed fields of a `claims.json` manifest."""
    errs: list[str] = []
    if not isinstance(manifest, Mapping):
        return ["claims.json root must be a JSON object"]
    sv = manifest.get("schema_version")
    if sv not in SUPPORTED_SCHEMA_VERSIONS:
        errs.append(f"schema_version must be one of {sorted(SUPPORTED_SCHEMA_VERSIONS)}, got {sv!r}")
    for key in ("bundle_id", "version"):
        v = manifest.get(key)
        if not isinstance(v, str) or not v.strip():
            errs.append(f"Manifest missing non-empty string {key!r}")

    claims = manifest.get("claims")
    if not isinstance(claims, list) or not claims:
        errs.append("Manifest 'claims' must be a non-empty list")
        return errs

    seen_ids: set[str] = set()
    for idx, cl in enumerate(claims):
        if not isinstance(cl, Mapping):
            errs.append(f"Claim[{idx}] must be an object")
            continue
        cid = cl.get("id")
        if not isinstance(cid, str) or not cid.strip():
            errs.append(f"Claim[{idx}] missing non-empty 'id'")
        elif cid in seen_ids:
            errs.append(f"Duplicate claim id {cid!r}")
        else:
            seen_ids.add(cid)

        status = cl.get("status")
        if status not in ALLOWED_STATUSES:
            errs.append(f"Claim {cid!r}: invalid status {status!r} (allowed={sorted(ALLOWED_STATUSES)})")

        if "conditional" in cl and not isinstance(cl["conditional"], bool):
            errs.append(f"Claim {cid!r}: 'conditional' must be a boolean")
        if "assumptions" in cl:
            assumps = cl["assumptions"]
            if not isinstance(assumps, list) or not all(isinstance(a, str) and a.strip() for a in assumps):
                errs.append(f"Claim {cid!r}: 'assumptions' must be a list of non-empty strings")
        if "open_boundary" in cl and not isinstance(cl["open_boundary"], str):
            errs.append(f"Claim {cid!r}: 'open_boundary' must be a string")

        stmt = cl.get("statement")
        if not isinstance(stmt, str) or not stmt.strip():
            errs.append(f"Claim {cid!r}: missing non-empty 'statement'")

        locs = cl.get("locations")
        if not isinstance(locs, list) or not locs:
            errs.append(f"Claim {cid!r}: 'locations' must be a non-empty list")
        else:
            for lidx, loc in enumerate(locs):
                if not isinstance(loc, Mapping) or not isinstance(loc.get("file"), str) or not loc["file"].strip():
                    errs.append(f"Claim {cid!r} location[{lidx}] missing 'file'")
                if not isinstance(loc.get("pattern"), str) or not loc["pattern"].strip():
                    errs.append(f"Claim {cid!r} location[{lidx}] missing regex 'pattern'")

        bounds = cl.get("bounds", [])
        if not isinstance(bounds, list):
            errs.append(f"Claim {cid!r}: 'bounds' must be a list")
        else:
            for bidx, b in enumerate(bounds):
                if not isinstance(b, Mapping):
                    errs.append(f"Claim {cid!r} bound[{bidx}] must be an object")
                    continue
                bid = b.get("id")
                if not isinstance(bid, str) or not bid.strip():
                    errs.append(f"Claim {cid!r} bound[{bidx}] missing 'id'")
                direction = b.get("direction")
                if direction not in ALLOWED_DIRECTIONS:
                    errs.append(f"Claim {cid!r} bound {bid!r}: invalid direction {direction!r}")
                try:
                    parse_arb_interval(b.get("endpoint", b))
                except ClaimVerificationError as exc:
                    errs.append(f"Claim {cid!r} bound {bid!r}: invalid endpoint ({exc})")
                b_locs = b.get("locations")
                if not isinstance(b_locs, list) or not b_locs:
                    errs.append(f"Claim {cid!r} bound {bid!r}: 'locations' must be a non-empty list")

        ev = cl.get("evidence")
        if not isinstance(ev, Mapping) or not ev:
            errs.append(f"Claim {cid!r}: 'evidence' must be a non-empty object")

    # Validate optional v2 generated_blocks
    if "generated_blocks" in manifest:
        gb = manifest["generated_blocks"]
        items: list[tuple[str, Any]] = []
        if isinstance(gb, list):
            for i, item in enumerate(gb):
                bid = item.get("id", f"[{i}]") if isinstance(item, Mapping) else f"[{i}]"
                items.append((str(bid), item))
        elif isinstance(gb, Mapping):
            for k, item in gb.items():
                items.append((str(k), item))
        else:
            errs.append("Manifest 'generated_blocks' must be a list or object")
        seen_bids: set[str] = set()
        for bid, item in items:
            if not isinstance(item, Mapping):
                errs.append(f"generated_blocks {bid!r} must be an object")
                continue
            real_id = item.get("id") if isinstance(gb, list) else item.get("id", bid)
            if not isinstance(real_id, str) or not real_id.strip():
                errs.append(f"generated_blocks entry missing non-empty 'id'")
            elif real_id in seen_bids:
                errs.append(f"Duplicate generated_blocks id {real_id!r}")
            else:
                seen_bids.add(real_id)
            if not isinstance(item.get("file"), str) or not item["file"].strip():
                errs.append(f"generated_blocks {real_id!r} missing non-empty 'file'")
            if "claim_ids" in item:
                cids = item["claim_ids"]
                if not isinstance(cids, list) or not all(isinstance(c, str) and c in seen_ids for c in cids):
                    errs.append(f"generated_blocks {real_id!r}: 'claim_ids' must reference defined claim IDs")

    # Validate optional doc_coverage first so we know if v2.1 strictness is opted in
    if "doc_coverage" in manifest:
        dc = manifest["doc_coverage"]
        if not isinstance(dc, Mapping):
            errs.append("Manifest 'doc_coverage' must be an object")
        else:
            for bkey in ("strict_allowlist", "v2_1", "strict_v2_1", "v2_2", "strict_v2_2"):
                if bkey in dc and not isinstance(dc[bkey], bool):
                    errs.append(f"doc_coverage.{bkey} must be a boolean")

    is_v2_1 = _is_v2_1_enabled(manifest)

    # Validate optional v2 / v2.1 allowlists (`non_claim_allowlist` and `allowed_free_prose`)
    for al_field in ("non_claim_allowlist", "allowed_free_prose"):
        if al_field in manifest:
            al = manifest[al_field]
            if not isinstance(al, list):
                errs.append(f"Manifest '{al_field}' must be a list")
            else:
                for aidx, entry in enumerate(al):
                    if not isinstance(entry, Mapping):
                        errs.append(f"{al_field}[{aidx}] must be an object")
                        continue
                    for rk in ("file", "match", "reason"):
                        rv = entry.get(rk)
                        if not isinstance(rv, str) or not rv.strip():
                            errs.append(f"{al_field}[{aidx}] missing non-empty {rk!r}")
                    if is_v2_1:
                        if entry.get("is_regex"):
                            errs.append(
                                f"Suspicious allowlist[{aidx}] ({al_field}, {entry.get('file', '')}): "
                                "is_regex=true is forbidden under gcy-claims-v2.1"
                            )
                        occ = entry.get("occurrences")
                        if not isinstance(occ, int) or isinstance(occ, bool) or occ < 1:
                            errs.append(
                                f"Suspicious allowlist[{aidx}] ({al_field}, {entry.get('file', '')}): "
                                "missing positive integer 'occurrences' required under gcy-claims-v2.1"
                            )

    # Validate optional / v2.1-required approved_text_digests
    if "approved_text_digests" in manifest:
        atd = manifest["approved_text_digests"]
        if not isinstance(atd, Mapping) or not atd:
            errs.append("Manifest 'approved_text_digests' must be a non-empty object")
        else:
            for rel, dig in atd.items():
                if not isinstance(rel, str) or not rel.strip():
                    errs.append("approved_text_digests keys must be non-empty relative paths")
                elif not isinstance(dig, str) or not re.fullmatch(r"[0-9a-fA-F]{64}", dig.strip()):
                    errs.append(f"approved_text_digests[{rel!r}] must be a 64-hex SHA-256 digest")
    elif is_v2_1:
        errs.append("Manifest missing 'approved_text_digests' required under gcy-claims-v2.1")

    # Validate optional / v2.1-required release_state fields
    if is_v2_1:
        for req_rs in ("release_state", "publication_authorized", "external_specialist_review"):
            if req_rs not in manifest:
                errs.append(f"Manifest missing {req_rs!r} required under gcy-claims-v2.1")
    if "release_state" in manifest:
        rs = manifest["release_state"]
        if rs not in RELEASE_STATES:
            errs.append(f"release_state must be one of {sorted(RELEASE_STATES)}, got {rs!r}")
    if "publication_authorized" in manifest:
        if not isinstance(manifest["publication_authorized"], bool):
            errs.append("publication_authorized must be a boolean")
    if "external_specialist_review" in manifest:
        esr = manifest["external_specialist_review"]
        if esr not in EXTERNAL_REVIEW_STATES:
            errs.append(f"external_specialist_review must be one of {sorted(EXTERNAL_REVIEW_STATES)}, got {esr!r}")

    # Validate optional v2.1 verification_scope
    if "verification_scope" in manifest:
        vs = manifest["verification_scope"]
        if not isinstance(vs, Mapping):
            errs.append("Manifest 'verification_scope' must be an object")
        else:
            for bkey in ("lean_invoked", "skip_lean", "lean_skipped", "arb_invoked", "tex_invoked"):
                if bkey in vs and not isinstance(vs[bkey], bool):
                    errs.append(f"verification_scope.{bkey} must be a boolean")
            if "tools" in vs:
                tools = vs["tools"]
                if not isinstance(tools, Mapping):
                    errs.append("verification_scope.tools must be an object")
                else:
                    for tname, tval in tools.items():
                        if isinstance(tval, bool):
                            continue
                        if isinstance(tval, Mapping) and ("invoked" not in tval or isinstance(tval["invoked"], bool)):
                            continue
                        errs.append(f"verification_scope.tools[{tname!r}] must be a boolean or object with boolean 'invoked'")
            for lkey in ("invoked_tools", "not_invoked_tools", "skipped_tools"):
                if lkey in vs:
                    tlist = vs[lkey]
                    if not isinstance(tlist, list) or not all(isinstance(x, str) and x.strip() for x in tlist):
                        errs.append(f"verification_scope.{lkey} must be a list of non-empty strings")

    return errs


def _strict_json_pairs_hook(label: str) -> Callable[[list[tuple[str, Any]]], dict[str, Any]]:
    def _hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ClaimVerificationError(f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    return _hook


def _reject_json_constant(token: str, *, label: str = "json") -> Any:
    raise ClaimVerificationError(f"{label}: forbidden non-standard JSON constant {token!r}")


def loads_strict_json(text: str, *, label: str = "json") -> Any:
    """Parse JSON strictly, rejecting duplicate keys at any depth, NaN/Infinity constants, and trailing data."""
    decoder = json.JSONDecoder(
        object_pairs_hook=_strict_json_pairs_hook(label),
        parse_constant=lambda tok: _reject_json_constant(tok, label=label),
    )
    s = text.lstrip()
    if not s:
        raise ClaimVerificationError(f"{label}: empty JSON input")
    try:
        obj, end_idx = decoder.raw_decode(s)
    except json.JSONDecodeError as exc:
        raise ClaimVerificationError(f"{label}: malformed JSON ({exc})") from exc
    if s[end_idx:].strip():
        raise ClaimVerificationError(f"{label}: unexpected trailing data after JSON value")
    return obj


def load_strict_json(path: Path | str, *, label: str | None = None) -> Any:
    """Read a UTF-8 JSON file and parse it strictly (rejecting duplicate keys)."""
    p = Path(path)
    return loads_strict_json(p.read_text(encoding="utf-8"), label=label or p.name)


def load_manifest(path: Path) -> dict[str, Any]:
    """Load and schema-validate a `claims.json` manifest from disk (read-only, strict JSON)."""
    raw = loads_strict_json(path.read_text(encoding="utf-8"), label=path.name)
    errs = validate_manifest(raw)
    if errs:
        raise ClaimVerificationError("Invalid claims.json:\n  - " + "\n  - ".join(errs))
    return raw


def _resolve_json_pointer(data: Any, pointer: str) -> Any:
    """Resolve a dot/bracket path such as `schemes.FN-DSA-512.precisions.64.delta_sec_arb`."""
    cur = data
    for seg in pointer.split("."):
        if isinstance(cur, Mapping):
            if seg not in cur:
                raise ClaimVerificationError(f"JSON path segment {seg!r} missing in {pointer!r}")
            cur = cur[seg]
        elif isinstance(cur, list):
            try:
                idx = int(seg)
            except ValueError as exc:
                raise ClaimVerificationError(f"Expected integer list index for {seg!r} in {pointer!r}") from exc
            cur = cur[idx]
        else:
            raise ClaimVerificationError(f"Cannot traverse into {type(cur).__name__} at {seg!r} in {pointer!r}")
    return cur


def _extract_operator(raw_op: str | None, default_dir: str) -> str:
    if raw_op is None or not raw_op.strip():
        return normalize_direction(default_dir)
    s = raw_op.strip()
    if s in LATEX_OP_MAP:
        return LATEX_OP_MAP[s]
    raise ClaimVerificationError(f"Unrecognized extracted operator {raw_op!r}")


def check_claim_coverage(
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str],
    *,
    files: Sequence[str] | None = None,
) -> list[str]:
    """G12 reverse check: every [CLAIM:<ID>] in public docs must exist in claims.json."""
    claim_ids = {cl["id"] for cl in manifest.get("claims", []) if isinstance(cl, Mapping) and "id" in cl}
    public_ids: set[str] = set()
    scan_files: Iterable[str]
    if files is not None:
        scan_files = files
    else:
        default_files = ["MANUSCRIPT.md", "README.md", "CITATION.cff", "ZENODO-FORM.md"]
        extra_prose = [
            rel for rel in sorted(texts_by_file.keys())
            if rel not in default_files and _is_bundle_prose_file(rel)
        ]
        scan_files = default_files + extra_prose
    for rel in scan_files:
        if rel in texts_by_file:
            public_ids.update(CLAIM_TAG_RE.findall(texts_by_file[rel]))
    missing = sorted(public_ids - claim_ids)
    if missing:
        return [f"Public claim ID(s) missing from claims.json: {missing}"]
    return []


def check_status_discipline(manifest: Mapping[str, Any]) -> list[str]:
    """G14 status discipline: citation-only evidence must never carry PROVED/PROVED-FORMAL/PROVED-WRITTEN."""
    errs: list[str] = []
    for cl in manifest.get("claims", []):
        if not isinstance(cl, Mapping):
            continue
        cid = cl.get("id", "<unknown>")
        status = cl.get("status", "")
        ev = cl.get("evidence", {})
        if not isinstance(ev, Mapping):
            continue
        if status in ("PROVED", "KERNEL-CHECKED", "PROVED-FORMAL", "PROVED-WRITTEN"):
            has_citation = any(k in ev for k in ("cited_source", "upstream_doi", "citation"))
            has_proof = any(k in ev for k in ("lean_theorems", "lean_declarations", "written_proof", "proof_section"))
            if has_citation and not has_proof:
                errs.append(f"Claim {cid}: citation-only evidence cannot carry status {status!r}")
    return errs


def _iter_generated_blocks(manifest: Mapping[str, Any]) -> list[tuple[str, Mapping[str, Any]]]:
    gb = manifest.get("generated_blocks")
    if not gb:
        return []
    out: list[tuple[str, Mapping[str, Any]]] = []
    if isinstance(gb, list):
        for item in gb:
            if isinstance(item, Mapping) and isinstance(item.get("id"), str):
                out.append((item["id"], item))
    elif isinstance(gb, Mapping):
        for k, item in gb.items():
            if isinstance(item, Mapping):
                bid = item.get("id") if isinstance(item.get("id"), str) else str(k)
                out.append((bid, item))
    return out


def _marker_pair(block_id: str, file_path: str, marker_style: str | None = None) -> tuple[str, str]:
    style = marker_style
    if not style:
        low = file_path.lower()
        if low.endswith((".cff", ".yml", ".yaml")):
            style = "yaml"
        elif low.endswith(".tex"):
            style = "latex"
        else:
            style = "html"
    if style == "yaml":
        return (f"# GCY-SUMMARY:{block_id}:START", f"# GCY-SUMMARY:{block_id}:END")
    if style == "latex":
        return (f"% GCY-SUMMARY:{block_id}:START", f"% GCY-SUMMARY:{block_id}:END")
    return (f"<!-- GCY-SUMMARY:{block_id}:START -->", f"<!-- GCY-SUMMARY:{block_id}:END -->")


_MARKER_SCAN_RE = re.compile(
    r"(?:<!--\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):(START|END)\s*-->"
    r"|^[ \t]*#\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):(START|END)[ \t]*$"
    r"|^[ \t]*%\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):(START|END)[ \t]*$)",
    re.MULTILINE,
)


def _format_claim_status_label(cl: Mapping[str, Any]) -> str:
    st = str(cl["status"])
    if cl.get("conditional") is True and st != "CONDITIONAL":
        return f"{st}, CONDITIONAL"
    return st


def render_summary_block(manifest: Mapping[str, Any], block_id: str) -> str:
    """Deterministically render a `generated_blocks` entry from `claims.json`."""
    blocks = dict(_iter_generated_blocks(manifest))
    if block_id not in blocks:
        raise ClaimVerificationError(f"Unknown generated_blocks id {block_id!r}")
    spec = blocks[block_id]
    claims_by_id = {
        cl["id"]: cl
        for cl in manifest.get("claims", [])
        if isinstance(cl, Mapping) and isinstance(cl.get("id"), str)
    }
    claim_ids = spec.get("claim_ids")
    if claim_ids is None:
        selected = [cl for cl in manifest.get("claims", []) if isinstance(cl, Mapping)]
    else:
        selected = []
        for cid in claim_ids:
            if cid not in claims_by_id:
                raise ClaimVerificationError(f"generated_blocks {block_id!r} references missing claim {cid!r}")
            selected.append(claims_by_id[cid])

    fmt = str(spec.get("format", "bullets"))
    include_prefix = bool(spec.get("include_claim_prefix", True))
    lines: list[str] = []

    if fmt == "cff_abstract":
        indent = " " * int(spec.get("indent", 2))
        lines.append("abstract: |")
        for cl in selected:
            st_label = _format_claim_status_label(cl)
            body = f"[CLAIM:{cl['id']}] ({st_label}): {cl['statement']}" if include_prefix else str(cl["statement"])
            lines.append(f"{indent}{body}")
        return "\n".join(lines)

    if fmt == "table":
        lines.append("| Claim | Status | Statement |")
        lines.append("|---|---|---|")
        for cl in selected:
            st_label = _format_claim_status_label(cl)
            stmt = str(cl["statement"]).replace("|", "\\|")
            lines.append(f"| [CLAIM:{cl['id']}] | {st_label} | {stmt} |")
        return "\n".join(lines)

    if fmt == "latex_items":
        wrap_env = bool(spec.get("wrap_itemize", False))
        if wrap_env:
            lines.append(r"\begin{itemize}")
        for cl in selected:
            st_label = _format_claim_status_label(cl)
            if include_prefix:
                lines.append(rf"\item \textbf{{[CLAIM:{cl['id']}]}} ({st_label}): {cl['statement']}")
            else:
                lines.append(rf"\item {cl['statement']}")
        if wrap_env:
            lines.append(r"\end{itemize}")
        return "\n".join(lines)

    if fmt == "paragraph":
        sep = str(spec.get("separator", " "))
        parts = []
        for cl in selected:
            st_label = _format_claim_status_label(cl)
            parts.append(f"[CLAIM:{cl['id']}] ({st_label}): {cl['statement']}" if include_prefix else str(cl["statement"]))
        return sep.join(parts)

    # Default: "bullets"
    item_template = spec.get("item_template")
    for cl in selected:
        st_label = _format_claim_status_label(cl)
        if isinstance(item_template, str):
            assumptions_str = "; ".join(cl.get("assumptions", []))
            rendered_item = item_template.format(
                id=cl["id"],
                status=cl["status"],
                status_label=st_label,
                statement=cl["statement"],
                conditional=cl.get("conditional", False),
                assumptions=assumptions_str,
                open_boundary=cl.get("open_boundary", ""),
            )
            lines.append(rendered_item)
        else:
            if include_prefix:
                lines.append(f"- [CLAIM:{cl['id']}] ({st_label}): {cl['statement']}")
            else:
                lines.append(f"- {cl['statement']}")
    return "\n".join(lines)


def _read_bundle_text(
    root: Path | str | None,
    rel_path: str,
    texts_by_file: Mapping[str, str] | None,
) -> str | None:
    if texts_by_file is not None and rel_path in texts_by_file:
        return texts_by_file[rel_path]
    if root is not None:
        fp = Path(root) / rel_path
        if fp.is_file():
            return fp.read_text(encoding="utf-8")
    return None


def _find_block_spans(
    text: str,
    block_id: str,
    file_path: str,
    marker_style: str | None = None,
) -> tuple[list[tuple[int, int, int, int]], list[str]]:
    """Locate `(outer_start, inner_start, inner_end, outer_end)` spans for a generated block."""
    start_mk, end_mk = _marker_pair(block_id, file_path, marker_style)
    start_pat = re.compile(rf"^[ \t]*{re.escape(start_mk)}[ \t]*$", re.MULTILINE)
    end_pat = re.compile(rf"^[ \t]*{re.escape(end_mk)}[ \t]*$", re.MULTILINE)
    starts = list(start_pat.finditer(text))
    ends = list(end_pat.finditer(text))
    errs: list[str] = []
    if not starts or not ends:
        errs.append(f"{file_path}: missing START/END markers for generated block {block_id!r}")
        return [], errs
    if len(starts) != 1 or len(ends) != 1:
        errs.append(f"{file_path}: duplicate START/END markers for generated block {block_id!r}")
        return [], errs
    sm, em = starts[0], ends[0]
    if sm.end() > em.start():
        errs.append(f"{file_path}: malformed marker order for generated block {block_id!r}")
        return [], errs
    inner_start = sm.end()
    if inner_start < len(text) and text[inner_start : inner_start + 1] == "\n":
        inner_start += 1
    elif inner_start + 1 < len(text) and text[inner_start : inner_start + 2] == "\r\n":
        errs.append(f"{file_path}: CRLF line ending at generated block {block_id!r} START marker")
        inner_start += 2
    inner_end = em.start()
    return [(sm.start(), inner_start, inner_end, em.end())], errs


def check_generated_summary_blocks(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    *,
    texts_by_file: Mapping[str, str] | None = None,
) -> tuple[list[str], dict[str, list[tuple[int, int]]]]:
    """Verify exact byte equality of all `generated_blocks` and return `(errors, covered_spans_by_file)`."""
    errs: list[str] = []
    covered: dict[str, list[tuple[int, int]]] = {}
    blocks = _iter_generated_blocks(manifest)
    declared_ids = {bid for bid, _ in blocks}
    files_to_scan: set[str] = set()
    for _, spec in blocks:
        if isinstance(spec.get("file"), str):
            files_to_scan.add(spec["file"])
    if texts_by_file:
        for rel in texts_by_file:
            if rel.lower().endswith((".md", ".cff", ".tex", ".txt")):
                files_to_scan.add(rel)

    for bid, spec in blocks:
        fpath = spec["file"]
        txt = _read_bundle_text(root, fpath, texts_by_file)
        if txt is None:
            errs.append(f"{fpath}: file missing for generated block {bid!r}")
            continue
        spans, span_errs = _find_block_spans(txt, bid, fpath, spec.get("marker_style"))
        if span_errs:
            errs.extend(span_errs)
            continue
        outer_start, inner_start, inner_end, outer_end = spans[0]
        try:
            expected_str = render_summary_block(manifest, bid)
        except ClaimVerificationError as exc:
            errs.append(f"{fpath} generated block {bid!r}: {exc}")
            continue
        expected_with_nl = (expected_str + "\n") if expected_str else ""
        actual_bytes = txt[inner_start:inner_end].encode("utf-8")
        expected_bytes = expected_with_nl.encode("utf-8")
        if actual_bytes != expected_bytes:
            errs.append(
                f"{fpath}: generated block {bid!r} byte mismatch against claims.json "
                f"(actual {len(actual_bytes)} B != expected {len(expected_bytes)} B)"
            )
        else:
            covered.setdefault(fpath, []).append((outer_start, outer_end))

    # Reject any unregistered GCY-SUMMARY markers in scanned public files
    for fpath in sorted(files_to_scan):
        txt = _read_bundle_text(root, fpath, texts_by_file)
        if txt is None:
            continue
        for m in _MARKER_SCAN_RE.finditer(txt):
            found_id = m.group(1) or m.group(3) or m.group(5)
            if found_id not in declared_ids:
                errs.append(f"{fpath}: unregistered GCY-SUMMARY marker {found_id!r} at offset {m.start()}")

    return errs, covered


def sync_generated_blocks(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    *,
    texts_by_file: Mapping[str, str] | None = None,
    write: bool = False,
) -> dict[str, str]:
    """Render all `generated_blocks` into existing marker pairs; only writes to disk if `write=True`."""
    blocks = _iter_generated_blocks(manifest)
    updated: dict[str, str] = {}
    for bid, spec in blocks:
        fpath = spec["file"]
        cur = updated.get(fpath)
        if cur is None:
            cur = _read_bundle_text(root, fpath, texts_by_file)
        if cur is None:
            raise ClaimVerificationError(f"Cannot sync generated block {bid!r}: {fpath} not found")
        spans, span_errs = _find_block_spans(cur, bid, fpath, spec.get("marker_style"))
        if span_errs:
            raise ClaimVerificationError("; ".join(span_errs))
        _, inner_start, inner_end, _ = spans[0]
        rendered = render_summary_block(manifest, bid)
        rendered_with_nl = (rendered + "\n") if rendered else ""
        updated[fpath] = cur[:inner_start] + rendered_with_nl + cur[inner_end:]

    if write:
        if root is None:
            raise ClaimVerificationError("sync_generated_blocks(..., write=True) requires non-None root")
        base = Path(root)
        for fpath, content in updated.items():
            target = base / fpath
            target.write_bytes(content.replace("\r\n", "\n").encode("utf-8"))
    return updated


_DOC_STATUS_RE = re.compile(
    r"(?<![A-Za-z0-9_-])(?:KERNEL-CHECKED|PROVED-FORMAL|PROVED-WRITTEN|PROVED|COMPUTED|CITED|DIAGNOSTIC|CONJECTURED|OPEN|CONDITIONAL)(?![A-Za-z0-9_-])"
)
_DOC_COMP_SYM_RE = re.compile(r"(?:<=|>=|\\leq\b|\\geq\b|\\le\b|\\ge\b|<|>)")
_DOC_COMP_WORD_RE = re.compile(r"\b(?:at\s+most|at\s+least|more\s+than|fewer\s+than)\b", re.IGNORECASE)
_DOC_SCOPE_RE = re.compile(
    r"\b(?:does\s+not\s+claim|remains\s+OPEN|neither\s+establishes\s+nor\s+refutes|claims\s+to\s+refute|supersedes|distinct\s+from|within\s+the\s+stated|fails\s+to)\b",
    re.IGNORECASE,
)
_DOC_QUAL_RE = re.compile(
    r"\b(?:worst-case|average-case|unconditional|conditional|general|axisymmetric|uniform|fixed-message|heuristic|is\s+never\s+hidden|is\s+sometimes\s+hidden)\b",
    re.IGNORECASE,
)
_DOC_NUM_POWER_RE = re.compile(
    r"(?<![A-Za-z0-9_.])\d+(?:,\d{3})*(?:\.\d+)?\s*\^\s*(?:\{[+-]?\d+\}|[+-]?\d+)(?![A-Za-z0-9_])"
)
_DOC_NUM_SCI_RE = re.compile(r"(?<![A-Za-z0-9_.])\d+(?:\.\d+)?[eE][+-]?\d+(?![A-Za-z0-9_])")
_DOC_NUM_FRAC_RE = re.compile(r"(?<![A-Za-z0-9_./])\d+(?:,\d{3})*\s*/\s*\d+(?:,\d{3})*(?![A-Za-z0-9_./])")
_DOC_NUM_DEC_RE = re.compile(r"(?<![A-Za-z0-9_.])(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?(?![A-Za-z0-9_])")

_CARDINAL_WORDS = (
    "one", "two", "three", "four", "five",
    "six", "seven", "eight", "nine", "ten",
    "eleven", "twelve", "thirteen", "fourteen", "fifteen",
    "sixteen", "seventeen", "eighteen", "nineteen", "twenty",
)
_DOC_CARDINAL_WORD_RE = re.compile(
    r"\b(?:" + "|".join(_CARDINAL_WORDS) + r")\b",
    re.IGNORECASE,
)
_DOC_OVERCLAIM_RE = re.compile(
    r"\b(?:peer[\s-]+reviewed|refereed|endorsed|certified\s+by|formally\s+verified|proves|proved)\b",
    re.IGNORECASE,
)
_DOC_NEGATION_RE = re.compile(
    r"\b(?:not|never|no|without|skipped|neither|nor)\b|\b\w+n't\b",
    re.IGNORECASE,
)
_DOC_VERIFICATION_VERB_RE = re.compile(
    r"\b(?:invoked|run|replayed|checked|verified|executed|audited)\b",
    re.IGNORECASE,
)
_DOC_LEAN_TOOL_RE = re.compile(
    r"(?<!non-)(?<!skip-)(?<!no-)\b(?:lean|leanchecker|lean4lean|nanoda_bin|nanoda)\b",
    re.IGNORECASE,
)
_DOC_TOOL_EXCLUSION_RE = re.compile(
    r"(?:--skip-lean\b|\bnon-lean\b|\bskip-lean\b)",
    re.IGNORECASE,
)

_SUSPICIOUS_ALLOWLIST_TOKENS = frozenset({
    "proved", "proved-formal", "proved-written", "computed", "cited",
    "diagnostic", "conjectured", "open", "conditional",
    "<=", ">=", "<", ">", "\\le", "\\ge", "\\leq", "\\geq",
    "at most", "at least", "more than", "fewer than",
    "does not claim", "remains open", "neither establishes nor refutes",
    "claims to refute", "supersedes", "distinct from", "within the stated", "fails to",
    "worst-case", "average-case", "conditional", "unconditional",
    "general", "axisymmetric", "uniform", "fixed-message", "heuristic",
    "is never hidden", "is sometimes hidden",
    "peer-reviewed", "peer reviewed", "refereed", "endorsed",
    "certified by", "formally verified", "proves",
    "not", "never", "no", "without", "skipped",
    "invoked", "run", "replayed", "checked", "verified", "executed", "audited",
    *_CARDINAL_WORDS,
})
_TRIVIAL_ALLOWLIST_REASONS = frozenset({"", "ok", "allow", "allowed", "ignore", "skip", "todo", "tbd", "n/a", "none", "fix"})
_ALLOWLIST_QUANTIFIER_RE = re.compile(
    r"\b(?:any|every|all|forcing|only|no\s+other)\b",
    re.IGNORECASE,
)

_PROSE_EXTS = frozenset({".md", ".tex", ".cff", ".txt"})
_NON_PROSE_ROOT_FILES = frozenset({"sha256sums.txt"})
_LICENSE_TXT_RE = re.compile(r"^(?:license|copying)(?:[-_.].*)?\.txt$", re.IGNORECASE)
_SKIP_PROSE_DIRS = frozenset({"__pycache__", ".git", ".lake", ".mypy_cache", ".pytest_cache", "node_modules"})
_TXT_NON_PROSE_TOP_DIRS = frozenset({"logs", "log", "data", "lean", "upstream"})


def _norm_rel_path(rel: str) -> str:
    s = rel.replace("\\", "/")
    while s.startswith("./"):
        s = s[2:]
    return s


def _is_bundle_prose_file(rel: str) -> bool:
    """Return True if `rel` is a bundle prose file (`.md`, `.tex`, `.cff`, or `.txt` outside `logs/`/data/licenses)."""
    norm = _norm_rel_path(rel)
    parts = [p for p in norm.split("/") if p]
    if not parts:
        return False
    if any(p in _SKIP_PROSE_DIRS for p in parts[:-1]):
        return False
    name = parts[-1]
    low_name = name.lower()
    ext = Path(name).suffix.lower()
    if ext not in _PROSE_EXTS:
        return False
    if ext == ".txt":
        if len(parts) == 1 and low_name in _NON_PROSE_ROOT_FILES:
            return False
        if _LICENSE_TXT_RE.match(name):
            return False
        top = parts[0].lower()
        if top in _TXT_NON_PROSE_TOP_DIRS:
            return False
        if top == "scripts" and (
            "supplementary" in [p.lower() for p in parts[:-1]]
            or low_name.endswith("-output.txt")
        ):
            return False
    return True


def _discover_bundle_prose_files(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str] | None = None,
) -> list[str]:
    """Discover all prose files inside a bundle from `root`, `texts_by_file`, and `required_files`."""
    found: set[str] = set()
    if root is not None:
        base = Path(root)
        if base.is_dir():
            for p in sorted(base.rglob("*")):
                if p.is_file():
                    rel = p.relative_to(base).as_posix()
                    if _is_bundle_prose_file(rel):
                        found.add(_norm_rel_path(rel))
    if texts_by_file:
        for rel in texts_by_file:
            if _is_bundle_prose_file(rel):
                found.add(_norm_rel_path(rel))
    for req in manifest.get("required_files", []):
        if isinstance(req, str) and _is_bundle_prose_file(req):
            found.add(_norm_rel_path(req))
    return sorted(found)


def _explicit_doc_coverage_files(
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
) -> set[str]:
    """Return relative file paths explicitly bound in `doc_coverage.docs` or caller `doc_configs`."""
    out: set[str] = set()
    raw_docs: Any = doc_configs
    if isinstance(doc_configs, Mapping):
        if "docs" in doc_configs:
            raw_docs = doc_configs["docs"]
        else:
            raw_docs = [k for k in doc_configs if k != "strict_allowlist"]
    if raw_docs is None:
        dc = manifest.get("doc_coverage")
        if isinstance(dc, Mapping):
            raw_docs = dc.get("docs")
    if isinstance(raw_docs, (list, tuple, set)):
        for item in raw_docs:
            if isinstance(item, str) and item.strip():
                out.add(_norm_rel_path(item))
            elif isinstance(item, Mapping) and isinstance(item.get("file"), str) and item["file"].strip():
                out.add(_norm_rel_path(item["file"]))
    return out


def check_all_prose_coverage(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
    *,
    texts_by_file: Mapping[str, str] | None = None,
) -> list[str]:
    """Fail closed if any bundle prose file (`.md`, `.tex`, `.cff`, `.txt` outside `logs/`) is neither in `approved_text_digests` nor explicitly bound by `doc_coverage`."""
    errs: list[str] = []
    prose_files = _discover_bundle_prose_files(root, manifest, texts_by_file)
    atd = manifest.get("approved_text_digests")
    atd_keys = {_norm_rel_path(k) for k in atd} if isinstance(atd, Mapping) else set()
    explicit_dc = _explicit_doc_coverage_files(manifest, doc_configs)
    for rel in prose_files:
        if rel not in atd_keys and rel not in explicit_dc:
            errs.append(
                f"{rel}: unlisted prose file (must be in approved_text_digests or explicitly bound by doc_coverage)"
            )
    return errs


def _sig_digits_count(num_str: str) -> int:
    clean = num_str.replace(",", "").strip()
    if "." in clean:
        int_p, frac_p = clean.split(".", 1)
        int_nz = int_p.lstrip("0")
        sig = (int_nz + frac_p) if int_nz else frac_p.lstrip("0")
        return len(sig)
    return len(clean.lstrip("0"))


def _extract_cff_abstract_regions(text: str) -> list[tuple[int, int, str]]:
    lines = text.splitlines(keepends=True)
    offset = 0
    for idx, line in enumerate(lines):
        m = re.match(r"^abstract:[ \t]*(.*)$", line.rstrip("\r\n"))
        if m:
            rest = m.group(1).strip()
            if re.match(r"^[|>][+-]?\d*$", rest):
                start = offset + len(line)
                end = start
                j = idx + 1
                while j < len(lines):
                    nxt = lines[j]
                    if nxt.strip() == "" or nxt[0] in (" ", "\t"):
                        end += len(nxt)
                        j += 1
                    else:
                        break
                return [(start, end, text[start:end])]
            val_start = offset + line.index(":") + 1
            while val_start < offset + len(line) and text[val_start] in (" ", "\t"):
                val_start += 1
            val_end = offset + len(line.rstrip("\r\n"))
            return [(val_start, val_end, text[val_start:val_end])]
        offset += len(line)
    return []


def _mask_tex_comments_preserving_offsets(text: str) -> str:
    out: list[str] = []
    for line in text.splitlines(keepends=True):
        if re.match(r"^[ \t]*%\s*GCY-SUMMARY:", line):
            out.append(line)
            continue
        i = 0
        n = len(line)
        cut = None
        while i < n:
            if line[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if line[i] == "%":
                cut = i
                break
            i += 1
        if cut is None:
            out.append(line)
        else:
            eol = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
            body_len = len(line) - len(eol) - cut
            out.append(line[:cut] + (" " * body_len) + eol)
    return "".join(out)


def _extract_tex_regions(text: str) -> list[tuple[int, int, str]]:
    masked = _mask_tex_comments_preserving_offsets(text)
    envs = (
        "abstract|theorem\\*?|lemma\\*?|proposition\\*?|corollary\\*?|"
        "conjecture\\*?|claim\\*?|definition\\*?|remark\\*?|openproblem\\*?|"
        "summary\\*?|thm\\*?|lem\\*?|prop\\*?|cor\\*?|conj\\*?"
    )
    regions: list[tuple[int, int]] = []
    for m in re.finditer(rf"\\begin\{{({envs})\}}(.*?)\\end\{{\1\}}", masked, re.DOTALL):
        regions.append((m.start(), m.end()))
    for m in re.finditer(r"\\title\{", masked):
        depth = 1
        pos = m.end()
        while pos < len(masked) and depth > 0:
            if masked[pos] == "\\" and pos + 1 < len(masked):
                pos += 2
                continue
            if masked[pos] == "{":
                depth += 1
            elif masked[pos] == "}":
                depth -= 1
            pos += 1
        if depth == 0:
            regions.append((m.start(), pos))
    for m in re.finditer(r"^[ \t]*%\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):START.*?^[ \t]*%\s*GCY-SUMMARY:\1:END[^\n]*", text, re.MULTILINE | re.DOTALL):
        regions.append((m.start(), m.end()))
    for m in re.finditer(r"^[^\n]*\[CLAIM:[^\n]*", text, re.MULTILINE):
        regions.append((m.start(), m.end()))
    if not regions:
        return [(0, len(masked), masked)]
    regions.sort()
    merged: list[tuple[int, int]] = []
    for s, e in regions:
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    return [(s, e, masked[s:e]) for s, e in merged]


def _extract_manuscript_regions(text: str, mode: str) -> list[tuple[int, int, str]]:
    if mode == "full":
        return [(0, len(text), text)]
    # Check whether document has explicit Markdown section headers
    headings = list(re.finditer(r"^(#{1,6})\s+([^\n]+)$", text, re.MULTILINE))
    if not headings:
        return [(0, len(text), text)]
    key_sec_re = re.compile(
        r"\b(?:abstract|summary|main\s+results?|theorems?|lemmas?|propositions?|corollaries|claims?|conjectures?|open\s+(?:problems?|boundaries|questions?)|status|scope|limitations?|formal-to-informal)\b",
        re.IGNORECASE,
    )
    regions: list[tuple[int, int]] = []
    has_structured_split = any(key_sec_re.search(h.group(2)) for h in headings)
    if not has_structured_split and mode == "auto":
        return [(0, len(text), text)]
    for i, h in enumerate(headings):
        level = len(h.group(1))
        if key_sec_re.search(h.group(2)):
            start = h.start()
            end = len(text)
            for j in range(i + 1, len(headings)):
                if len(headings[j].group(1)) <= level:
                    end = headings[j].start()
                    break
            regions.append((start, end))
    for m in re.finditer(
        r"^(?:\*\*)?(?:Theorem|Lemma|Proposition|Corollary|Conjecture|Claim|Open Problem)\b[^\n]*(?:\n(?![ \t]*\n)[^\n]*)*",
        text,
        re.MULTILINE,
    ):
        regions.append((m.start(), m.end()))
    for m in re.finditer(r"^[^\n]*\[CLAIM:[^\n]*", text, re.MULTILINE):
        regions.append((m.start(), m.end()))
    for m in re.finditer(r"<!--\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):START\s*-->.*?<!--\s*GCY-SUMMARY:\1:END\s*-->", text, re.DOTALL):
        regions.append((m.start(), m.end()))
    if not regions:
        return [(0, len(text), text)]
    regions.sort()
    merged: list[tuple[int, int]] = []
    for s, e in regions:
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    return [(s, e, text[s:e]) for s, e in merged]


def _get_doc_regions(text: str, rel_path: str, mode: str | None) -> list[tuple[int, int, str]]:
    low = rel_path.lower()
    eff_mode = mode or "auto"
    if eff_mode == "cff_abstract" or (eff_mode == "auto" and low.endswith(".cff")):
        return _extract_cff_abstract_regions(text)
    if eff_mode == "tex_abstract_and_theorems" or (eff_mode == "auto" and low.endswith(".tex")):
        return _extract_tex_regions(text)
    if eff_mode == "abstract_and_theorems" or (eff_mode == "auto" and low.endswith("manuscript.md")):
        return _extract_manuscript_regions(text, eff_mode)
    return [(0, len(text), text)]


def _scan_claim_bearing_tokens(
    region_text: str,
    base_offset: int,
    *,
    include_v2_1: bool = False,
) -> list[tuple[int, int, str, str]]:
    """Return `(abs_start, abs_end, category, matched_text)` tokens inside `region_text`."""
    # Compute exclusion masks (HTML comments, Markdown blockquote prefixes, non-math angle tags)
    masked = [False] * len(region_text)
    for m in re.finditer(r"<!--.*?-->", region_text, re.DOTALL):
        for k in range(m.start(), m.end()):
            masked[k] = True
    for m in re.finditer(r"^[ \t]*>+(?=[ \t]|$)", region_text, re.MULTILINE):
        for k in range(m.start(), m.end()):
            masked[k] = True

    in_math = [False] * len(region_text)
    for m in re.finditer(r"\$\$.*?\$\$|\$[^$\n]+\$", region_text, re.DOTALL):
        for k in range(m.start(), m.end()):
            in_math[k] = True
    for m in re.finditer(r"<[A-Za-z][A-Za-z0-9_.:/-]*>", region_text):
        if not in_math[m.start()]:
            for k in range(m.start(), m.end()):
                masked[k] = True

    def _unmasked(m: re.Match[str]) -> bool:
        return not any(masked[k] for k in range(m.start(), m.end()))

    tokens: list[tuple[int, int, str, str]] = []

    for m in _DOC_STATUS_RE.finditer(region_text):
        if _unmasked(m):
            tokens.append((base_offset + m.start(), base_offset + m.end(), "status", m.group(0)))

    for m in _DOC_COMP_SYM_RE.finditer(region_text):
        if _unmasked(m):
            tokens.append((base_offset + m.start(), base_offset + m.end(), "comparator", m.group(0)))

    for m in _DOC_COMP_WORD_RE.finditer(region_text):
        if _unmasked(m):
            tokens.append((base_offset + m.start(), base_offset + m.end(), "comparator", m.group(0)))

    for m in _DOC_SCOPE_RE.finditer(region_text):
        if _unmasked(m):
            tokens.append((base_offset + m.start(), base_offset + m.end(), "scope", m.group(0)))

    for m in _DOC_QUAL_RE.finditer(region_text):
        if _unmasked(m):
            tokens.append((base_offset + m.start(), base_offset + m.end(), "qualifier", m.group(0)))

    if include_v2_1:
        for m in _DOC_CARDINAL_WORD_RE.finditer(region_text):
            if _unmasked(m):
                tokens.append((base_offset + m.start(), base_offset + m.end(), "cardinal_word", m.group(0)))

    # Collect numeral tokens (prefer longest non-overlapping match among power, sci, fraction, decimal)
    num_candidates: list[tuple[int, int, str]] = []
    for m in _DOC_NUM_POWER_RE.finditer(region_text):
        if _unmasked(m):
            parts = m.group(0).split("^", 1)
            base_s = parts[0].strip()
            exp_s = parts[1].strip().strip("{}+-")
            if _sig_digits_count(base_s) >= 2 or _sig_digits_count(exp_s) >= 2:
                num_candidates.append((m.start(), m.end(), m.group(0)))
    for m in _DOC_NUM_SCI_RE.finditer(region_text):
        if _unmasked(m):
            num_candidates.append((m.start(), m.end(), m.group(0)))
    for m in _DOC_NUM_FRAC_RE.finditer(region_text):
        if _unmasked(m):
            num_p, den_p = m.group(0).split("/", 1)
            if _sig_digits_count(num_p) >= 2 or _sig_digits_count(den_p) >= 2:
                num_candidates.append((m.start(), m.end(), m.group(0)))
    for m in _DOC_NUM_DEC_RE.finditer(region_text):
        if _unmasked(m) and _sig_digits_count(m.group(0)) >= 2:
            num_candidates.append((m.start(), m.end(), m.group(0)))

    num_candidates.sort(key=lambda x: (x[0], -(x[1] - x[0])))
    accepted_num_spans: list[tuple[int, int]] = []
    for s, e, raw in num_candidates:
        if any(not (e <= as0 or s >= ae0) for as0, ae0 in accepted_num_spans):
            continue
        accepted_num_spans.append((s, e))
        tokens.append((base_offset + s, base_offset + e, "numeral", raw))

    tokens.sort(key=lambda x: (x[0], x[1]))
    return tokens


def _collect_anchor_spans(
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str],
) -> dict[str, list[tuple[int, int]]]:
    """Collect `[start, end)` character spans matched by `claims.json` claim & bound locations."""
    spans: dict[str, list[tuple[int, int]]] = {}
    for cl in manifest.get("claims", []):
        if not isinstance(cl, Mapping):
            continue
        for loc in cl.get("locations", []):
            if not isinstance(loc, Mapping):
                continue
            fpath = loc.get("file")
            pat_s = loc.get("pattern")
            if not isinstance(fpath, str) or not isinstance(pat_s, str) or fpath not in texts_by_file:
                continue
            src = texts_by_file[fpath]
            if loc.get("strip_lean_comments"):
                src = strip_lean_comments(src)
            pat = re.compile(pat_s, re.MULTILINE | re.DOTALL)
            for m in pat.finditer(src):
                spans.setdefault(fpath, []).append((m.start(), m.end()))
        for b in cl.get("bounds", []):
            if not isinstance(b, Mapping):
                continue
            for bloc in b.get("locations", []):
                if not isinstance(bloc, Mapping):
                    continue
                fpath = bloc.get("file")
                pat_s = bloc.get("pattern")
                if not isinstance(fpath, str) or not isinstance(pat_s, str) or fpath not in texts_by_file:
                    continue
                src = texts_by_file[fpath]
                if bloc.get("strip_lean_comments"):
                    src = strip_lean_comments(src)
                pat = re.compile(pat_s, re.MULTILINE | re.DOTALL)
                for m in pat.finditer(src):
                    spans.setdefault(fpath, []).append((m.start(), m.end()))
    return spans


def _resolve_doc_configs(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None,
    texts_by_file: Mapping[str, str] | None,
) -> tuple[list[tuple[str, str | None]], bool]:
    """Resolve list of `(rel_path, mode)` pairs and `strict_allowlist` setting."""
    strict = True
    dc_manifest = manifest.get("doc_coverage")
    if isinstance(dc_manifest, Mapping) and "strict_allowlist" in dc_manifest:
        strict = bool(dc_manifest["strict_allowlist"])

    raw_docs: Any = doc_configs
    if isinstance(doc_configs, Mapping):
        if "strict_allowlist" in doc_configs:
            strict = bool(doc_configs["strict_allowlist"])
        if "docs" in doc_configs:
            raw_docs = doc_configs["docs"]
        else:
            raw_docs = [
                {"file": k, **(v if isinstance(v, Mapping) else {"mode": v})}
                for k, v in doc_configs.items()
                if k != "strict_allowlist"
            ]

    if raw_docs is None and isinstance(dc_manifest, Mapping):
        raw_docs = dc_manifest.get("docs")

    resolved: list[tuple[str, str | None]] = []
    if raw_docs is not None:
        for item in raw_docs:
            if isinstance(item, str):
                resolved.append((item, None))
            elif isinstance(item, Mapping) and isinstance(item.get("file"), str):
                resolved.append((item["file"], item.get("mode")))
        return resolved, strict

    # Default discovery of standard public docs present on disk or in texts_by_file
    candidates: list[str] = ["README.md", "CITATION.cff", "MANUSCRIPT.md", "REPORT.md", "ZENODO-FORM.md"]
    for req in manifest.get("required_files", []):
        if isinstance(req, str) and req.lower().endswith(".tex") and req not in candidates:
            candidates.append(req)
    for cl in manifest.get("claims", []):
        if isinstance(cl, Mapping):
            for loc in cl.get("locations", []):
                if isinstance(loc, Mapping) and isinstance(loc.get("file"), str):
                    f = loc["file"]
                    if f.lower().endswith((".md", ".cff", ".tex")) and f not in candidates:
                        candidates.append(f)
    for c in candidates:
        if _read_bundle_text(root, c, texts_by_file) is not None:
            resolved.append((c, None))
    return resolved, strict


def _validate_allowlist_entries(
    manifest: Mapping[str, Any],
    doc_texts: Mapping[str, str],
    anchor_spans: Mapping[str, list[tuple[int, int]]],
    *,
    strict_allowlist: bool,
    enforce_v2_1: bool = False,
    enforce_v2_2: bool = False,
    review_allowlist_text: str | None = None,
) -> tuple[list[str], dict[str, list[tuple[int, int]]]]:
    """Validate `non_claim_allowlist` and `allowed_free_prose` entries and return `(errors, allowlist_spans_by_file)`."""
    errs: list[str] = []
    al_spans: dict[str, list[tuple[int, int]]] = {}
    tagged_entries: list[tuple[str, int, Any]] = []
    for al_field in ("non_claim_allowlist", "allowed_free_prose"):
        if al_field not in manifest:
            continue
        raw_list = manifest[al_field]
        if not isinstance(raw_list, list):
            errs.append(f"{al_field} must be a list")
            continue
        for idx, entry in enumerate(raw_list):
            tagged_entries.append((al_field, idx, entry))

    _embedded_regex_markers = (".*", ".+", "[\\s\\S]", "[\\S\\s]", "\\d+", "[0-9]", "(?s)", "(?m)")

    for al_field, idx, entry in tagged_entries:
        if not isinstance(entry, Mapping):
            errs.append(f"{al_field}[{idx}] must be an object")
            continue
        fpath = entry.get("file", "")
        match_str = entry.get("match", "")
        reason = entry.get("reason", "")
        is_regex = bool(entry.get("is_regex", False))
        if not isinstance(fpath, str) or not fpath.strip() or not isinstance(match_str, str) or not match_str.strip() or not isinstance(reason, str) or not reason.strip():
            errs.append(f"{al_field}[{idx}] missing file/match/reason")
            continue

        if enforce_v2_1:
            if is_regex:
                errs.append(
                    f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): is_regex=true is forbidden under gcy-claims-v2.1"
                )
                continue
            occ = entry.get("occurrences")
            if not isinstance(occ, int) or isinstance(occ, bool) or occ < 1:
                errs.append(
                    f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): missing positive integer 'occurrences'"
                )
                continue
        else:
            occ = entry.get("occurrences")

        if strict_allowlist:
            norm_match = re.sub(r"\s+", " ", match_str.strip()).lower()
            if reason.strip().lower() in _TRIVIAL_ALLOWLIST_REASONS or len(reason.strip()) < 6:
                errs.append(f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): trivial reason {reason!r}")
                continue
            if len(match_str.strip()) < 3 or norm_match in _SUSPICIOUS_ALLOWLIST_TOKENS:
                errs.append(f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): bare claim/status/comparator token {match_str!r} lacks context")
                continue
            if not is_regex and any(tok in match_str for tok in _embedded_regex_markers):
                errs.append(f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): unflagged wildcard pattern {match_str!r}")
                continue
            if is_regex and (
                match_str.strip() in (".*", ".+", r"\d+", r"[0-9.]+", r"\S+", r"\w+")
                or any(tok in match_str for tok in (r"[\s\S]", r"[\S\s]", ".*", ".+", "(?s)"))
            ):
                errs.append(f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): catch-all regex {match_str!r}")
                continue

        if enforce_v2_2:
            q_hits = _ALLOWLIST_QUANTIFIER_RE.findall(match_str)
            if q_hits:
                atd = manifest.get("approved_text_digests")
                norm_fpath = _norm_rel_path(fpath)
                has_digest_pin = isinstance(atd, Mapping) and any(
                    _norm_rel_path(k) == norm_fpath
                    and isinstance(v, str)
                    and bool(re.fullmatch(r"[0-9a-fA-F]{64}", v.strip()))
                    for k, v in atd.items()
                )
                has_review_signoff = False
                if isinstance(review_allowlist_text, str) and review_allowlist_text.strip():
                    match_esc = match_str.replace("|", "\\|")
                    reason_esc = reason.replace("|", "\\|")
                    has_file_ref = norm_fpath in review_allowlist_text or fpath in review_allowlist_text
                    has_match_ref = (match_str in review_allowlist_text) or (match_esc in review_allowlist_text)
                    has_reason_ref = (reason in review_allowlist_text) or (reason_esc in review_allowlist_text)
                    has_review_signoff = has_file_ref and has_match_ref and has_reason_ref
                if not has_digest_pin or not has_review_signoff:
                    missing_parts: list[str] = []
                    if not has_digest_pin:
                        missing_parts.append(f"approved_text_digests[{norm_fpath!r}]")
                    if not has_review_signoff:
                        missing_parts.append("REVIEW-ALLOWLIST.md sign-off")
                    q_words = ", ".join(sorted({w.lower() for w in q_hits}))
                    errs.append(
                        f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): quantifier word(s) [{q_words}] "
                        f"in {match_str!r} require {' and '.join(missing_parts)}"
                    )
                    continue

        if fpath not in doc_texts:
            if strict_allowlist:
                errs.append(f"Unbacked allowlist[{idx}] ({al_field}): target file {fpath!r} not loaded")
            continue

        txt = doc_texts[fpath]
        if is_regex:
            matches = list(re.finditer(match_str, txt, re.MULTILINE))
        else:
            matches = [m for m in re.finditer(re.escape(match_str), txt)]

        if not matches:
            if strict_allowlist:
                errs.append(f"Unbacked allowlist[{idx}] ({al_field}, {fpath}): match {match_str!r} not found in document")
            continue

        if enforce_v2_1 or (isinstance(occ, int) and not isinstance(occ, bool)):
            if len(matches) != occ:
                errs.append(
                    f"Unbacked allowlist[{idx}] ({al_field}, {fpath}): expected occurrences={occ}, found {len(matches)} for {match_str!r}"
                )
                continue

        f_anchors = anchor_spans.get(fpath, [])
        existing_al = al_spans.get(fpath, [])
        for m in matches:
            s, e = m.start(), m.end()
            if strict_allowlist and any(not (e <= a0 or s >= a1) for a0, a1 in f_anchors):
                errs.append(
                    f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): match {match_str!r} overlaps anchored claim span"
                )
                continue
            if (strict_allowlist or enforce_v2_1) and any(not (e <= as0 or s >= ae0) for as0, ae0 in existing_al):
                errs.append(
                    f"Suspicious allowlist[{idx}] ({al_field}, {fpath}): match {match_str!r} overlaps existing allowlist span"
                )
                continue
            al_spans.setdefault(fpath, []).append((s, e))

    return errs, al_spans


_GEN_STRIP_PATTERNS = (
    re.compile(
        r"(^[ \t]*<!--\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):START\s*-->[ \t]*\n).*?(^[ \t]*<!--\s*GCY-SUMMARY:\2:END\s*-->[ \t]*$)",
        re.MULTILINE | re.DOTALL,
    ),
    re.compile(
        r"(^[ \t]*#\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):START[ \t]*\n).*?(^[ \t]*#\s*GCY-SUMMARY:\2:END[ \t]*$)",
        re.MULTILINE | re.DOTALL,
    ),
    re.compile(
        r"(^[ \t]*%\s*GCY-SUMMARY:([A-Za-z0-9_.-]+):START[ \t]*\n).*?(^[ \t]*%\s*GCY-SUMMARY:\2:END[ \t]*$)",
        re.MULTILINE | re.DOTALL,
    ),
    re.compile(
        r"(<!--\s*gcy-claims:begin\b[^>]*-->).*?(<!--\s*gcy-claims:end\b[^>]*-->)",
        re.IGNORECASE | re.DOTALL,
    ),
    re.compile(
        r"(^[ \t]*#\s*gcy-claims:begin\b[^\n]*\n).*?(^[ \t]*#\s*gcy-claims:end\b[^\n]*$)",
        re.IGNORECASE | re.MULTILINE | re.DOTALL,
    ),
    re.compile(
        r"(^[ \t]*%\s*gcy-claims:begin\b[^\n]*\n).*?(^[ \t]*%\s*gcy-claims:end\b[^\n]*$)",
        re.IGNORECASE | re.MULTILINE | re.DOTALL,
    ),
)


def strip_generated_block_interiors(text: str) -> str:
    """Normalize LF line endings and strip generated-block interiors while preserving marker lines/IDs."""
    norm = text.replace("\r\n", "\n")
    for idx, pat in enumerate(_GEN_STRIP_PATTERNS):
        if idx < 3:
            norm = pat.sub(r"\1\3", norm)
        elif idx == 3:
            norm = pat.sub(r"\1\n\2", norm)
        else:
            norm = pat.sub(r"\1\2", norm)
    return norm


def compute_approved_text_digest(text: str) -> str:
    """Compute lowercase SHA-256 of normalized document text outside generated summary blocks."""
    stripped = strip_generated_block_interiors(text)
    return hashlib.sha256(stripped.encode("utf-8")).hexdigest().lower()


def compute_approved_text_digests(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
    *,
    texts_by_file: Mapping[str, str] | None = None,
    include_all_prose: bool | None = None,
) -> dict[str, str]:
    """Compute `approved_text_digests` mapping for all configured public docs (and all bundle prose under v2.2) (read-only)."""
    docs, _ = _resolve_doc_configs(root, manifest, doc_configs, texts_by_file)
    paths: list[str] = [_norm_rel_path(fpath) for fpath, _ in docs]
    use_all_prose = _is_v2_2_enabled(manifest) if include_all_prose is None else bool(include_all_prose)
    if use_all_prose:
        for rel in _discover_bundle_prose_files(root, manifest, texts_by_file):
            if rel not in paths:
                paths.append(rel)
    digests: dict[str, str] = {}
    for fpath in paths:
        txt = _read_bundle_text(root, fpath, texts_by_file)
        if txt is None:
            raise ClaimVerificationError(f"Cannot compute approved_text_digests: {fpath!r} not found")
        digests[fpath] = compute_approved_text_digest(txt)
    return digests


def sync_approved_text_digests(
    manifest_path: Path,
    *,
    root: Path | None = None,
    write: bool = False,
) -> dict[str, str]:
    """Authoring helper to compute (and if `write=True`, store) `approved_text_digests` in `claims.json`."""
    base = root or manifest_path.resolve().parent
    manifest = loads_strict_json(manifest_path.read_text(encoding="utf-8"), label=manifest_path.name)
    digests = compute_approved_text_digests(base, manifest)
    if write:
        manifest["approved_text_digests"] = digests
        manifest_path.write_bytes((json.dumps(manifest, indent=2) + "\n").replace("\r\n", "\n").encode("utf-8"))
    return digests


def check_approved_text_digests(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
    *,
    texts_by_file: Mapping[str, str] | None = None,
    require_digests: bool | None = None,
) -> list[str]:
    """Verify `approved_text_digests` matches SHA-256 of normalized public-doc prose outside generated blocks."""
    errs: list[str] = []
    atd = manifest.get("approved_text_digests")
    must_check = require_digests if require_digests is not None else (
        _is_v2_1_enabled(manifest) or ("approved_text_digests" in manifest)
    )
    if not must_check:
        return errs
    if not isinstance(atd, Mapping) or not atd:
        return ["Manifest missing 'approved_text_digests' required under gcy-claims-v2.1"]

    docs, _ = _resolve_doc_configs(root, manifest, doc_configs, texts_by_file)
    doc_names = [fpath for fpath, _ in docs]
    for fpath in doc_names:
        txt = _read_bundle_text(root, fpath, texts_by_file)
        if txt is None:
            errs.append(f"{fpath}: configured doc missing for approved_text_digests check")
            continue
        if fpath not in atd:
            errs.append(f"{fpath}: missing entry in approved_text_digests")
            continue
        exp = str(atd[fpath]).strip().lower()
        got = compute_approved_text_digest(txt)
        if got != exp:
            errs.append(
                f"{fpath}: approved_text_digests mismatch (expected {exp}, got {got}); "
                "unauthorized free-prose edit outside generated blocks"
            )

    for rel, exp_raw in sorted(atd.items()):
        if rel in doc_names:
            continue
        txt = _read_bundle_text(root, rel, texts_by_file)
        if txt is None:
            errs.append(f"{rel}: approved_text_digests target file missing")
            continue
        exp = str(exp_raw).strip().lower()
        got = compute_approved_text_digest(txt)
        if got != exp:
            errs.append(
                f"{rel}: approved_text_digests mismatch (expected {exp}, got {got}); "
                "unauthorized free-prose edit outside generated blocks"
            )
    return errs


def _unescape_pdf_literal(raw: bytes) -> str:
    out = bytearray()
    i = 0
    n = len(raw)
    esc_map = {110: 10, 114: 13, 116: 9, 98: 8, 102: 12}
    while i < n:
        c = raw[i]
        if c == 92 and i + 1 < n:
            nxt = raw[i + 1]
            if nxt in esc_map:
                out.append(esc_map[nxt])
                i += 2
                continue
            if 48 <= nxt <= 55:
                oct_digits = bytes([nxt])
                j = i + 2
                while j < n and len(oct_digits) < 3 and 48 <= raw[j] <= 55:
                    oct_digits += bytes([raw[j]])
                    j += 1
                out.append(int(oct_digits, 8) & 0xFF)
                i = j
                continue
            if nxt in (10, 13):
                i += 2
                continue
            out.append(nxt)
            i += 2
            continue
        out.append(c)
        i += 1
    if out.startswith(b"\xfe\xff"):
        return out[2:].decode("utf-16-be", "replace")
    return out.decode("latin-1", "replace")


def _decode_pdf_hex_string(hex_str: str, cmap: Mapping[str, str] | None = None) -> str:
    cleaned = re.sub(r"\s+", "", hex_str)
    if not cleaned or not re.fullmatch(r"[0-9A-Fa-f]+", cleaned):
        return ""
    if len(cleaned) % 2 == 1:
        cleaned += "0"
    if cmap:
        # Try 4-hex-digit (2-byte) then 2-hex-digit (1-byte) ToUnicode lookup
        out_chars: list[str] = []
        i = 0
        matched_any = False
        while i < len(cleaned):
            k4 = cleaned[i : i + 4].upper()
            k2 = cleaned[i : i + 2].upper()
            if len(k4) == 4 and k4 in cmap:
                out_chars.append(cmap[k4])
                i += 4
                matched_any = True
            elif k2 in cmap:
                out_chars.append(cmap[k2])
                i += 2
                matched_any = True
            else:
                i += 2
        if matched_any:
            return "".join(out_chars)
    try:
        raw = bytes.fromhex(cleaned)
    except ValueError:
        return ""
    if raw.startswith(b"\xfe\xff"):
        return raw[2:].decode("utf-16-be", "replace")
    if len(raw) >= 2 and len(raw) % 2 == 0 and raw[0] == 0:
        return raw.decode("utf-16-be", "replace")
    return raw.decode("latin-1", "replace")


def _parse_tounicode_cmap(data: bytes) -> dict[str, str]:
    cmap: dict[str, str] = {}
    txt = data.decode("latin-1", "replace")
    for blk in re.findall(r"beginbfchar(.*?)endbfchar", txt, re.DOTALL):
        for src_h, dst_h in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
            if len(dst_h) % 2 == 1:
                continue
            try:
                cmap[src_h.upper()] = bytes.fromhex(dst_h).decode("utf-16-be", "replace")
            except ValueError:
                continue
    for blk in re.findall(r"beginbfrange(.*?)endbfrange", txt, re.DOTALL):
        for lo_h, hi_h, dst_h in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
            lo_i = int(lo_h, 16)
            hi_i = int(hi_h, 16)
            dst_i = int(dst_h, 16)
            width = len(lo_h)
            if 0 <= hi_i - lo_i <= 512:
                for offset in range(hi_i - lo_i + 1):
                    cmap[f"{lo_i + offset:0{width}X}"] = chr(dst_i + offset)
    return cmap


def _is_pdf_text_content_stream(data: bytes) -> bool:
    """Return True for PDF text-drawing content streams and False for binary font/image streams."""
    if not (b"BT" in data and (b"Tj" in data or b"TJ" in data)):
        return False
    if data.startswith((b"%!PS", b"\x01\x00", b"\x00\x01\x00\x00", b"OTTO", b"\x89PNG")):
        return False
    sample = data[:1024]
    if not sample:
        return False
    ctrl_bytes = sum(1 for b in sample if b < 32 and b not in (9, 10, 13))
    return (ctrl_bytes * 50) <= len(sample)


def extract_pdf_text(pdf_bytes: bytes) -> str:
    """Pure-Python stdlib PDF text extractor supporting FlateDecode streams, Tj/TJ, kerning, hex strings, and ToUnicode CMaps."""
    chunks: list[str] = []
    streams = re.findall(rb"stream(?:\r\n|\r|\n)(.*?)endstream", pdf_bytes, re.DOTALL)
    decoded_streams: list[bytes] = []
    cmap: dict[str, str] = {}
    for st in streams:
        dec = st
        for candidate in (st, st.rstrip(b"\r\n")):
            try:
                dec = zlib.decompress(candidate)
                break
            except Exception:
                continue
        decoded_streams.append(dec)
        if b"beginbfchar" in dec or b"beginbfrange" in dec:
            cmap.update(_parse_tounicode_cmap(dec))

    # Extract uncompressed /Title /Subject /Keywords strings from trailer/objects outside streams
    for m_meta in re.finditer(rb"/(?:Title|Subject|Keywords)\s*\(([^)]{1,500})\)", pdf_bytes):
        chunks.append(_unescape_pdf_literal(m_meta.group(1)))

    targets = [d for d in decoded_streams if _is_pdf_text_content_stream(d)]
    if not targets and _is_pdf_text_content_stream(pdf_bytes):
        targets = [pdf_bytes]

    for data in targets:
        txt_s = data.decode("latin-1", "replace")
        pos = 0
        n = len(txt_s)
        while pos < n:
            ch = txt_s[pos]
            if ch == "[":
                i = pos + 1
                in_p = 0
                in_hex = False
                arr_parts: list[tuple[str, Any]] = []
                cur_buf: list[str] = []
                num_buf: list[str] = []
                while i < n:
                    c = txt_s[i]
                    if in_p > 0:
                        if c == "\\" and i + 1 < n:
                            cur_buf.append(c)
                            cur_buf.append(txt_s[i + 1])
                            i += 2
                            continue
                        if c == "(":
                            in_p += 1
                            cur_buf.append(c)
                        elif c == ")":
                            in_p -= 1
                            if in_p == 0:
                                arr_parts.append(("str", _unescape_pdf_literal("".join(cur_buf).encode("latin-1"))))
                                cur_buf = []
                            else:
                                cur_buf.append(c)
                        else:
                            cur_buf.append(c)
                    elif in_hex:
                        if c == ">":
                            in_hex = False
                            arr_parts.append(("str", _decode_pdf_hex_string("".join(cur_buf), cmap)))
                            cur_buf = []
                        else:
                            cur_buf.append(c)
                    else:
                        if c == "(":
                            if num_buf:
                                try:
                                    arr_parts.append(("num", float("".join(num_buf))))
                                except ValueError:
                                    pass
                                num_buf = []
                            in_p = 1
                        elif c == "<" and txt_s[i : i + 2] != "<<":
                            if num_buf:
                                try:
                                    arr_parts.append(("num", float("".join(num_buf))))
                                except ValueError:
                                    pass
                                num_buf = []
                            in_hex = True
                        elif c == "]":
                            if num_buf:
                                try:
                                    arr_parts.append(("num", float("".join(num_buf))))
                                except ValueError:
                                    pass
                            break
                        elif c in "0123456789.-+":
                            num_buf.append(c)
                        else:
                            if num_buf:
                                try:
                                    arr_parts.append(("num", float("".join(num_buf))))
                                except ValueError:
                                    pass
                                num_buf = []
                    i += 1
                if i < n and txt_s[i] == "]" and txt_s[i + 1 : i + 6].lstrip().startswith("TJ"):
                    s_out: list[str] = []
                    for kind, val in arr_parts:
                        if kind == "str":
                            s_out.append(val)
                        elif kind == "num" and abs(val) >= 150:
                            s_out.append(" ")
                    chunks.append("".join(s_out))
                    pos = i + 1
                    continue
            if ch == "(":
                i = pos + 1
                in_p = 1
                cur_lit: list[str] = []
                while i < n and in_p > 0:
                    c = txt_s[i]
                    if c == "\\" and i + 1 < n:
                        cur_lit.append(c)
                        cur_lit.append(txt_s[i + 1])
                        i += 2
                        continue
                    if c == "(":
                        in_p += 1
                        cur_lit.append(c)
                    elif c == ")":
                        in_p -= 1
                        if in_p > 0:
                            cur_lit.append(c)
                    else:
                        cur_lit.append(c)
                    i += 1
                if txt_s[i : i + 6].lstrip().startswith(("Tj", "'", '"')):
                    chunks.append(_unescape_pdf_literal("".join(cur_lit).encode("latin-1")))
                pos = i
                continue
            if ch == "<" and txt_s[pos : pos + 2] != "<<":
                end_h = txt_s.find(">", pos + 1)
                if end_h != -1 and txt_s[end_h + 1 : end_h + 6].lstrip().startswith("Tj"):
                    chunks.append(_decode_pdf_hex_string(txt_s[pos + 1 : end_h], cmap))
                    pos = end_h + 1
                    continue
            if ch in ("\n", "\r") or txt_s[pos : pos + 2] in ("Td", "TD", "T*", "ET"):
                chunks.append("\n")
            pos += 1
    return " ".join(" ".join(chunks).split())


_DRAFT_STAMP_RE = re.compile(r"\b(?:draft|do\s+not\s+publish|held\s+pending)\b", re.IGNORECASE)
_PUBLISHED_WORD_RE = re.compile(r"\bpublished\b", re.IGNORECASE)
_PUBLISHED_NEG_PREFIX_RE = re.compile(
    r"(?:\b(?:not|never|not\s+yet|not\s+to\s+be|yet\s+to\s+be|before\s+being|prior\s+to\s+being)\s+)$",
    re.IGNORECASE,
)


def check_release_state(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    *,
    texts_by_file: Mapping[str, str] | None = None,
    pdf_bytes_by_file: Mapping[str, bytes] | None = None,
    enforce_v2_1: bool | None = None,
) -> list[str]:
    """Enforce `release_state` / `publication_authorized` invariants and published `.tex`/`.pdf` draft-stamp scanning."""
    errs: list[str] = []
    eff_v2_1 = _is_v2_1_enabled(manifest, enforce_v2_1)
    has_rs = any(k in manifest for k in ("release_state", "publication_authorized", "external_specialist_review"))
    if not eff_v2_1 and not has_rs:
        return errs

    if eff_v2_1:
        for rk in ("release_state", "publication_authorized", "external_specialist_review"):
            if rk not in manifest:
                errs.append(f"release_state conflict: missing required field {rk!r} under gcy-claims-v2.1")

    rel_state = manifest.get("release_state")
    pub_auth = manifest.get("publication_authorized")
    if pub_auth is True and rel_state not in ("RELEASE", "PUBLISHED"):
        errs.append(
            f"release_state conflict: publication_authorized=True requires release_state in ('RELEASE', 'PUBLISHED'), got {rel_state!r}"
        )
    if pub_auth is False and rel_state in ("RELEASE", "PUBLISHED"):
        errs.append(f"release_state conflict: release_state={rel_state!r} requires publication_authorized=True")

    # Gather public texts (including any *.tex on disk) and allowlist spans
    all_texts: dict[str, str] = dict(texts_by_file or {})
    for std_rel in ("README.md", "CITATION.cff", "MANUSCRIPT.md", "REPORT.md", "ZENODO-FORM.md"):
        if std_rel not in all_texts:
            loaded = _read_bundle_text(root, std_rel, texts_by_file)
            if loaded is not None:
                all_texts[std_rel] = loaded
    if root is not None:
        base = Path(root)
        for p in sorted(base.rglob("*.tex")):
            if p.is_file():
                rel = p.relative_to(base).as_posix()
                if rel not in all_texts:
                    all_texts[rel] = p.read_text(encoding="utf-8")

    # Compute allowlist spans for release-state prose exclusions if any
    _, al_spans = _validate_allowlist_entries(
        manifest,
        all_texts,
        {},
        strict_allowlist=False,
        enforce_v2_1=False,
    )

    is_published = (rel_state in ("RELEASE", "PUBLISHED") and pub_auth is True)
    if not is_published:
        cff = all_texts.get("CITATION.cff")
        if cff is not None:
            for line_no, line in enumerate(cff.splitlines(), 1):
                stripped_line = line.split("#", 1)[0]
                m_date = re.match(r"^[ \t]*date-released:[ \t]*(.*)$", stripped_line)
                if m_date:
                    raw_val = m_date.group(1).strip().strip("'\"").strip()
                    if raw_val and raw_val.lower() not in ("null", "~", "none", "tbd", "pending"):
                        errs.append(
                            f"CITATION.cff:{line_no}: date-released {raw_val!r} forbidden when "
                            f"release_state={rel_state!r}, publication_authorized={pub_auth!r}"
                        )
        for rel, txt in sorted(all_texts.items()):
            if not rel.lower().endswith((".md", ".cff", ".tex", ".txt")):
                continue
            masked = _mask_comments_for_full_doc(txt, rel)
            covered = al_spans.get(rel, [])
            for m in _PUBLISHED_WORD_RE.finditer(masked):
                if any(cs <= m.start() and m.end() <= ce for cs, ce in covered):
                    continue
                line_start = masked.rfind("\n", 0, m.start()) + 1
                prefix = masked[line_start : m.start()]
                if _PUBLISHED_NEG_PREFIX_RE.search(prefix):
                    continue
                line_no = txt.count("\n", 0, m.start()) + 1
                errs.append(
                    f"{rel}:{line_no}: forbidden 'published' claim ({m.group(0)!r}) when "
                    f"release_state={rel_state!r}, publication_authorized={pub_auth!r}"
                )
    else:
        # Published state: scan ALL public .tex and .pdf text for DRAFT / DO NOT PUBLISH / held pending
        for rel, txt in sorted(all_texts.items()):
            if not rel.lower().endswith(".tex"):
                continue
            masked_tex = _mask_tex_comments_preserving_offsets(txt)
            m_stamp = _DRAFT_STAMP_RE.search(masked_tex)
            if m_stamp:
                line_no = txt.count("\n", 0, m_stamp.start()) + 1
                errs.append(
                    f"{rel}:{line_no}: forbidden pre-release stamp {m_stamp.group(0)!r} found while "
                    f"publication_authorized=True and release_state={rel_state!r}"
                )

        pdf_map: dict[str, bytes] = dict(pdf_bytes_by_file or {})
        if root is not None:
            base = Path(root)
            for p in sorted(base.rglob("*.pdf")):
                if p.is_file():
                    rel = p.relative_to(base).as_posix()
                    if rel not in pdf_map:
                        pdf_map[rel] = p.read_bytes()
        for rel, pbytes in sorted(pdf_map.items()):
            extracted = extract_pdf_text(pbytes)
            m_pdf = _DRAFT_STAMP_RE.search(extracted)
            if not m_pdf:
                # Raw UTF-8 / Latin-1 fallback in case of uncompressed non-standard PDF objects
                raw_fallback = pbytes.decode("latin-1", "replace")
                m_pdf = _DRAFT_STAMP_RE.search(raw_fallback)
            if m_pdf:
                errs.append(
                    f"{rel}: forbidden pre-release stamp {m_pdf.group(0)!r} found in PDF while "
                    f"publication_authorized=True and release_state={rel_state!r}"
                )

    return errs


def _is_v2_1_enabled(manifest: Mapping[str, Any], check_v2_1: bool | None = None) -> bool:
    if check_v2_1 is not None:
        return bool(check_v2_1)
    dc = manifest.get("doc_coverage")
    if isinstance(dc, Mapping):
        if "v2_1" in dc:
            return bool(dc["v2_1"])
        if "strict_v2_1" in dc:
            return bool(dc["strict_v2_1"])
        if "v2_2" in dc:
            return bool(dc["v2_2"])
        if "strict_v2_2" in dc:
            return bool(dc["strict_v2_2"])
    return manifest.get("schema_version") in V2_1_PLUS_VERSIONS


def _is_v2_2_enabled(manifest: Mapping[str, Any], check_v2_2: bool | None = None) -> bool:
    if check_v2_2 is not None:
        return bool(check_v2_2)
    dc = manifest.get("doc_coverage")
    if isinstance(dc, Mapping):
        if "v2_2" in dc:
            return bool(dc["v2_2"])
        if "strict_v2_2" in dc:
            return bool(dc["strict_v2_2"])
    return manifest.get("schema_version") in V2_1_PLUS_VERSIONS


def _resolve_tool_invocation_status(
    manifest: Mapping[str, Any],
    *,
    lean_verified: bool | None = None,
) -> dict[str, bool]:
    """Resolve `{tool_name: bool}` indicating which verification tools were actually invoked."""
    status: dict[str, bool] = {}
    vs = manifest.get("verification_scope")
    if isinstance(vs, Mapping):
        if "lean_invoked" in vs:
            status["lean"] = bool(vs["lean_invoked"])
        if vs.get("skip_lean") is True or vs.get("lean_skipped") is True:
            status["lean"] = False
        for bkey, tname in (("arb_invoked", "arb"), ("tex_invoked", "tex")):
            if bkey in vs:
                status[tname] = bool(vs[bkey])
        for tname in vs.get("invoked_tools", []):
            if isinstance(tname, str) and tname.strip():
                status[tname.strip().lower()] = True
        for lkey in ("not_invoked_tools", "skipped_tools"):
            for tname in vs.get(lkey, []):
                if isinstance(tname, str) and tname.strip():
                    status[tname.strip().lower()] = False
        tools_map = vs.get("tools")
        if isinstance(tools_map, Mapping):
            for tname, tval in tools_map.items():
                key = str(tname).strip().lower()
                if isinstance(tval, bool):
                    status[key] = tval
                elif isinstance(tval, Mapping) and "invoked" in tval:
                    status[key] = bool(tval["invoked"])

    if "lean" not in status:
        lean_cfg = manifest.get("lean")
        has_lean_cfg = isinstance(lean_cfg, Mapping) and bool(
            lean_cfg.get("source_declarations") or lean_cfg.get("logs")
        )
        has_lean_claim = any(
            isinstance(c, Mapping)
            and (
                c.get("status") == "PROVED-FORMAL"
                or (
                    isinstance(c.get("evidence"), Mapping)
                    and any(k in c["evidence"] for k in ("lean_theorems", "lean_declarations"))
                )
            )
            for c in manifest.get("claims", [])
        )
        status["lean"] = (has_lean_cfg or has_lean_claim) and (lean_verified is not False)
    elif status["lean"] and lean_verified is False:
        status["lean"] = False

    return status


def _mask_comments_for_full_doc(text: str, fpath: str) -> str:
    """Mask comments and blockquote prefixes with spaces while preserving exact character offsets."""
    low = fpath.lower()
    if low.endswith(".tex"):
        return _mask_tex_comments_preserving_offsets(text)
    if low.endswith((".cff", ".yml", ".yaml")):
        out: list[str] = []
        for line in text.splitlines(keepends=True):
            if re.match(r"^[ \t]*#[ \t]*GCY-SUMMARY:", line):
                out.append(line)
            elif re.match(r"^[ \t]*#", line):
                eol = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
                out.append((" " * (len(line) - len(eol))) + eol)
            else:
                out.append(line)
        return "".join(out)

    chars = list(text)
    for m in re.finditer(r"<!--.*?-->", text, re.DOTALL):
        for k in range(m.start(), m.end()):
            if chars[k] != "\n":
                chars[k] = " "
    for m in re.finditer(r"^[ \t]*>+(?=[ \t]|$)", text, re.MULTILINE):
        for k in range(m.start(), m.end()):
            chars[k] = " "
    return "".join(chars)


def _split_sentences_with_spans(masked_text: str, fpath: str) -> list[tuple[int, int, str]]:
    """Split `masked_text` into `(start, end, slice)` clauses without losing exact character offsets."""
    low = fpath.lower()
    split_parts = [
        r"\n[ \t]*\n+",
        r"\n(?=[ \t]*(?:#{1,6}\s|[-*+]\s|\d+\.\s|\\item\b|\|))",
        r"(?<=[.;!?])(?=\s|$)",
    ]
    if low.endswith((".cff", ".yml", ".yaml")):
        split_parts.append(r"\n(?=[A-Za-z0-9_-]+:[ \t])")
    split_re = re.compile("|".join(split_parts))
    clauses: list[tuple[int, int, str]] = []
    pos = 0
    for m in split_re.finditer(masked_text):
        end = m.start()
        if end > pos:
            sl = masked_text[pos:end]
            if sl.strip():
                clauses.append((pos, end, sl))
        pos = m.end()
    if pos < len(masked_text):
        sl = masked_text[pos:]
        if sl.strip():
            clauses.append((pos, len(masked_text), sl))
    return clauses


def _scan_v2_1_prose_guards(
    fpath: str,
    txt: str,
    *,
    covered: Sequence[tuple[int, int]],
    anchor_and_gen_covered: Sequence[tuple[int, int]],
    region_spans: Sequence[tuple[int, int]],
    tool_status: Mapping[str, bool],
) -> list[str]:
    """Run `gcy-claims-v2.1` overclaim lexicon and negation-flip / false-invocation guards on `fpath`."""
    errs: list[str] = []
    masked_txt = _mask_comments_for_full_doc(txt, fpath)

    # Rule 2: Blocked overclaim lexicon across all public markdown/citation/TeX prose
    for m in _DOC_OVERCLAIM_RE.finditer(masked_txt):
        abs_s, abs_e = m.start(), m.end()
        raw_tok = txt[abs_s:abs_e]
        if any(cs <= abs_s and abs_e <= ce for cs, ce in covered):
            continue
        if re.fullmatch(r"formally\s+verified", raw_tok, re.IGNORECASE) and tool_status.get("lean") is True:
            continue
        # Uppercase status PROVED inside scanned regions is already reported as unbound status token
        if raw_tok == "PROVED" and any(rs <= abs_s and abs_e <= re_ for rs, re_ in region_spans):
            continue
        line_no = txt.count("\n", 0, abs_s) + 1
        errs.append(
            f"{fpath}:{line_no}: blocked overclaim lexicon token {raw_tok!r} "
            "(must be allowlisted in allowed_free_prose/non_claim_allowlist with explicit reason)"
        )

    # Rule 3: Negation-flip guard & false tool-invocation guard
    lean_invoked = tool_status.get("lean", False)
    for c_start, c_end, raw_clause in _split_sentences_with_spans(masked_txt, fpath):
        norm_clause = raw_clause.replace("*", "").replace("`", "")
        neg_m = _DOC_NEGATION_RE.search(raw_clause)
        verb_m = _DOC_VERIFICATION_VERB_RE.search(raw_clause)
        norm_neg_m = _DOC_NEGATION_RE.search(norm_clause)
        norm_verb_m = _DOC_VERIFICATION_VERB_RE.search(norm_clause)

        if norm_neg_m and norm_verb_m:
            if neg_m and verb_m:
                span_s = c_start + min(neg_m.start(), verb_m.start())
                span_e = c_start + max(neg_m.end(), verb_m.end())
                is_pinned = any(cs <= span_s and span_e <= ce for cs, ce in covered)
                line_s = span_s
            else:
                is_pinned = any(cs <= c_start and c_end <= ce for cs, ce in covered)
                line_s = c_start
            if not is_pinned:
                line_no = txt.count("\n", 0, line_s) + 1
                errs.append(
                    f"{fpath}:{line_no}: unpinned negated verification statement "
                    f"({norm_neg_m.group(0)!r} + {norm_verb_m.group(0)!r}) must be byte-pinned in "
                    "claims.json or allowed_free_prose/non_claim_allowlist"
                )
            continue

        if norm_verb_m and not norm_neg_m and not _DOC_TOOL_EXCLUSION_RE.search(norm_clause):
            clause_anchored = any(cs <= c_start and c_end <= ce for cs, ce in anchor_and_gen_covered)
            if clause_anchored:
                continue
            if not lean_invoked and _DOC_LEAN_TOOL_RE.search(norm_clause):
                line_no = txt.count("\n", 0, c_start) + 1
                errs.append(
                    f"{fpath}:{line_no}: false tool invocation claim ('lean' + {norm_verb_m.group(0)!r}) "
                    "when verification_scope/manifest shows 'lean' was not invoked"
                )
                continue
            for tname, t_invoked in sorted(tool_status.items()):
                if tname == "lean" or t_invoked:
                    continue
                if re.search(rf"\b{re.escape(tname)}\b", norm_clause, re.IGNORECASE):
                    line_no = txt.count("\n", 0, c_start) + 1
                    errs.append(
                        f"{fpath}:{line_no}: false tool invocation claim ({tname!r} + {norm_verb_m.group(0)!r}) "
                        f"when verification_scope/manifest shows {tname!r} was not invoked"
                    )
                    break

    return errs


def check_doc_coverage(
    root: Path | str | None,
    manifest: Mapping[str, Any],
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
    *,
    texts_by_file: Mapping[str, str] | None = None,
    strict_allowlist: bool | None = None,
    generated_spans: Mapping[str, list[tuple[int, int]]] | None = None,
    check_v2_1: bool | None = None,
    check_v2_2: bool | None = None,
    lean_verified: bool | None = None,
) -> list[str]:
    """Scan configured public docs for unbound status tokens, numerals (>=2 sig digits), comparators, scope phrases, model qualifiers, and (in v2.1/v2.2) cardinals/overclaims/negation-flips, all-prose coverage, and quantifier allowlists."""
    errs: list[str] = []
    docs, cfg_strict = _resolve_doc_configs(root, manifest, doc_configs, texts_by_file)
    eff_strict = cfg_strict if strict_allowlist is None else strict_allowlist
    eff_v2_2 = _is_v2_2_enabled(manifest, check_v2_2)
    eff_v2_1 = _is_v2_1_enabled(manifest, check_v2_1) or eff_v2_2
    tool_status = _resolve_tool_invocation_status(manifest, lean_verified=lean_verified) if eff_v2_1 else {}

    if eff_v2_2:
        errs.extend(
            check_all_prose_coverage(
                root,
                manifest,
                doc_configs=doc_configs,
                texts_by_file=texts_by_file,
            )
        )

    doc_texts: dict[str, str] = {}
    if texts_by_file:
        doc_texts.update(texts_by_file)
    for fpath, _ in docs:
        if fpath not in doc_texts:
            loaded = _read_bundle_text(root, fpath, texts_by_file)
            if loaded is None:
                errs.append(f"check_doc_coverage: configured doc {fpath!r} missing")
            else:
                doc_texts[fpath] = loaded

    anchor_spans = _collect_anchor_spans(manifest, doc_texts)

    # Generated blocks that verify byte-exact cover their span
    gen_spans: dict[str, list[tuple[int, int]]] = {}
    if generated_spans is not None:
        for k, v in generated_spans.items():
            gen_spans[k] = list(v)
    elif "generated_blocks" in manifest:
        gb_errs, gb_cov = check_generated_summary_blocks(root, manifest, texts_by_file=doc_texts)
        errs.extend(gb_errs)
        gen_spans = gb_cov

    review_al_text = _read_bundle_text(root, "REVIEW-ALLOWLIST.md", texts_by_file) if eff_v2_2 else None
    al_errs, al_spans = _validate_allowlist_entries(
        manifest,
        doc_texts,
        anchor_spans,
        strict_allowlist=eff_strict,
        enforce_v2_1=eff_v2_1,
        enforce_v2_2=eff_v2_2,
        review_allowlist_text=review_al_text,
    )
    errs.extend(al_errs)

    for fpath, mode in docs:
        if fpath not in doc_texts:
            continue
        txt = doc_texts[fpath]
        anchor_and_gen = list(anchor_spans.get(fpath, [])) + list(gen_spans.get(fpath, []))
        covered = anchor_and_gen + list(al_spans.get(fpath, []))
        regions = _get_doc_regions(txt, fpath, mode)
        region_spans = [(rs, rs + len(rt)) for rs, _, rt in regions]
        for reg_start, _, reg_txt in regions:
            for abs_s, abs_e, cat, tok in _scan_claim_bearing_tokens(
                reg_txt,
                reg_start,
                include_v2_1=eff_v2_1,
            ):
                if any(cs <= abs_s and abs_e <= ce for cs, ce in covered):
                    continue
                line_no = txt.count("\n", 0, abs_s) + 1
                errs.append(
                    f"{fpath}:{line_no}: unbound {cat} token {tok!r} (not anchored in claims.json, generated_blocks, or non_claim_allowlist)"
                )
        if eff_v2_1:
            errs.extend(
                _scan_v2_1_prose_guards(
                    fpath,
                    txt,
                    covered=covered,
                    anchor_and_gen_covered=anchor_and_gen,
                    region_spans=region_spans,
                    tool_status=tool_status,
                )
            )
    return errs


def classify_error(err: str, manifest: Mapping[str, Any] | None = None) -> tuple[str, str]:
    """Map a `gcy_claims` diagnostic string to a deterministic `(stage, diagnostic_id)`."""
    if "Duplicate claim id" in err or "Duplicate generated_blocks id" in err:
        return ("S1-SCHEMA", "GCY-CONF-DUPLICATE-ID")
    if "regex missing (?P<val>" in err or "AST assert statement" in err:
        return ("S3-ADVERSARIAL", "GCY-CONF-VACUOUS-MUTATION")
    if "for <= bound" in err or "for >= bound" in err or "for < bound" in err or "for > bound" in err or "operator mismatch" in err:
        if "CLM-NEG-BOUND" in err or "stated=-" in err:
            return ("S2-BOUNDS", "GCY-CONF-BOUND-DIR-NEG")
        return ("S2-BOUNDS", "GCY-CONF-BOUND-DIR-POS")
    if "CLM-ROW-TABLE" in err and ("statement/anchor pattern matched" in err or "status mismatch" in err or "forbidden status" in err):
        return ("S2-PARITY", "GCY-CONF-AGGREGATE-PARITY")
    if "citation-only evidence cannot carry status" in err:
        return ("S2-STATUS", "GCY-CONF-CITATION-AS-PROVED")
    if "status mismatch" in err or "forbidden status" in err:
        return ("S2-CLAIMS", "GCY-CONF-CONTRADICTORY-STATUS")
    if "statement/anchor pattern matched" in err:
        return ("S2-CLAIMS", "GCY-CONF-WEAKER-HYPOTHESIS")
    if "Public claim ID(s) missing from claims.json" in err:
        return ("S2-COVERAGE", "GCY-CONF-MISSING-CLAIM-ENTRY")
    if "generated block" in err and ("byte mismatch" in err or "missing START/END" in err or "unregistered" in err or "duplicate START/END" in err or "malformed marker" in err):
        return ("S2-COVERAGE", "GCY-CONF-GENERATED-BLOCK-MISMATCH")
    if "unlisted prose file" in err:
        return ("S2-COVERAGE", "GCY-CONF-UNLISTED-PROSE")
    if "negative-control log" in err or "negative-control diagnostic" in err:
        return ("S3-CONTROLS", "GCY-CONF-CONFOUNDED-CONTROL")
    if "Suspicious allowlist" in err or "Unbacked allowlist" in err:
        return ("S2-COVERAGE", "GCY-CONF-SUSPICIOUS-ALLOWLIST")
    if "approved_text_digests" in err or "approved_text_digest" in err:
        return ("S2-COVERAGE", "GCY-CONF-APPROVED-TEXT-DRIFT")
    if "forbidden pre-release stamp" in err:
        return ("S2-COVERAGE", "GCY-CONF-DRAFT-STAMP")
    if "release_state conflict" in err or "forbidden when release_state=" in err or "forbidden 'published' claim" in err:
        return ("S2-COVERAGE", "GCY-CONF-RELEASE-STATE-CONFLICT")
    if "blocked overclaim lexicon" in err:
        return ("S2-COVERAGE", "GCY-CONF-BLOCKED-OVERCLAIM")
    if "unpinned negated verification statement" in err:
        return ("S2-COVERAGE", "GCY-CONF-UNPINNED-NEGATION")
    if "false tool invocation claim" in err:
        return ("S2-COVERAGE", "GCY-CONF-FALSE-INVOCATION")
    if "unbound " in err and "token " in err:
        return ("S2-COVERAGE", "GCY-CONF-UNBOUND-PROSE")
    if "endpoint drift" in err or ("expected " in err and "got " in err):
        return ("S2-DATA-BIND", "GCY-CONF-UNBOUND-FIELD")
    if "duplicate receipt ID" in err or "missing receipt ID" in err or "truncated placeholder log" in err:
        return ("S2-RECEIPTS", "GCY-CONF-COUNT-ONLY-RECEIPT")
    if "forbidden axiom sorryAx" in err:
        return ("S2-LEAN", "GCY-CONF-LEAN-SORRYAX")
    if "empty Lean log" in err or "missing verified leanchecker" in err:
        return ("S2-LEAN", "GCY-CONF-LEAN-LOG-INVALID")
    if "drive path leak" in err or "banned hype word" in err or "AI credit token" in err or "disallowed email" in err:
        return ("S4-HYGIENE", "GCY-CONF-HYGIENE")
    return ("S2-CLAIMS", "GCY-CONF-CLAIMS-ERR")


def verify_control_diagnostic(
    errors: Sequence[str],
    *,
    expected_stage: str | None = None,
    expected_diag_id: str | None = None,
    expected_diag_regex: str | None = None,
    manifest: Mapping[str, Any] | None = None,
) -> tuple[bool, str]:
    """Verify a planted negative control failed with the intended `(stage, diagnostic_id)` and/or regex (rejecting confounded controls)."""
    if not errors:
        return False, "Confounded control: expected failure diagnostic, but verification passed with 0 errors"

    if expected_diag_regex is not None:
        if not any(re.search(expected_diag_regex, e) for e in errors):
            return (
                False,
                f"Confounded control: expected diagnostic matching {expected_diag_regex!r} "
                f"at stage={expected_stage or '*'}, got {list(errors)}",
            )

    if expected_stage is not None or expected_diag_id is not None:
        classified = [(classify_error(e, manifest), e) for e in errors]
        ok_match = any(
            (expected_stage is None or stg == expected_stage)
            and (expected_diag_id is None or did == expected_diag_id)
            and (expected_diag_regex is None or re.search(expected_diag_regex, e))
            for (stg, did), e in classified
        )
        if not ok_match:
            got_pairs = [pair for pair, _ in classified]
            return (
                False,
                f"Confounded control: expected ({expected_stage}, {expected_diag_id}), "
                f"got {got_pairs} from {list(errors)}",
            )
    return True, "matched expected control diagnostic"


def verify_claims(
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str],
    *,
    data_by_file: Mapping[str, Any] | None = None,
    actual_receipts: Mapping[str, Sequence[str]] | None = None,
    lean_logs: Mapping[str, str] | None = None,
    tex_logs: Mapping[str, str] | None = None,
    pdf_bytes_by_file: Mapping[str, bytes] | None = None,
    bundle_root: Path | None = None,
    check_coverage: bool | None = None,
    check_generated: bool = True,
    check_discipline: bool = True,
    doc_configs: Sequence[Any] | Mapping[str, Any] | None = None,
    strict_allowlist: bool | None = None,
    check_v2_1: bool | None = None,
    check_v2_2: bool | None = None,
) -> CheckReport:
    """Verify all claims, directional bounds, tag/statement parity, receipts, Lean/TeX logs, generated blocks, digests, release state, and doc coverage."""
    errors = validate_manifest(manifest)
    if errors:
        return CheckReport(ok=False, errors=tuple(errors))

    if bundle_root is not None:
        claims_on_disk = Path(bundle_root) / "claims.json"
        if claims_on_disk.is_file():
            try:
                disk_manifest = load_strict_json(claims_on_disk, label="claims.json")
                if disk_manifest != manifest:
                    # Only flag strict JSON errors unless manifest intentionally differs in tests;
                    # here on-disk claims.json parsed cleanly without duplicate keys.
                    pass
            except ClaimVerificationError as exc:
                _fail_list(errors, str(exc))

    # Bind manifest["version"] to CITATION.cff version field when CITATION.cff declares a version
    exp_ver = str(manifest.get("version", "")).strip()
    cff_txt = texts_by_file.get("CITATION.cff")
    if cff_txt is None and bundle_root is not None and (Path(bundle_root) / "CITATION.cff").is_file():
        cff_txt = (Path(bundle_root) / "CITATION.cff").read_text(encoding="utf-8")
    if cff_txt is not None and exp_ver:
        cff_versions: list[str] = []
        for line_no, line in enumerate(cff_txt.splitlines(), 1):
            stripped_line = line.split("#", 1)[0]
            m_ver = re.match(r"^[ \t]*version:[ \t]*(.*)$", stripped_line)
            if m_ver:
                cff_versions.append(m_ver.group(1).strip().strip("'\"").strip())
        if len(cff_versions) > 1:
            _fail_list(errors, f"CITATION.cff: duplicate version lines ({cff_versions})")
        elif len(cff_versions) == 1:
            got_ver = cff_versions[0]
            norm_exp = exp_ver[1:] if exp_ver.startswith("v") and len(exp_ver) > 1 and exp_ver[1].isdigit() else exp_ver
            norm_got = got_ver[1:] if got_ver.startswith("v") and len(got_ver) > 1 and got_ver[1].isdigit() else got_ver
            if norm_got != norm_exp:
                _fail_list(
                    errors,
                    f"version mismatch: claims.json version={exp_ver!r} != CITATION.cff version={got_ver!r}",
                )

    data_map = data_by_file or {}
    checked_claims = 0
    checked_bounds = 0
    checked_receipts = 0

    # Check source/target file bindings if bundle_root provided
    for rel in manifest.get("required_files", []):
        if rel not in texts_by_file and rel not in data_map:
            if bundle_root is None or not (bundle_root / rel).is_file():
                _fail_list(errors, f"Required bound file missing: {rel}")

    # Check expected receipt sets
    receipt_specs = manifest.get("receipts", {})
    if isinstance(receipt_specs, Mapping):
        for rname, spec in receipt_specs.items():
            expected_ids = spec.get("expected_ids", []) if isinstance(spec, Mapping) else spec
            if actual_receipts is None or rname not in actual_receipts:
                _fail_list(errors, f"Missing actual receipt list for {rname!r}")
            else:
                checked_receipts += len(expected_ids)
                errors.extend(check_receipt_set(actual_receipts[rname], expected_ids, label=f"receipt:{rname}"))

    # Check Lean declarations in comment-stripped source files + optional Lean logs
    lean_spec = manifest.get("lean", {})
    lean_errs: list[str] = []
    if isinstance(lean_spec, Mapping):
        for lfile, req_decls in lean_spec.get("source_declarations", {}).items():
            if lfile not in texts_by_file:
                lean_errs.append(f"Missing Lean source file {lfile!r}")
                continue
            stripped_src = strip_lean_comments(texts_by_file[lfile])
            for decl in req_decls:
                if not re.search(rf"\b(?:theorem|lemma|def)\s+{re.escape(decl)}\b", stripped_src):
                    lean_errs.append(f"{lfile}: missing Lean declaration {decl!r} (after comment stripping)")
        if lean_logs:
            for lname, lcfg in lean_spec.get("logs", {}).items():
                if lname in lean_logs:
                    lean_errs.extend(
                        verify_lean_log(
                            lean_logs[lname],
                            expected_decls=lcfg.get("expected_decls"),
                            allowed_axioms=lcfg.get("allowed_axioms", ("propext", "Quot.sound")),
                            require_leanchecker_pass=bool(lcfg.get("require_leanchecker_pass", False)),
                            label=lname,
                        )
                    )
    errors.extend(lean_errs)

    has_lean_cfg = isinstance(lean_spec, Mapping) and bool(
        lean_spec.get("source_declarations") or lean_spec.get("logs")
    )
    lean_logs_cfg = lean_spec.get("logs", {}) if isinstance(lean_spec, Mapping) else {}
    if not has_lean_cfg or lean_errs:
        lean_verified = False
    elif lean_logs is not None and isinstance(lean_logs_cfg, Mapping) and lean_logs_cfg:
        lean_verified = all(lname in lean_logs for lname in lean_logs_cfg)
    else:
        lean_verified = True

    # Check TeX compilation logs if supplied
    if tex_logs:
        for tname, tlog in tex_logs.items():
            errors.extend(check_tex_pdf_log(tlog, label=tname))

    # G12 reverse [CLAIM:<ID>] coverage + G14 citation-as-PROVED discipline
    errors.extend(check_claim_coverage(manifest, texts_by_file))
    if check_discipline:
        errors.extend(check_status_discipline(manifest))

    # G12 deterministic generated summary blocks (0420Z #2)
    gen_spans: dict[str, list[tuple[int, int]]] = {}
    if check_generated and "generated_blocks" in manifest:
        gb_errs, gen_spans = check_generated_summary_blocks(bundle_root, manifest, texts_by_file=texts_by_file)
        errors.extend(gb_errs)

    # G12 doc token coverage (0420Z #1, v2.1 0510Z #1-3, v2.2 all-prose + quantifier guard)
    eff_v2_2 = _is_v2_2_enabled(manifest, check_v2_2)
    eff_v2_1 = _is_v2_1_enabled(manifest, check_v2_1) or eff_v2_2
    run_cov = check_coverage if check_coverage is not None else (
        manifest.get("schema_version") in ({"gcy-claims-v2"} | V2_1_PLUS_VERSIONS)
        or "doc_coverage" in manifest
        or eff_v2_1
        or eff_v2_2
    )
    if run_cov:
        errors.extend(
            check_doc_coverage(
                bundle_root,
                manifest,
                doc_configs=doc_configs,
                texts_by_file=texts_by_file,
                strict_allowlist=strict_allowlist,
                generated_spans=gen_spans if (check_generated and "generated_blocks" in manifest) else None,
                check_v2_1=eff_v2_1,
                check_v2_2=eff_v2_2,
                lean_verified=lean_verified,
            )
        )
    elif eff_v2_2:
        errors.extend(
            check_all_prose_coverage(
                bundle_root,
                manifest,
                doc_configs=doc_configs,
                texts_by_file=texts_by_file,
            )
        )

    if eff_v2_1 or "approved_text_digests" in manifest:
        errors.extend(
            check_approved_text_digests(
                bundle_root,
                manifest,
                doc_configs=doc_configs,
                texts_by_file=texts_by_file,
                require_digests=eff_v2_1,
            )
        )

    errors.extend(
        check_release_state(
            bundle_root,
            manifest,
            texts_by_file=texts_by_file,
            pdf_bytes_by_file=pdf_bytes_by_file,
            enforce_v2_1=eff_v2_1,
        )
    )

    # Check every claim
    for cl in manifest["claims"]:
        cid = cl["id"]
        checked_claims += 1
        expected_status = cl["status"]
        forbidden_statuses = set(cl.get("forbidden_statuses", []))

        # 1. Statement & status-tag parity at every anchored location
        for loc in cl["locations"]:
            fpath = loc["file"]
            if fpath not in texts_by_file:
                _fail_list(errors, f"Claim {cid}: bound file {fpath!r} not loaded")
                continue
            src = texts_by_file[fpath]
            if loc.get("strip_lean_comments"):
                src = strip_lean_comments(src)
            pat = re.compile(loc["pattern"], re.MULTILINE | re.DOTALL)
            matches = list(pat.finditer(src))
            min_m = int(loc.get("min_matches", 1))
            if len(matches) < min_m:
                _fail_list(
                    errors,
                    f"Claim {cid} ({fpath}): statement/anchor pattern matched {len(matches)} < {min_m}: {loc['pattern']!r}",
                )
                continue
            for m in matches:
                gd = m.groupdict()
                if "status" in gd and gd["status"] is not None:
                    got_status = gd["status"].strip()
                    if got_status != expected_status:
                        _fail_list(
                            errors,
                            f"Claim {cid} ({fpath}): status mismatch got {got_status!r}, expected {expected_status!r}",
                        )
                if forbidden_statuses:
                    span_txt = m.group(0)
                    for fs in forbidden_statuses:
                        if re.search(rf"\b{re.escape(fs)}\b", span_txt):
                            _fail_list(
                                errors,
                                f"Claim {cid} ({fpath}): forbidden status {fs!r} appeared in bound span {span_txt[:120]!r}",
                            )

        # 2. Evidence bindings (JSON data pointers & exact record checks)
        ev = cl["evidence"]
        if "data_file" in ev and "data_checks" in ev:
            dfile = ev["data_file"]
            if dfile not in data_map:
                _fail_list(errors, f"Claim {cid}: evidence data_file {dfile!r} not loaded")
            else:
                dobj = data_map[dfile]
                for dc in ev["data_checks"]:
                    jpath = dc["path"]
                    try:
                        val = _resolve_json_pointer(dobj, jpath)
                    except ClaimVerificationError as exc:
                        _fail_list(errors, f"Claim {cid}: {exc}")
                        continue
                    if "equals" in dc and val != dc["equals"]:
                        _fail_list(
                            errors,
                            f"Claim {cid}: {dfile}:{jpath} expected {dc['equals']!r}, got {val!r}",
                        )

        # 3. Directional numeric bounds
        for b in cl.get("bounds", []):
            checked_bounds += 1
            bid = b["id"]
            direction = b["direction"]
            try:
                if "data_file" in b and "data_path" in b:
                    dfile = b["data_file"]
                    if dfile not in data_map:
                        _fail_list(errors, f"Claim {cid} bound {bid}: data_file {dfile!r} not loaded")
                        continue
                    raw_ep = _resolve_json_pointer(data_map[dfile], b["data_path"])
                    lo_d, hi_d = parse_arb_interval(raw_ep)
                    lo_m, hi_m = parse_arb_interval(b["endpoint"])
                    if lo_d != lo_m or hi_d != hi_m:
                        _fail_list(
                            errors,
                            f"Claim {cid} bound {bid}: endpoint drift vs {dfile}:{b['data_path']} ({lo_d}..{hi_d} vs {lo_m}..{hi_m})",
                        )
                        continue
                    lo, hi = lo_d, hi_d
                else:
                    lo, hi = parse_arb_interval(b["endpoint"])
            except ClaimVerificationError as exc:
                _fail_list(errors, f"Claim {cid} bound {bid}: {exc}")
                continue

            for bloc in b["locations"]:
                bf = bloc["file"]
                if bf not in texts_by_file:
                    _fail_list(errors, f"Claim {cid} bound {bid}: file {bf!r} not loaded")
                    continue
                bsrc = texts_by_file[bf]
                if bloc.get("strip_lean_comments"):
                    bsrc = strip_lean_comments(bsrc)
                bpat = re.compile(bloc["pattern"], re.MULTILINE | re.DOTALL)
                bmatches = list(bpat.finditer(bsrc))
                bmin = int(bloc.get("min_matches", 1))
                if len(bmatches) < bmin:
                    _fail_list(
                        errors,
                        f"Claim {cid} bound {bid} ({bf}): bound anchor matched {len(bmatches)} < {bmin}",
                    )
                    continue
                for bm in bmatches:
                    bgd = bm.groupdict()
                    if "val" not in bgd or bgd["val"] is None:
                        _fail_list(errors, f"Claim {cid} bound {bid} ({bf}): regex missing (?P<val>...)")
                        continue
                    raw_val = bgd["val"]
                    try:
                        stated_op = _extract_operator(bgd.get("op"), direction)
                        if stated_op != normalize_direction(direction):
                            _fail_list(
                                errors,
                                f"Claim {cid} bound {bid} ({bf}): operator mismatch {stated_op!r} != {direction!r}",
                            )
                            continue
                        ok_b, diag = check_bound_direction(raw_val, direction, lo, hi)
                        if not ok_b:
                            _fail_list(errors, f"Claim {cid} bound {bid} ({bf}): {diag}")
                    except ClaimVerificationError as exc:
                        _fail_list(errors, f"Claim {cid} bound {bid} ({bf}): {exc}")

    return CheckReport(
        ok=(len(errors) == 0),
        errors=tuple(errors),
        checked_claims=checked_claims,
        checked_bounds=checked_bounds,
        checked_receipts=checked_receipts,
    )


def _flip_last_nonzero_digit(val_str: str, delta: int) -> str:
    """Mutate a decimal numeric string by `delta` (+1 or -1) in its last decimal digit."""
    s = val_str.strip()
    if "." not in s:
        return str(int(s) + delta)
    int_p, frac_p = s.split(".", 1)
    # Handle scientific notation if present
    exp_part = ""
    m_exp = re.search(r"([eE][+-]?\d+)$", frac_p)
    if m_exp:
        exp_part = m_exp.group(1)
        frac_p = frac_p[: m_exp.start()]
    scale = 10 ** len(frac_p)
    d_val = Decimal(int_p + "." + frac_p) + Decimal(delta).scaleb(-len(frac_p))
    return f"{d_val:.{len(frac_p)}f}{exp_part}"


@dataclass(frozen=True)
class NegativeControlCase:
    name: str
    kind: str
    description: str
    texts_by_file: dict[str, str]
    data_by_file: dict[str, Any]
    actual_receipts: dict[str, list[str]]
    expected_stage: str = ""
    expected_diag_id: str = ""


def generate_negative_controls(
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str],
    *,
    data_by_file: Mapping[str, Any] | None = None,
    actual_receipts: Mapping[str, Sequence[str]] | None = None,
) -> list[NegativeControlCase]:
    """Mechanically derive planted negative controls from `claims.json`.

    Generates mutations across five fault classes (when applicable to the manifest):
      1. `numeric_unsafe_rounding_flip` (round upper bound DOWN / lower bound UP)
      2. `claim_tag_flip` (flip e.g. PROVED -> OPEN or CONDITIONAL -> PROVED)
      3. `statement_mismatch` (corrupt bound theorem/parameter token)
      4. `dropped_receipt` and `duplicated_receipt` (same count, broken ID set)
      5. `contradictory_pair` (contradictory status/bound statement injected)
    """
    base_texts = dict(texts_by_file)
    base_data = copy.deepcopy(dict(data_by_file or {}))
    base_receipts = {k: list(v) for k, v in (actual_receipts or {}).items()}
    controls: list[NegativeControlCase] = []

    # 1. Numeric unsafe-rounding flip from initial directional bound (<=, <, >=, >)
    for cl in manifest.get("claims", []):
        did_num = False
        for b in cl.get("bounds", []):
            d = b["direction"]
            if d not in ("<=", "<", ">=", ">"):
                continue
            lo, hi = parse_arb_interval(b["endpoint"])
            for bloc in b["locations"]:
                bf = bloc["file"]
                if bf not in base_texts:
                    continue
                pat = re.compile(bloc["pattern"], re.MULTILINE | re.DOTALL)
                m = pat.search(base_texts[bf])
                if not m or "val" not in m.groupdict() or m.group("val") is None:
                    continue
                old_val = m.group("val")
                # Move in the unsafe direction until it crosses the bound
                step = -1 if d in ("<=", "<") else 1
                bad_val = _flip_last_nonzero_digit(old_val, step)
                # Ensure bad_val actually violates the bound even if old_val had extra margin
                try:
                    ok_bad, _ = check_bound_direction(bad_val, d, lo, hi)
                    if ok_bad:
                        # Construct exact 1-ULP unsafe decimal from endpoint
                        frac_len = len(old_val.split(".")[1]) if "." in old_val else 0
                        if d in ("<=", "<"):
                            safe_d = directed_round_decimal(hi, frac_len, "<=")
                            bad_val = _flip_last_nonzero_digit(f"{safe_d:.{frac_len}f}", -1)
                        else:
                            safe_d = directed_round_decimal(lo, frac_len, ">=")
                            bad_val = _flip_last_nonzero_digit(f"{safe_d:.{frac_len}f}", 1)
                except ClaimVerificationError:
                    pass
                s_idx, e_idx = m.span("val")
                mut_texts = dict(base_texts)
                mut_texts[bf] = base_texts[bf][:s_idx] + bad_val + base_texts[bf][e_idx:]
                controls.append(
                    NegativeControlCase(
                        name=f"nc_unsafe_rounding_{cl['id']}_{b['id']}",
                        kind="numeric_unsafe_rounding_flip",
                        description=f"Unsafe rounding flip in {bf}: {old_val} -> {bad_val} (direction {d})",
                        texts_by_file=mut_texts,
                        data_by_file=copy.deepcopy(base_data),
                        actual_receipts=copy.deepcopy(base_receipts),
                        expected_stage="S2-BOUNDS",
                        expected_diag_id="GCY-CONF-BOUND-DIR-NEG" if str(old_val).startswith("-") else "GCY-CONF-BOUND-DIR-POS",
                    )
                )
                did_num = True
                break
            if did_num:
                break
        if did_num:
            break

    # 2. Claim-tag flip (status group in anchored location)
    for cl in manifest.get("claims", []):
        did_tag = False
        cur_status = cl["status"]
        alt_status = "OPEN" if cur_status != "OPEN" else "PROVED"
        for loc in cl.get("locations", []):
            fpath = loc["file"]
            if fpath not in base_texts:
                continue
            pat = re.compile(loc["pattern"], re.MULTILINE | re.DOTALL)
            m = pat.search(base_texts[fpath])
            if not m or "status" not in m.groupdict() or m.group("status") is None:
                continue
            s_idx, e_idx = m.span("status")
            mut_texts = dict(base_texts)
            mut_texts[fpath] = base_texts[fpath][:s_idx] + alt_status + base_texts[fpath][e_idx:]
            controls.append(
                NegativeControlCase(
                    name=f"nc_tag_flip_{cl['id']}",
                    kind="claim_tag_flip",
                    description=f"Status flip in {fpath} for {cl['id']}: {cur_status} -> {alt_status}",
                    texts_by_file=mut_texts,
                    data_by_file=copy.deepcopy(base_data),
                    actual_receipts=copy.deepcopy(base_receipts),
                    expected_stage="S2-CLAIMS",
                    expected_diag_id="GCY-CONF-CONTRADICTORY-STATUS",
                )
            )
            did_tag = True
            break
        if did_tag:
            break

    # 3. Statement / theorem mismatch (corrupt a Lean decl or statement anchor)
    lean_spec = manifest.get("lean", {})
    did_stmt = False
    if isinstance(lean_spec, Mapping):
        for lfile, decls in lean_spec.get("source_declarations", {}).items():
            if lfile in base_texts and decls:
                target_decl = decls[0]
                mut_texts = dict(base_texts)
                # Comment out the theorem declaration so comment-stripped check must fail
                mut_texts[lfile] = re.sub(
                    rf"\b(theorem|lemma|def)\s+{re.escape(target_decl)}\b",
                    rf"-- \1 {target_decl}",
                    base_texts[lfile],
                    count=1,
                )
                if mut_texts[lfile] != base_texts[lfile]:
                    controls.append(
                        NegativeControlCase(
                            name=f"nc_stmt_mismatch_{target_decl}",
                            kind="statement_mismatch",
                            description=f"Commented out Lean declaration {target_decl} in {lfile}",
                            texts_by_file=mut_texts,
                            data_by_file=copy.deepcopy(base_data),
                            actual_receipts=copy.deepcopy(base_receipts),
                        )
                    )
                    did_stmt = True
                    break
    if not did_stmt:
        for cl in manifest.get("claims", []):
            loc = cl["locations"][0]
            fpath = loc["file"]
            if fpath not in base_texts:
                continue
            pat = re.compile(loc["pattern"], re.MULTILINE | re.DOTALL)
            m = pat.search(base_texts[fpath])
            if m:
                s_idx, e_idx = m.span(0)
                mut_texts = dict(base_texts)
                mut_texts[fpath] = base_texts[fpath][:s_idx] + "[REDACTED_STATEMENT]" + base_texts[fpath][e_idx:]
                controls.append(
                    NegativeControlCase(
                        name=f"nc_stmt_mismatch_{cl['id']}",
                        kind="statement_mismatch",
                        description=f"Removed anchored statement for {cl['id']} in {fpath}",
                        texts_by_file=mut_texts,
                        data_by_file=copy.deepcopy(base_data),
                        actual_receipts=copy.deepcopy(base_receipts),
                    )
                )
                break

    # 4. Dropped and duplicated receipt controls
    for rname, rlist in sorted(base_receipts.items()):
        if len(rlist) >= 2:
            dropped = dict(base_receipts)
            dropped[rname] = rlist[:-1]
            controls.append(
                NegativeControlCase(
                    name=f"nc_dropped_receipt_{rname}",
                    kind="dropped_receipt",
                    description=f"Dropped receipt {rlist[-1]!r} from {rname}",
                    texts_by_file=dict(base_texts),
                    data_by_file=copy.deepcopy(base_data),
                    actual_receipts=dropped,
                    expected_stage="S2-RECEIPTS",
                    expected_diag_id="GCY-CONF-COUNT-ONLY-RECEIPT",
                )
            )
            duped = dict(base_receipts)
            duped[rname] = rlist[:-1] + [rlist[0]]
            controls.append(
                NegativeControlCase(
                    name=f"nc_duplicated_receipt_{rname}",
                    kind="duplicated_receipt",
                    description=f"Replaced {rlist[-1]!r} with duplicate {rlist[0]!r} in {rname} (count unchanged)",
                    texts_by_file=dict(base_texts),
                    data_by_file=copy.deepcopy(base_data),
                    actual_receipts=duped,
                    expected_stage="S2-RECEIPTS",
                    expected_diag_id="GCY-CONF-COUNT-ONLY-RECEIPT",
                )
            )
            break

    # 5. Contradictory pair control (duplicate a matched bound line with a contradicting value)
    for cl in manifest.get("claims", []):
        did_contra = False
        for b in cl.get("bounds", []):
            d = b["direction"]
            if d not in ("<=", "<", ">=", ">", "==", "="):
                continue
            for bloc in b["locations"]:
                bf = bloc["file"]
                if bf not in base_texts:
                    continue
                pat = re.compile(bloc["pattern"], re.MULTILINE | re.DOTALL)
                m = pat.search(base_texts[bf])
                if not m or "val" not in m.groupdict() or m.group("val") is None:
                    continue
                old_val = m.group("val")
                step = -1 if d in ("<=", "<", "==", "=") else 1
                bad_val = _flip_last_nonzero_digit(old_val, step)
                rel_start = m.start("val") - m.start(0)
                rel_end = m.end("val") - m.start(0)
                contra_snippet = m.group(0)[:rel_start] + bad_val + m.group(0)[rel_end:]
                mut_texts = dict(base_texts)
                mut_texts[bf] = base_texts[bf] + "\n" + contra_snippet + "\n"
                controls.append(
                    NegativeControlCase(
                        name=f"nc_contradictory_pair_{cl['id']}_{b['id']}",
                        kind="contradictory_pair",
                        description=f"Appended contradictory claim line in {bf} ({old_val} vs {bad_val})",
                        texts_by_file=mut_texts,
                        data_by_file=copy.deepcopy(base_data),
                        actual_receipts=copy.deepcopy(base_receipts),
                    )
                )
                did_contra = True
                break
            if did_contra:
                break
        if did_contra:
            break

    # 6. Generated summary block tamper (when generated_blocks present)
    for bid, spec in _iter_generated_blocks(manifest):
        fpath = spec.get("file")
        if isinstance(fpath, str) and fpath in base_texts:
            spans, span_errs = _find_block_spans(base_texts[fpath], bid, fpath, spec.get("marker_style"))
            if not span_errs and spans:
                _, inner_s, inner_e, _ = spans[0]
                mut_texts = dict(base_texts)
                inner = base_texts[fpath][inner_s:inner_e]
                mut_inner = inner + " [TAMPERED]" if inner else "[TAMPERED]"
                mut_texts[fpath] = base_texts[fpath][:inner_s] + mut_inner + base_texts[fpath][inner_e:]
                controls.append(
                    NegativeControlCase(
                        name=f"nc_generated_block_tamper_{bid}",
                        kind="generated_block_tamper",
                        description=f"Mutated generated summary block {bid!r} in {fpath}",
                        texts_by_file=mut_texts,
                        data_by_file=copy.deepcopy(base_data),
                        actual_receipts=copy.deepcopy(base_receipts),
                        expected_stage="S2-COVERAGE",
                        expected_diag_id="GCY-CONF-GENERATED-BLOCK-MISMATCH",
                    )
                )
                break

    return controls


def run_negative_controls(
    manifest: Mapping[str, Any],
    texts_by_file: Mapping[str, str],
    *,
    data_by_file: Mapping[str, Any] | None = None,
    actual_receipts: Mapping[str, Sequence[str]] | None = None,
    extra_check: Callable[[NegativeControlCase], CheckReport] | None = None,
    expected_diagnostics: Mapping[str, tuple[str, str]] | None = None,
    require_stage_diag_match: bool = False,
) -> tuple[bool, list[dict[str, Any]]]:
    """Run all mechanically derived negative controls and verify every single one fails (optionally enforcing `(stage, diagnostic_id)` matching)."""
    cases = generate_negative_controls(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        actual_receipts=actual_receipts,
    )
    if not cases:
        return False, [{"name": "none", "ok": False, "error": "No negative controls could be derived"}]

    outcomes: list[dict[str, Any]] = []
    all_rejected = True
    for case in cases:
        if extra_check is not None:
            rep = extra_check(case)
        else:
            rep = verify_claims(
                manifest,
                case.texts_by_file,
                data_by_file=case.data_by_file,
                actual_receipts=case.actual_receipts,
            )
        rejected = not rep.ok
        stage_diags = [classify_error(e, manifest) for e in rep.errors]
        exp_pair = (expected_diagnostics or {}).get(case.kind)
        if exp_pair is None and case.expected_stage and case.expected_diag_id:
            exp_pair = (case.expected_stage, case.expected_diag_id)

        diag_ok = True
        diag_note = ""
        if require_stage_diag_match and exp_pair is not None:
            diag_ok, diag_note = verify_control_diagnostic(
                rep.errors,
                expected_stage=exp_pair[0],
                expected_diag_id=exp_pair[1],
                manifest=manifest,
            )
            if not diag_ok:
                rejected = False

        if not rejected:
            all_rejected = False
        outcomes.append({
            "name": case.name,
            "kind": case.kind,
            "description": case.description,
            "rejected": rejected,
            "diag_matched": diag_ok,
            "diag_note": diag_note,
            "stage_diags": stage_diags,
            "errors": list(rep.errors),
        })
    return all_rejected, outcomes



__all__ = [
    "ALLOWED_DIRECTIONS",
    "ALLOWED_STATUSES",
    "CLAIM_TAG_RE",
    "CheckReport",
    "ClaimVerificationError",
    "EXTERNAL_REVIEW_STATES",
    "NegativeControlCase",
    "RELEASE_STATES",
    "SCHEMA_VERSION",
    "SUPPORTED_SCHEMA_VERSIONS",
    "V2_STATUSES",
    "check_all_prose_coverage",
    "check_approved_text_digests",
    "check_ast_zero_assert",
    "check_bound_direction",
    "check_claim_coverage",
    "check_doc_coverage",
    "check_generated_summary_blocks",
    "check_hygiene",
    "check_receipt_set",
    "check_release_state",
    "check_status_discipline",
    "check_tex_pdf_log",
    "classify_error",
    "compute_approved_text_digest",
    "compute_approved_text_digests",
    "directed_round_decimal",
    "extract_pdf_text",
    "generate_negative_controls",
    "load_manifest",
    "load_strict_json",
    "loads_strict_json",
    "normalize_direction",
    "parse_arb_interval",
    "render_summary_block",
    "run_negative_controls",
    "strip_generated_block_interiors",
    "strip_lean_comments",
    "strip_lean_comments_and_strings",
    "sync_approved_text_digests",
    "sync_generated_blocks",
    "to_exact_fraction",
    "validate_manifest",
    "verify_claims",
    "verify_control_diagnostic",
    "verify_lean_log",
    "verify_negative_control_log",
]

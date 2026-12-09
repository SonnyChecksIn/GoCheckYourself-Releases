"""Pure verification-only lexical, scanner-relative Lean 4 source scanner (attribute interiors masked, line-anchored declarations; C3-R14-04, C3-R17-02, C3-R17-03).
Library-only subordinate module under B13-R10.1: direct execution exits 2 before any import or I/O regardless of arguments.
External repository enumeration and package-writing authoring functions are excluded from release bundles.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S scripts/verify_receipts.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import re
import sys

PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b"),
    "opaque": re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*opaque\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "partial": re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*partial\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
}

FAST_PRE = re.compile(r"\b(?:sorry|admit|axiom|opaque|native_decide|partial|unsafe)\b")


def _get_authenticated_gcy_claims():
    """Return the pre-authenticated gcy_claims binding from sys.modules without mutating sys.path (C3-R17-02)."""
    mod = sys.modules.get("gcy_claims")
    if mod is None or not hasattr(mod, "strip_lean_comments_and_strings"):
        raise RuntimeError(
            "work/scan_repos.py requires authenticated 'gcy_claims' pre-loaded in sys.modules by scripts/verify_receipts.py"
        )
    return mod


def _mask_preserving_newlines(txt: str, start: int, end: int, buf: list[str]) -> None:
    for idx in range(start, end):
        if txt[idx] != "\n":
            buf[idx] = " "


def _preprocess_lean_literals(txt: str) -> str:
    """Handle Lean raw strings, interpolated `{...}` expressions, and `«...»` identifiers line-preservingly.

    - Masks `r(#+)"..."\\1` raw strings completely.
    - For `s!"..."` / `m!"..."` interpolated strings, keeps `{...}` expression interiors
      exposed for scanning while masking literal text outside `{...}` (and keeping `""` quotes).
    - Masks `@[...]` attribute blocks (including multiline attributes) so attributed `axiom`/`opaque`
      declarations remain line-anchored without breaking 1-based line numbers.
    """
    n = len(txt)
    out = list(txt)
    i = 0
    block_depth = 0

    while i < n:
        ch = txt[i]
        nxt = txt[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and txt[i] != "\n":
                i += 1
            continue

        # Raw string: r#"..."# / r##"..."##
        if ch == "r" and nxt == "#":
            j = i + 1
            while j < n and txt[j] == "#":
                j += 1
            if j < n and txt[j] == '"':
                hashes = txt[i + 1 : j]
                close_seq = '"' + hashes
                end_pos = txt.find(close_seq, j + 1)
                if end_pos != -1:
                    _mask_preserving_newlines(txt, i, end_pos + len(close_seq), out)
                    i = end_pos + len(close_seq)
                    continue

        # Interpolated string: s!"..." or m!"..."
        if ch in ("s", "m") and nxt == "!" and i + 2 < n and txt[i + 2] == '"':
            # Mask prefix `s!` and opening quote
            out[i] = " "
            out[i + 1] = " "
            out[i + 2] = " "
            k = i + 3
            while k < n:
                ck = txt[k]
                if ck == "\\":
                    if k + 1 < n:
                        _mask_preserving_newlines(txt, k, k + 2, out)
                        k += 2
                    else:
                        _mask_preserving_newlines(txt, k, k + 1, out)
                        k += 1
                elif ck == '"':
                    out[k] = " "
                    k += 1
                    break
                elif ck == "{":
                    out[k] = " "
                    k += 1
                    brace_depth = 1
                    in_inner_str = False
                    while k < n and brace_depth > 0:
                        ik = txt[k]
                        if in_inner_str:
                            if ik == "\\" and k + 1 < n:
                                k += 2
                                continue
                            if ik == '"':
                                in_inner_str = False
                        else:
                            if ik == '"':
                                in_inner_str = True
                            elif ik == "{":
                                brace_depth += 1
                            elif ik == "}":
                                brace_depth -= 1
                                if brace_depth == 0:
                                    out[k] = " "
                                    k += 1
                                    break
                        k += 1
                else:
                    if ck != "\n":
                        out[k] = " "
                    k += 1
            i = k
            continue

        # Normal string literal: skip past it so `@[` inside string is not touched here
        if ch == '"':
            k = i + 1
            while k < n:
                if txt[k] == "\\" and k + 1 < n:
                    k += 2
                    continue
                if txt[k] == '"':
                    k += 1
                    break
                k += 1
            i = k
            continue

        # French-quoted identifier «...»
        if ch == "«":
            end_q = txt.find("»", i + 1)
            if end_q != -1 and "\n" not in txt[i:end_q]:
                _mask_preserving_newlines(txt, i, end_q + 1, out)
                i = end_q + 1
                continue

        # Attribute block @[...]
        if ch == "@" and nxt == "[":
            k = i + 2
            br_depth = 1
            in_attr_str = False
            while k < n and br_depth > 0:
                ak = txt[k]
                if in_attr_str:
                    if ak == "\\" and k + 1 < n:
                        k += 2
                        continue
                    if ak == '"':
                        in_attr_str = False
                else:
                    if ak == '"':
                        in_attr_str = True
                    elif ak == "[":
                        br_depth += 1
                    elif ak == "]":
                        br_depth -= 1
                k += 1
            _mask_preserving_newlines(txt, i, k, out)
            i = k
            continue

        i += 1

    return "".join(out)


def scan_lean_text(txt: str, rel: str = "<mem>", *, strip_fn=None) -> dict:
    """Count token occurrences, matching lines, and hit flags after Lean comment/string/attribute stripping."""
    preprocessed = _preprocess_lean_literals(txt)
    strip_comments = strip_fn if strip_fn is not None else _get_authenticated_gcy_claims().strip_lean_comments_and_strings
    clean_text = strip_comments(preprocessed)
    occ_hits = {k: [] for k in PATTERNS}
    line_counts = {k: 0 for k in PATTERNS}
    file_hit = {k: False for k in PATTERNS}
    for idx, line in enumerate(clean_text.split("\n"), 1):
        if not FAST_PRE.search(line):
            continue
        snippet = line.strip()[:120]
        for k, pat in PATTERNS.items():
            matches = list(pat.finditer(line))
            if matches:
                line_counts[k] += 1
                file_hit[k] = True
                for _m in matches:
                    occ_hits[k].append(f"{rel}:{idx}: {snippet}")
    return {
        "counts": {k: len(v) for k, v in occ_hits.items()},
        "matching_lines": line_counts,
        "file_hit": file_hit,
        "hits": occ_hits,
    }

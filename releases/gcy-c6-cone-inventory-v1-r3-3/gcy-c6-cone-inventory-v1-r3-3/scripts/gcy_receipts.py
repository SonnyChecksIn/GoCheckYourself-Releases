#!/usr/bin/env python3
"""Canonical shared receipt, exact-identifier, kill-test, mutation, and toolchain verifier (gcy_receipts v1.2).

Pure Python 3 standard library only, zero AST assert statements, library-only module (direct execution exits 2 before any import or I/O).
Implements Batch 13 Final Standard Rules R1, R2, R3, R6, R9, and R10.
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: gcy_receipts.py is a library module only; run the bundle root verifier instead.\n")
    raise SystemExit(2)

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping, Sequence

SCHEMA_VERSION = "gcy-receipts-v1.2"
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
DEFAULT_LEAN_DECL_RE = re.compile(
    r"^\s*(?:theorem|lemma|def|axiom|opaque|inductive|structure)\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?:\.\{[^}]*\})?",
    re.MULTILINE,
)
PRINT_AXIOMS_RE = re.compile(
    r"^\s*'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


def parse_kv_receipt(
    text: str,
    required_keys: Sequence[str],
    *,
    allowed_keys: Sequence[str] | None = None,
    header_end_marker: str | None = None,
    label: str = "receipt",
) -> tuple[dict[str, str], list[str]]:
    """Parse strict `key: value` or `key=value` receipt headers with exact singleton enforcement (R1).

    Rejects missing keys, duplicate keys (whether identical or contradictory), empty values,
    malformed lines in the header region, and unexpected keys when `allowed_keys` is provided.
    """
    errs: list[str] = []
    parsed: dict[str, str] = {}
    allowed_set = set(required_keys) | (set(allowed_keys) if allowed_keys is not None else set())

    lines = text.splitlines()
    if header_end_marker is not None:
        bound_idx = None
        for idx, line in enumerate(lines):
            if line.strip() == header_end_marker:
                bound_idx = idx
                break
        if bound_idx is None:
            return {}, [f"{label}: missing header_end_marker {header_end_marker!r}"]
        lines = lines[:bound_idx]

    kv_re = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_.-]*)\s*[:=]\s*(.*?)\s*$")
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        m = kv_re.match(raw)
        if not m:
            errs.append(f"{label}:{lineno}: malformed key-value header line {s[:80]!r}")
            continue
        key, val = m.group(1), m.group(2)
        if not val:
            errs.append(f"{label}:{lineno}: empty value for receipt key {key!r}")
            continue
        if key in parsed:
            if parsed[key] == val:
                errs.append(f"{label}:{lineno}: duplicate identical receipt field {key!r} ({val!r})")
            else:
                errs.append(
                    f"{label}:{lineno}: contradictory duplicate receipt field {key!r}: "
                    f"{parsed[key]!r} vs {val!r}"
                )
            continue
        if allowed_keys is not None and key not in allowed_set:
            errs.append(f"{label}:{lineno}: unexpected receipt field {key!r}")
            continue
        parsed[key] = val

    for rk in required_keys:
        if rk not in parsed:
            errs.append(f"{label}: missing required receipt field {rk!r}")

    return parsed, errs


def require_singleton_rc(
    text: str,
    field_name: str,
    expected_rc: int,
    *,
    command_rc: int | None = None,
    sep_chars: Sequence[str] = ("=", ":"),
    label: str = "receipt",
) -> list[str]:
    """Enforce exact singleton occurrence of an integer exit-code field and cross-check `command_rc` (R1).

    Uses whole-token boundaries so e.g. `OTHER_NANODA_RC=1` does not match `NANODA_RC`,
    and catches non-integer values for the field as malformed rather than silently skipping them.
    """
    errs: list[str] = []
    if not text or not text.strip():
        return [f"{label}: empty text when checking singleton {field_name}"]

    seps = "".join(re.escape(s) for s in sep_chars)
    tok_re = re.compile(rf"(?<![A-Za-z0-9_]){re.escape(field_name)}\s*[{seps}]\s*([^\s|,;]+)")
    matches = tok_re.findall(text)
    if not matches:
        return [f"{label}: missing required exit-code field {field_name}"]
    if len(matches) > 1:
        uniq = sorted(set(matches))
        kind = "contradictory" if len(uniq) > 1 else "duplicate"
        return [f"{label}: {kind} {field_name} fields (expected singleton, found {len(matches)}: {matches})"]

    raw_val = matches[0]
    if not re.fullmatch(r"-?\d+", raw_val):
        return [f"{label}: malformed integer {field_name}={raw_val!r}"]

    got_rc = int(raw_val)
    if got_rc != expected_rc:
        errs.append(f"{label}: {field_name}={got_rc} != expected {expected_rc}")
    if command_rc is not None and got_rc != command_rc:
        errs.append(f"{label}: receipt {field_name}={got_rc} contradicts recorded command_rc={command_rc}")
    return errs


def extract_exact_identifiers(
    text: str,
    decl_re: str | re.Pattern[str] = DEFAULT_LEAN_DECL_RE,
    *,
    required_exact: Sequence[str],
    forbidden_exact: Sequence[str] = (),
    strip_universe_suffix: bool = True,
    reject_duplicates: bool = False,
    label: str = "receipt",
) -> tuple[set[str], list[str]]:
    """Extract exact full identifiers via structural line/regex parsing into a set (never substring matching, R1)."""
    errs: list[str] = []
    pat = decl_re if isinstance(decl_re, re.Pattern) else re.compile(decl_re, re.MULTILINE)
    found_counts: dict[str, int] = {}
    for m in pat.finditer(text):
        ident = m.group(1).strip()
        if strip_universe_suffix and ".{" in ident:
            ident = ident.split(".{", 1)[0]
        found_counts[ident] = found_counts.get(ident, 0) + 1

    found_set = set(found_counts.keys())
    req_set = set(required_exact)
    forb_set = set(forbidden_exact)

    missing = sorted(req_set - found_set)
    if missing:
        errs.append(f"{label}: missing exact identifier(s): {missing} (parsed={sorted(found_set)})")

    if reject_duplicates:
        dups = sorted(k for k in req_set if found_counts.get(k, 0) > 1)
        if dups:
            errs.append(f"{label}: duplicate exact identifier(s): {dups}")

    forb_hits = sorted(forb_set & found_set)
    if forb_hits:
        errs.append(f"{label}: forbidden exact identifier(s) present: {forb_hits}")

    return found_set, errs


def check_exact_hash_field(
    text: str,
    field_name: str,
    expected_sha256: str,
    *,
    sep_chars: Sequence[str] = ("=", ":"),
    label: str = "receipt",
) -> list[str]:
    """Require a single exact full 64-hex SHA-256 field (no prefix match, no duplicates/contradictions, R1)."""
    exp = expected_sha256.strip().lower()
    if not HEX64_RE.fullmatch(exp):
        return [f"{label}: expected_sha256 for {field_name} is not a 64-hex digest: {expected_sha256!r}"]

    seps = "".join(re.escape(s) for s in sep_chars)
    tok_re = re.compile(rf"(?<![A-Za-z0-9_]){re.escape(field_name)}\s*[{seps}]\s*([^\s|,;]+)")
    matches = tok_re.findall(text)
    if not matches:
        return [f"{label}: missing required hash field {field_name}"]
    if len(matches) > 1:
        uniq = sorted(set(matches))
        kind = "contradictory" if len(uniq) > 1 else "duplicate"
        return [f"{label}: {kind} hash field {field_name} (expected singleton, found {len(matches)}: {matches})"]

    got = matches[0].strip().lower()
    if not HEX64_RE.fullmatch(got):
        return [f"{label}: malformed 64-hex {field_name}={got!r} (prefixes disallowed)"]
    if got != exp:
        return [f"{label}: {field_name} mismatch: got {got}, expected {exp}"]
    return []


def check_toolchain_manifest(
    toolchain_obj: Mapping[str, Any],
    required_fields: Sequence[str] = ("python_version",),
    *,
    hash_fields: Sequence[str] = (),
    verify_python_major_minor: bool = True,
    label: str = "toolchain",
) -> list[str]:
    """Validate frozen toolchain metadata recorded once in manifest (R6)."""
    errs: list[str] = []
    if not isinstance(toolchain_obj, Mapping):
        return [f"{label}: toolchain manifest entry must be a mapping"]

    for key in required_fields:
        val = toolchain_obj.get(key)
        if not isinstance(val, str) or not val.strip():
            errs.append(f"{label}: missing non-empty required toolchain field {key!r}")

    for hf in hash_fields:
        val = toolchain_obj.get(hf)
        if not isinstance(val, str) or not HEX64_RE.fullmatch(val.strip().lower()):
            errs.append(f"{label}: toolchain hash field {hf!r} must be a 64-hex sha256, got {val!r}")

    if verify_python_major_minor and isinstance(toolchain_obj.get("python_version"), str):
        pv = toolchain_obj["python_version"].strip()
        m = re.match(r"^(\d+)\.(\d+)\.\d+", pv)
        if not m:
            errs.append(f"{label}: malformed python_version {pv!r} (expected X.Y.Z)")
        else:
            cur = f"{sys.version_info.major}.{sys.version_info.minor}"
            rec = f"{m.group(1)}.{m.group(2)}"
            if rec != cur:
                errs.append(f"{label}: recorded Python {pv} does not match runtime {cur}")

    return errs


def run_kill_test(
    control_name: str,
    run_control_on: Callable[[], tuple[bool, str]],
    run_control_disabled: Callable[[], tuple[bool, str]],
) -> tuple[bool, str]:
    """Verify non-vacuity of a planted control via R2 mechanism kill test.

    1) With production mechanism ON (`run_control_on`), planted control input MUST be rejected (`ok is False`).
    2) With targeted mechanism stubbed out (`run_control_disabled`), rejection MUST disappear (`ok is True`).
    If the rejection persists when the mechanism is disabled, the control is vacuous.
    """
    ok_on, detail_on = run_control_on()
    if ok_on:
        return False, f"kill-test({control_name}): control failed to reject even with mechanism ON ({detail_on})"

    ok_off, detail_off = run_control_disabled()
    if not ok_off:
        return (
            False,
            f"kill-test({control_name}): VACUOUS CONTROL — still rejected after disabling targeted mechanism ({detail_off})",
        )
    return True, f"kill-test({control_name}): non-vacuous (ON->reject [{detail_on}], DISABLED->accept)"


def _resign_sha256sums(root: Path) -> None:
    lines: list[str] = []
    for p in sorted(root.rglob("*")):
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            if rel == "SHA256SUMS.txt":
                continue
            h = hashlib.sha256(p.read_bytes()).hexdigest()
            lines.append(f"{h}  {rel}")
    (root / "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _apply_one_mutation(work_root: Path, mut: Mapping[str, Any]) -> str:
    kind = mut["kind"]
    rel = mut.get("file", "")
    fpath = work_root / rel if rel else None

    if kind == "duplicate_receipt_field":
        txt = fpath.read_text(encoding="utf-8")
        needle = mut["line"]
        if needle not in txt:
            return f"needle missing for {kind}: {needle!r}"
        txt = txt.replace(needle, needle + "\n" + needle, 1)
        fpath.write_text(txt, encoding="utf-8")
    elif kind == "contradict_receipt_field":
        txt = fpath.read_text(encoding="utf-8")
        append_line = mut["append_line"]
        anchor = mut.get("before_marker")
        if anchor and anchor in txt:
            txt = txt.replace(anchor, append_line + "\n" + anchor, 1)
        else:
            txt = txt.rstrip("\n") + "\n" + append_line + "\n"
        fpath.write_text(txt, encoding="utf-8")
    elif kind == "flip_exit_code":
        txt = fpath.read_text(encoding="utf-8")
        old_s, new_s = mut["old"], mut["new"]
        if old_s not in txt:
            return f"old exit code string missing: {old_s!r}"
        fpath.write_text(txt.replace(old_s, new_s, 1), encoding="utf-8")
    elif kind == "extend_identifier":
        txt = fpath.read_text(encoding="utf-8")
        old_id, new_id = mut["old"], mut["new"]
        if old_id not in txt:
            return f"identifier missing: {old_id!r}"
        fpath.write_text(txt.replace(old_id, new_id, 1), encoding="utf-8")
    elif kind == "swap_sibling_hash":
        txt = fpath.read_text(encoding="utf-8")
        old_h, new_h = mut["old"], mut["new"]
        if old_h not in txt:
            return f"old hash missing: {old_h!r}"
        fpath.write_text(txt.replace(old_h, new_h, 1), encoding="utf-8")
    elif kind == "drop_file":
        if not fpath.is_file():
            return f"drop target missing: {rel}"
        fpath.unlink()
    elif kind == "add_file":
        fpath.parent.mkdir(parents=True, exist_ok=True)
        fpath.write_text(mut.get("content", "unexpected extra file\n"), encoding="utf-8")
    elif kind == "inject_pyc":
        fpath.parent.mkdir(parents=True, exist_ok=True)
        fpath.write_bytes(b"\x00\x00\x00\x00planted_pyc_artifact")
    elif kind == "truncate_log":
        fpath.write_text(mut.get("content", "checked\n"), encoding="utf-8")
    elif kind == "off_by_one_total":
        txt = fpath.read_text(encoding="utf-8")
        old_n, new_n = mut["old"], mut["new"]
        if old_n not in txt:
            return f"numeric total missing: {old_n!r}"
        fpath.write_text(txt.replace(old_n, new_n, 1), encoding="utf-8")
    else:
        return f"unknown mutation kind: {kind!r}"

    if mut.get("resign_sha256sums", False) and (work_root / "SHA256SUMS.txt").is_file():
        _resign_sha256sums(work_root)
    return ""


def run_l3_mutation_attack(
    bundle_root: Path | str,
    verify_cmd: Sequence[str],
    mutations: Sequence[Mapping[str, Any]],
    *,
    scratch_parent: Path | str,
    timeout_s: int = 120,
) -> tuple[bool, list[dict[str, Any]]]:
    """Execute Lead's Batch 13 Rule R3 automatic mutation attack against a sealed bundle copy.

    Copies `bundle_root` into isolated subdirectories under `scratch_parent`, applies each mutation
    (re-signing `SHA256SUMS.txt` when configured so semantic receipt checks are attacked directly),
    runs `verify_cmd`, cleans up every temporary directory, and requires 0 surviving mutations.
    """
    src = Path(bundle_root).resolve()
    scratch = Path(scratch_parent).resolve()
    scratch.mkdir(parents=True, exist_ok=True)

    results: list[dict[str, Any]] = []
    all_rejected = True

    for idx, mut in enumerate(mutations):
        mname = str(mut.get("name", f"mut_{idx}"))
        wdir = scratch / f"l3_{idx}_{re.sub(r'[^A-Za-z0-9_-]+', '_', mname)}"
        shutil.rmtree(wdir, ignore_errors=True)
        try:
            shutil.copytree(src, wdir)
            setup_err = _apply_one_mutation(wdir, mut)
            if setup_err:
                all_rejected = False
                results.append({"name": mname, "rejected": False, "rc": -1, "detail": f"SETUP_ERROR: {setup_err}"})
                continue

            env = os.environ.copy()
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            proc = subprocess.run(
                list(verify_cmd),
                cwd=wdir,
                env=env,
                capture_output=True,
                timeout=timeout_s,
            )
            out = (proc.stdout + b"\n" + proc.stderr).decode("utf-8", "replace").strip()
            last_line = out.splitlines()[-1] if out else ""
            rejected = proc.returncode != 0
            if not rejected:
                all_rejected = False
            results.append({
                "name": mname,
                "kind": mut.get("kind"),
                "rejected": rejected,
                "rc": proc.returncode,
                "detail": last_line[:220],
            })
        finally:
            shutil.rmtree(wdir, ignore_errors=True)

    return all_rejected, results


def _strict_pairs_hook(label: str) -> Callable[[list[tuple[str, Any]]], dict[str, Any]]:
    def _hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    return _hook


def _reject_constant(tok: str, *, label: str = "json") -> Any:
    raise ValueError(f"{label}: forbidden non-standard JSON constant {tok!r}")


def loads_strict_json(text: str, *, label: str = "json") -> Any:
    """Strictly parse JSON, rejecting duplicate keys at any depth, NaN/Infinity constants, and trailing data."""
    decoder = json.JSONDecoder(
        object_pairs_hook=_strict_pairs_hook(label),
        parse_constant=lambda tok: _reject_constant(tok, label=label),
    )
    s = text.lstrip()
    if not s:
        raise ValueError(f"{label}: empty JSON input")
    obj, end_idx = decoder.raw_decode(s)
    if s[end_idx:].strip():
        raise ValueError(f"{label}: unexpected trailing data after JSON value")
    return obj


def load_strict_json(path: Path | str, *, label: str | None = None) -> Any:
    """Read a UTF-8 JSON file and parse it strictly (rejecting duplicate keys)."""
    p = Path(path)
    return loads_strict_json(p.read_text(encoding="utf-8"), label=label or p.name)


def check_exact_file_inventory(
    actual_files: Iterable[str],
    expected_files: Iterable[str],
    *,
    excluded: Iterable[str] = ("SHA256SUMS.txt",),
    reject_pycache: bool = True,
    label: str = "inventory",
) -> list[str]:
    """Enforce exact sealed file-set equality and reject `.pyc`/`.pyo`/`__pycache__` artifacts."""
    errs: list[str] = []
    actual_norm = {str(p).replace("\\", "/") for p in actual_files}
    expected_norm = {str(p).replace("\\", "/") for p in expected_files}
    excluded_norm = {str(p).replace("\\", "/") for p in excluded}

    if reject_pycache:
        bad_pyc = sorted(
            p for p in actual_norm
            if p.endswith((".pyc", ".pyo")) or "__pycache__" in p.split("/")
        )
        if bad_pyc:
            errs.append(f"{label}: forbidden bytecode/pycache file(s): {bad_pyc}")

    present = actual_norm - excluded_norm
    missing = sorted(expected_norm - present)
    extra = sorted(present - expected_norm)
    if missing:
        errs.append(f"{label}: missing required file(s): {missing}")
    if extra:
        errs.append(f"{label}: unexpected extra file(s): {extra}")
    return errs


def check_pinned_json_fields(
    obj: Any,
    expected_map: Mapping[str, Any],
    *,
    label: str = "json",
) -> list[str]:
    """Verify pinned dot-path values in a parsed JSON object (catching tampered/mutated fields)."""
    errs: list[str] = []
    for pointer, expected_val in expected_map.items():
        cur = obj
        ok = True
        for seg in pointer.split("."):
            if isinstance(cur, Mapping):
                if seg not in cur:
                    errs.append(f"{label}: missing pinned key {seg!r} in {pointer!r}")
                    ok = False
                    break
                cur = cur[seg]
            elif isinstance(cur, list):
                if not re.fullmatch(r"\d+", seg) or int(seg) >= len(cur):
                    errs.append(f"{label}: invalid list index {seg!r} in {pointer!r}")
                    ok = False
                    break
                cur = cur[int(seg)]
            else:
                errs.append(f"{label}: cannot traverse into {type(cur).__name__} at {seg!r} in {pointer!r}")
                ok = False
                break
        if ok and (type(cur) is not type(expected_val) or cur != expected_val):
            errs.append(f"{label}: pinned {pointer}={cur!r} != expected {expected_val!r}")
    return errs


def check_pinned_file_digests(
    root: Path | str,
    expected_digests: Mapping[str, str],
    *,
    label: str = "digests",
) -> list[str]:
    """Verify on-disk SHA-256 digests match a hardcoded mapping {rel_path: 64-hex}."""
    base = Path(root)
    errs: list[str] = []
    for rel, exp_raw in sorted(expected_digests.items()):
        exp = str(exp_raw).strip().lower()
        if not HEX64_RE.fullmatch(exp):
            errs.append(f"{label}: invalid expected sha256 for {rel!r}: {exp_raw!r}")
            continue
        fp = base / rel
        if not fp.is_file():
            errs.append(f"{label}: missing pinned file {rel!r}")
            continue
        got = hashlib.sha256(fp.read_bytes()).hexdigest().lower()
        if got != exp:
            errs.append(f"{label}: sha256 mismatch for {rel!r} (got {got}, expected {exp})")
    return errs



STRICT_SHA256SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")


def parse_strict_sha256sums(raw_bytes: bytes, *, label: str = "SHA256SUMS.txt") -> tuple[dict[str, str], list[str]]:
    """Parse canonical SHA256SUMS.txt per B13-R10.3.

    Enforces: LF endings only (no CR), trailing LF, no empty lines,
    lowercase 64-hex digest, exactly two ASCII spaces, canonical relative path
    (no leading './', no '*', no leading '/', no '//', no '..', no '\\',
    no trailing whitespace, no tabs), strictly sorted paths, no duplicates.
    """
    errs: list[str] = []
    entries: dict[str, str] = {}
    if b"\r" in raw_bytes:
        errs.append(f"{label}: CR/CRLF line endings forbidden (LF required)")
        return entries, errs
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        errs.append(f"{label}: invalid UTF-8: {exc}")
        return entries, errs
    if not text or not text.endswith("\n"):
        errs.append(f"{label}: empty or missing trailing LF")
        return entries, errs
    lines = text[:-1].split("\n")
    paths: list[str] = []
    for idx, line in enumerate(lines, 1):
        m = STRICT_SHA256SUM_LINE_RE.fullmatch(line)
        if not m:
            errs.append(f"{label}:{idx}: non-canonical manifest line grammar: {line!r}")
            continue
        digest, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/"):
            errs.append(f"{label}:{idx}: non-canonical path {rel!r}")
            continue
        if rel in entries:
            errs.append(f"{label}:{idx}: duplicate path {rel!r}")
            continue
        entries[rel] = digest
        paths.append(rel)
    if paths != sorted(paths):
        errs.append(f"{label}: manifest paths are not strictly sorted")
    return entries, errs


__all__ = [
    "DEFAULT_LEAN_DECL_RE",
    "HEX64_RE",
    "PRINT_AXIOMS_RE",
    "SCHEMA_VERSION",
    "STRICT_SHA256SUM_LINE_RE",
    "parse_strict_sha256sums",
    "check_exact_file_inventory",
    "check_exact_hash_field",
    "check_pinned_file_digests",
    "check_pinned_json_fields",
    "check_toolchain_manifest",
    "extract_exact_identifiers",
    "load_strict_json",
    "loads_strict_json",
    "parse_kv_receipt",
    "require_singleton_rc",
    "run_kill_test",
    "run_l3_mutation_attack",
]

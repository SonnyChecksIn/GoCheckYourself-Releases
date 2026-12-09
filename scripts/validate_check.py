#!/usr/bin/env python3
"""validate_check.py — Strict External Check Schema Validator & Clean Replay Runner.

Validates external verification check JSON records (`checks/<slug>/<check_id>.json`)
against `schema/check.schema.json`, `registry/releases.json`, and
`releases/<slug>/ZENODO-MIRROR.json`, and optionally replays the referenced
release in a clean environment using its recorded verifier.

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python3 -B -O -I -S`). Fails closed on any schema, path, registry,
or checksum mismatch.

Usage:
  python3 -B -O -I -S scripts/validate_check.py checks/<slug>/<check_id>.json
  python3 -B -O -I -S scripts/validate_check.py --replay checks/<slug>/<check_id>.json
  python3 -B -O -I -S scripts/validate_check.py --replay --out-json /tmp/out.json checks/<slug>/<check_id>.json
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCHEMA_PATH = REPO_ROOT / "schema" / "check.schema.json"
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
RELEASES_DIR = REPO_ROOT / "releases"

CHECK_ID_RE = re.compile(r"^[a-z0-9][a-z0-9._-]{2,79}$")
SLUG_RE = re.compile(r"^gcy-[a-z0-9-]+$")
RECORD_ID_RE = re.compile(r"^[0-9]+$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
HTTPS_RE = re.compile(r"^https://[^\s\"'<>]+$")

VALID_RESULTS = ("pass", "fail")
VALID_ROUTES = ("web", "github", "api")
VALID_STATUSES = (
    "Received",
    "Replaying",
    "Shown",
    "Contradicted",
    "Not shown",
    "Listed",
)
REQUIRED_FIELDS = (
    "check_id",
    "slug",
    "zenodo_record_id",
    "archive_sha256",
    "command_run",
    "python_version",
    "os",
    "cpu",
    "result",
    "final_output_line",
    "route",
    "status",
)
OPTIONAL_FIELDS = (
    "log_sha256",
    "log_url",
    "submitter_credit",
)
ALL_FIELDS = frozenset(REQUIRED_FIELDS + OPTIONAL_FIELDS)


class CheckValidationError(RuntimeError):
    """Raised when an external check fails schema, path, or registry validation."""


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_schema() -> dict[str, Any]:
    if not SCHEMA_PATH.is_file():
        raise CheckValidationError(f"Missing schema file: {SCHEMA_PATH}")
    try:
        doc = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise CheckValidationError(f"Invalid JSON in {SCHEMA_PATH.name}: {exc}") from exc
    if not isinstance(doc, dict):
        raise CheckValidationError("schema/check.schema.json root must be a JSON object")
    if "2020-12" not in str(doc.get("$schema", "")):
        raise CheckValidationError("schema/check.schema.json missing 2020-12 $schema URI")
    if doc.get("additionalProperties") is not False:
        raise CheckValidationError("schema/check.schema.json must set additionalProperties=false")
    if tuple(doc.get("required", [])) != REQUIRED_FIELDS:
        raise CheckValidationError("schema/check.schema.json required field list drifted")
    props = doc.get("properties", {})
    if not isinstance(props, dict) or set(props.keys()) != set(ALL_FIELDS):
        raise CheckValidationError("schema/check.schema.json properties set drifted")
    if tuple(props.get("status", {}).get("enum", [])) != VALID_STATUSES:
        raise CheckValidationError("schema/check.schema.json status enum drifted")
    if tuple(props.get("result", {}).get("enum", [])) != VALID_RESULTS:
        raise CheckValidationError("schema/check.schema.json result enum drifted")
    if tuple(props.get("route", {}).get("enum", [])) != VALID_ROUTES:
        raise CheckValidationError("schema/check.schema.json route enum drifted")
    return doc


def load_registry() -> dict[str, dict[str, Any]]:
    if not REGISTRY_PATH.is_file():
        raise CheckValidationError(f"Missing registry file: {REGISTRY_PATH}")
    try:
        reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise CheckValidationError(f"Invalid JSON in registry/releases.json: {exc}") from exc
    releases = reg.get("releases")
    if not isinstance(releases, list) or not releases:
        raise CheckValidationError("registry/releases.json contains no releases")
    by_slug: dict[str, dict[str, Any]] = {}
    for entry in releases:
        slug = entry.get("slug")
        if isinstance(slug, str) and slug:
            by_slug[slug] = entry
    return by_slug


def _check_nonempty_str(data: dict[str, Any], key: str, max_len: int, errors: list[str]) -> None:
    val = data.get(key)
    if not isinstance(val, str) or not val.strip() or len(val) > max_len:
        errors.append(f"Field {key!r} must be a non-empty string (<= {max_len} chars)")


def validate_check_object(
    data: Any,
    registry_by_slug: dict[str, dict[str, Any]],
    *,
    file_path: Path | None = None,
    require_received: bool = False,
) -> tuple[list[str], dict[str, Any] | None]:
    errors: list[str] = []
    if not isinstance(data, dict):
        return ["Top-level JSON value must be an object"], None

    keys = set(data.keys())
    missing = [k for k in REQUIRED_FIELDS if k not in keys]
    if missing:
        errors.append(f"Missing required field(s): {', '.join(missing)}")
    extra = sorted(keys - set(ALL_FIELDS))
    if extra:
        errors.append(f"Unexpected field(s) disallowed by schema: {', '.join(extra)}")

    check_id = data.get("check_id")
    if not isinstance(check_id, str) or not CHECK_ID_RE.match(check_id):
        errors.append("Field 'check_id' must match ^[a-z0-9][a-z0-9._-]{2,79}$")

    slug = data.get("slug")
    if not isinstance(slug, str) or not SLUG_RE.match(slug):
        errors.append("Field 'slug' must match ^gcy-[a-z0-9-]+$")

    record_id = data.get("zenodo_record_id")
    if not isinstance(record_id, str) or not RECORD_ID_RE.match(record_id):
        errors.append("Field 'zenodo_record_id' must be a numeric string matching ^[0-9]+$")

    archive_sha = data.get("archive_sha256")
    if not isinstance(archive_sha, str) or not SHA256_RE.match(archive_sha):
        errors.append("Field 'archive_sha256' must be 64 lowercase hex characters")

    _check_nonempty_str(data, "command_run", 500, errors)
    _check_nonempty_str(data, "python_version", 120, errors)
    _check_nonempty_str(data, "os", 120, errors)
    _check_nonempty_str(data, "cpu", 120, errors)
    _check_nonempty_str(data, "final_output_line", 500, errors)

    if data.get("result") not in VALID_RESULTS:
        errors.append(f"Field 'result' must be one of {list(VALID_RESULTS)}")

    if data.get("route") not in VALID_ROUTES:
        errors.append(f"Field 'route' must be one of {list(VALID_ROUTES)}")

    status = data.get("status")
    if status not in VALID_STATUSES:
        errors.append(f"Field 'status' must be one of {list(VALID_STATUSES)}")
    elif require_received and status != "Received":
        errors.append(f"New intake check must have status 'Received', got {status!r}")

    if "log_sha256" in data and data["log_sha256"] is not None:
        val = data["log_sha256"]
        if not isinstance(val, str) or not SHA256_RE.match(val):
            errors.append("Field 'log_sha256' must be null or 64 lowercase hex characters")

    if "log_url" in data and data["log_url"] is not None:
        val = data["log_url"]
        if not isinstance(val, str) or len(val) > 500 or not HTTPS_RE.match(val):
            errors.append("Field 'log_url' must be null or an https:// URL (<= 500 chars)")

    if "submitter_credit" in data and data["submitter_credit"] is not None:
        val = data["submitter_credit"]
        if not isinstance(val, str) or len(val) > 120:
            errors.append("Field 'submitter_credit' must be null or a string (<= 120 chars)")

    # Path consistency: checks/<slug>/<check_id>.json
    if file_path is not None:
        if file_path.suffix != ".json":
            errors.append(f"Check file must have .json extension, got {file_path.name!r}")
        if isinstance(check_id, str) and file_path.stem != check_id:
            errors.append(
                f"Filename stem {file_path.stem!r} does not match check_id {check_id!r}"
            )
        parent_name = file_path.parent.name
        if isinstance(slug, str) and parent_name != slug:
            errors.append(
                f"Parent directory {parent_name!r} does not match slug {slug!r}"
            )
        try:
            rel_parts = file_path.resolve().relative_to(REPO_ROOT.resolve()).parts
        except ValueError:
            rel_parts = ()
        if rel_parts:
            if len(rel_parts) != 3 or rel_parts[0] != "checks":
                errors.append(
                    f"In-repo check path must be checks/<slug>/<check_id>.json, got {'/'.join(rel_parts)!r}"
                )

    # Cross-check against registry/releases.json and releases/<slug>/ZENODO-MIRROR.json
    rel_entry: dict[str, Any] | None = None
    if isinstance(slug, str) and SLUG_RE.match(slug):
        rel_entry = registry_by_slug.get(slug)
        if rel_entry is None:
            errors.append(f"Unknown release slug {slug!r} (not in registry/releases.json)")
        else:
            exp_rec = str(rel_entry.get("zenodo_record_id", ""))
            if record_id != exp_rec:
                errors.append(
                    f"zenodo_record_id mismatch for {slug}: submitted {record_id!r}, registry has {exp_rec!r}"
                )
            exp_sha = str(rel_entry.get("archive_sha256", ""))
            if archive_sha != exp_sha:
                errors.append(
                    f"archive_sha256 mismatch for {slug}: submitted {archive_sha!r}, registry has {exp_sha!r}"
                )
            mirror_path = RELEASES_DIR / slug / "ZENODO-MIRROR.json"
            if not mirror_path.is_file():
                errors.append(f"Missing mirror manifest releases/{slug}/ZENODO-MIRROR.json")
            else:
                try:
                    mirror = json.loads(mirror_path.read_text(encoding="utf-8"))
                    m_sha = str(mirror.get("archive", {}).get("sha256", ""))
                    if m_sha != archive_sha:
                        errors.append(
                            f"archive_sha256 mismatch vs ZENODO-MIRROR.json for {slug}"
                        )
                except json.JSONDecodeError as exc:
                    errors.append(f"Invalid ZENODO-MIRROR.json for {slug}: {exc}")

    return errors, rel_entry


def verify_bundle_sha256sums(bundle_root: Path) -> tuple[int, list[str]]:
    sums_path = bundle_root / "SHA256SUMS.txt"
    if not sums_path.is_file():
        return 0, [f"Missing SHA256SUMS.txt in {bundle_root.name}"]
    lines = [l.strip() for l in sums_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    if not lines:
        return 0, ["Empty SHA256SUMS.txt"]
    errs: list[str] = []
    checked = 0
    for line in lines:
        parts = line.split(None, 1)
        if len(parts) != 2:
            errs.append(f"Malformed SHA256SUMS line: {line!r}")
            continue
        expected, rel = parts[0].lower(), parts[1].strip().lstrip("*")
        if rel.startswith("./"):
            rel = rel[2:]
        fp = bundle_root / rel
        if not fp.is_file():
            errs.append(f"Missing payload file: {rel}")
            continue
        if sha256_file(fp) != expected:
            errs.append(f"SHA-256 mismatch on {rel}")
        checked += 1
    return checked, errs


def find_lean_4341() -> str | None:
    exe = "lean.exe" if os.name == "nt" else "lean"
    candidates: list[Path] = []
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        candidates.append(Path(env_bin))
    home = Path.home()
    candidates.append(home / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / exe)
    candidates.append(home / ".elan" / "bin" / exe)
    on_path = shutil.which("lean")
    if on_path:
        candidates.append(Path(on_path))
    for cand in candidates:
        if not cand.is_file():
            continue
        try:
            proc = subprocess.run(
                [str(cand), "--version"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=15,
                check=False,
            )
            if proc.returncode == 0 and "4.34.1" in (proc.stdout + proc.stderr):
                return str(cand)
        except OSError:
            continue
    return None


def replay_release(
    check_data: dict[str, Any],
    rel_entry: dict[str, Any],
    *,
    skip_lean: bool = False,
    timeout: int = 1800,
) -> dict[str, Any]:
    slug = str(rel_entry["slug"])
    slug_dir = RELEASES_DIR / slug
    mirror_path = slug_dir / "ZENODO-MIRROR.json"
    mirror = json.loads(mirror_path.read_text(encoding="utf-8"))
    bundle_root = slug_dir / str(rel_entry["bundle_root_dir"])
    if not bundle_root.is_dir():
        raise CheckValidationError(f"Missing bundle directory releases/{slug}/{rel_entry['bundle_root_dir']}")

    checked, sum_errs = verify_bundle_sha256sums(bundle_root)
    if sum_errs:
        raise CheckValidationError(f"Mirror SHA256SUMS failed for {slug}: {sum_errs[:3]}")

    verifier_rel = (
        mirror.get("unpacked_layout", {}).get("verifier_relpath")
        or rel_entry.get("verification", {}).get("verifier_relpath")
        or "scripts/verify_bundle.py"
    )
    if not isinstance(verifier_rel, str) or verifier_rel.startswith("/") or ".." in Path(verifier_rel).parts:
        raise CheckValidationError(f"Unsafe recorded verifier path: {verifier_rel!r}")
    verifier_path = bundle_root / verifier_rel
    if not verifier_path.is_file():
        raise CheckValidationError(f"Recorded verifier not found: {verifier_rel}")

    src = verifier_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(verifier_path))
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    has_skip_lean = "--skip-lean" in src
    has_lean_arg = '"--lean"' in src or "'--lean'" in src

    py_flags = ["-B", "-O", "-I"] if n_asserts == 0 else ["-B", "-I"]
    deps = list(rel_entry.get("verification", {}).get("python_dependencies", []))
    if deps == ["stdlib"]:
        py_flags.append("-S")

    cmd = [sys.executable, *py_flags, verifier_rel]
    lean_modules = int(rel_entry.get("lean", {}).get("modules", 0))
    lean_bin = find_lean_4341() if (lean_modules > 0 and not skip_lean) else None
    if skip_lean and has_skip_lean:
        cmd.append("--skip-lean")
    elif lean_modules > 0 and not skip_lean:
        if lean_bin is None:
            raise CheckValidationError(f"Release {slug} requires Lean 4.34.1 for replay, but lean 4.34.1 was not found")
        if has_lean_arg:
            cmd.extend(["--lean", lean_bin])

    # Strip PYTHON* and GCY_TRUSTED_START for clean isolated execution
    clean_env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
    }
    if lean_bin is not None:
        clean_env["LEAN_BIN"] = lean_bin
        clean_env["PATH"] = str(Path(lean_bin).parent) + os.pathsep + clean_env.get("PATH", "")

    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(bundle_root),
        env=clean_env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )
    elapsed = round(time.monotonic() - t0, 2)

    out_lines = [l.strip() for l in proc.stdout.splitlines() if l.strip()]
    err_lines = [l.strip() for l in proc.stderr.splitlines() if l.strip()]
    final_line = out_lines[-1] if out_lines else (err_lines[-1] if err_lines else "")

    replay_result = "pass" if proc.returncode == 0 else "fail"
    submitted_result = str(check_data["result"])
    # Shown requires clean replay to succeed AND match a submitted passing check.
    # Any disagreement or failing clean replay yields Contradicted.
    verdict = "Shown" if (submitted_result == "pass" and replay_result == "pass") else "Contradicted"

    return {
        "check_id": check_data["check_id"],
        "slug": slug,
        "zenodo_record_id": check_data["zenodo_record_id"],
        "archive_sha256": check_data["archive_sha256"],
        "submitted_result": submitted_result,
        "submitted_final_output_line": check_data["final_output_line"],
        "verifier_relpath": verifier_rel,
        "python_flags": " ".join(py_flags),
        "sha256sums_checked": checked,
        "replay_exit_code": proc.returncode,
        "replay_result": replay_result,
        "replay_final_output_line": final_line,
        "elapsed_seconds": elapsed,
        "verdict": verdict,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate external check JSON files and optionally replay their mirrored releases."
    )
    parser.add_argument("files", nargs="+", help="Path(s) to checks/<slug>/<check_id>.json")
    parser.add_argument("--replay", action="store_true", help="Re-run each release with its recorded verifier")
    parser.add_argument("--skip-lean", action="store_true", help="Pass --skip-lean where supported during replay")
    parser.add_argument("--require-received", action="store_true", help="Require status == 'Received'")
    parser.add_argument(
        "--fail-on-contradicted",
        action="store_true",
        help="Exit non-zero if any replayed check yields verdict Contradicted",
    )
    parser.add_argument("--out-json", type=str, default=None, help="Write validation/replay summary JSON to path")
    parser.add_argument("--timeout", type=int, default=1800, help="Per-release replay timeout in seconds")
    args = parser.parse_args(argv)

    try:
        load_schema()
        registry_by_slug = load_registry()
    except CheckValidationError as exc:
        print(f"VALIDATION_SETUP_FAIL: {exc}", file=sys.stderr)
        return 1

    results: list[dict[str, Any]] = []
    any_error = False
    any_contradicted = False

    for raw_path in args.files:
        fp = Path(raw_path)
        entry_report: dict[str, Any] = {
            "file": str(raw_path),
            "valid": False,
            "errors": [],
        }
        if not fp.is_file():
            entry_report["errors"].append(f"File not found: {raw_path}")
            results.append(entry_report)
            any_error = True
            continue
        try:
            data = json.loads(fp.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            entry_report["errors"].append(f"Malformed JSON: {exc}")
            results.append(entry_report)
            any_error = True
            continue

        errs, rel_entry = validate_check_object(
            data,
            registry_by_slug,
            file_path=fp,
            require_received=args.require_received,
        )
        if errs or rel_entry is None:
            entry_report["errors"] = errs
            results.append(entry_report)
            any_error = True
            continue

        entry_report["valid"] = True
        entry_report["check_id"] = data["check_id"]
        entry_report["slug"] = data["slug"]
        entry_report["status"] = data["status"]

        if args.replay:
            try:
                rep = replay_release(
                    data,
                    rel_entry,
                    skip_lean=args.skip_lean,
                    timeout=args.timeout,
                )
                entry_report["replay"] = rep
                entry_report["verdict"] = rep["verdict"]
                if rep["verdict"] != "Shown":
                    any_contradicted = True
                print(
                    f"[REPLAY] {data['slug']}/{data['check_id']}: verdict={rep['verdict']} "
                    f"(submitted={rep['submitted_result']}, replay={rep['replay_result']}, "
                    f"rc={rep['replay_exit_code']}, {rep['elapsed_seconds']}s)",
                    flush=True,
                )
            except (CheckValidationError, subprocess.TimeoutExpired, OSError) as exc:
                entry_report["errors"].append(f"Replay execution failed: {exc}")
                entry_report["verdict"] = "Contradicted"
                any_error = True
                any_contradicted = True
        else:
            print(
                f"[VALID] {data['slug']}/{data['check_id']} (status={data['status']}, route={data['route']})",
                flush=True,
            )
        results.append(entry_report)

    summary = {
        "schema": "schema/check.schema.json",
        "checked_files": len(results),
        "all_valid": not any_error,
        "any_contradicted": any_contradicted,
        "results": results,
    }
    if args.out_json:
        out_p = Path(args.out_json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")

    if any_error:
        for item in results:
            for e in item["errors"]:
                print(f"FAIL {item['file']}: {e}", file=sys.stderr)
        return 1
    if args.fail_on_contradicted and any_contradicted:
        print("FAIL: one or more replayed checks yielded verdict Contradicted", file=sys.stderr)
        return 2

    print("CHECK_VALIDATION_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

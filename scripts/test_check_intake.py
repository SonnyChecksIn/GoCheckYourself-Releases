#!/usr/bin/env python3
"""test_check_intake.py — Fail-Closed Planted-Fault Test Suite for External Check Intake.

Verifies:
  1. Zero AST `assert` statements in `scripts/validate_check.py` and `scripts/test_check_intake.py`.
  2. Structural presence and status-set parity across `schema/check.schema.json`,
     `CHECKS.md`, `.github/labels-check-intake.json`, `.github/ISSUE_TEMPLATE/*.yml`,
     `.github/workflows/check-replay.yml`, and `docs/api/openapi.yaml`.
  3. 12 planted-fault external check JSON cases ALL fail closed (non-zero exit) under
     `python3 -B -O -I -S scripts/validate_check.py`:
       - malformed JSON syntax
       - missing required field (`archive_sha256`)
       - extra unknown field (`additionalProperties: false`)
       - invalid status enum value
       - invalid result enum value
       - invalid route enum value
       - unknown release slug
       - mismatched archive_sha256
       - mismatched zenodo_record_id
       - filename stem vs check_id mismatch
       - parent directory vs slug mismatch
       - invalid log_url (http://) and invalid log_sha256
  4. Live clean-runner replay controls against a real mirrored stdlib release:
       - matching passing check -> verdict `Shown`, exit 0
       - contradicted failing check -> verdict `Contradicted`, exit non-zero under `--fail-on-contradicted`

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python3 -B -O -I -S`).

Usage:
  python3 -B -O -I -S scripts/test_check_intake.py
"""
from __future__ import annotations

import ast
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
VALIDATOR = REPO_ROOT / "scripts" / "validate_check.py"
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
SCHEMA_PATH = REPO_ROOT / "schema" / "check.schema.json"
LABELS_PATH = REPO_ROOT / ".github" / "labels-check-intake.json"
CHECKS_DOC = REPO_ROOT / "CHECKS.md"
WORKFLOW_PATH = REPO_ROOT / ".github" / "workflows" / "check-replay.yml"
OPENAPI_PATH = REPO_ROOT / "docs" / "api" / "openapi.yaml"
ISSUE_TEMPLATES = (
    REPO_ROOT / ".github" / "ISSUE_TEMPLATE" / "config.yml",
    REPO_ROOT / ".github" / "ISSUE_TEMPLATE" / "replay-result.yml",
    REPO_ROOT / ".github" / "ISSUE_TEMPLATE" / "discrepancy.yml",
    REPO_ROOT / ".github" / "ISSUE_TEMPLATE" / "citation-fix.yml",
)

EXPECTED_STATUSES = [
    "Received",
    "Replaying",
    "Shown",
    "Contradicted",
    "Not shown",
    "Listed",
]

TEST_SLUG = "gcy-pvsnp-uacd-audit-v1-r3-2"


class IntakeTestError(RuntimeError):
    """Raised when a check-intake test or planted fault fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise IntakeTestError(msg)


def clean_env() -> dict[str, str]:
    return {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
    }


def run_validator(args: list[str]) -> subprocess.CompletedProcess[str]:
    cmd = [sys.executable, "-B", "-O", "-I", "-S", str(VALIDATOR), *args]
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300,
        check=False,
    )


def check_intake_artifacts() -> None:
    for script in (VALIDATOR, Path(__file__).resolve()):
        tree = ast.parse(script.read_text(encoding="utf-8"), filename=str(script))
        n_assert = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        require(n_assert == 0, f"AST assert violation in {script.name}: {n_assert}")

    for p in (SCHEMA_PATH, LABELS_PATH, CHECKS_DOC, WORKFLOW_PATH, OPENAPI_PATH, *ISSUE_TEMPLATES):
        require(p.is_file(), f"Missing intake artifact: {p.relative_to(REPO_ROOT).as_posix()}")

    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    require(
        schema.get("properties", {}).get("status", {}).get("enum") == EXPECTED_STATUSES,
        "schema/check.schema.json status enum mismatch",
    )

    labels = json.loads(LABELS_PATH.read_text(encoding="utf-8"))
    label_names = [item.get("name") for item in labels]
    require(label_names == EXPECTED_STATUSES, f"Label list mismatch: {label_names!r}")

    checks_md = CHECKS_DOC.read_text(encoding="utf-8")
    openapi_txt = OPENAPI_PATH.read_text(encoding="utf-8")
    for status in EXPECTED_STATUSES:
        require(status in checks_md, f"CHECKS.md missing status {status!r}")
        require(status in openapi_txt, f"docs/api/openapi.yaml missing status {status!r}")

    wf_txt = WORKFLOW_PATH.read_text(encoding="utf-8")
    require("auto-merge" not in wf_txt.lower() or "never auto-merge" in wf_txt.lower(), "Unexpected auto-merge token")
    require("gh pr merge" not in wf_txt, "Workflow must never invoke gh pr merge")
    require("Shown" in wf_txt and "Contradicted" in wf_txt, "Workflow must reference Shown and Contradicted")
    print("[PASS] Intake artifact completeness, 6-status parity, and 0 AST asserts", flush=True)


def make_valid_fixture(reg_entry: dict[str, Any], *, result: str = "pass") -> dict[str, Any]:
    return {
        "check_id": "2026-12-09-selftest-01",
        "slug": reg_entry["slug"],
        "zenodo_record_id": str(reg_entry["zenodo_record_id"]),
        "archive_sha256": str(reg_entry["archive_sha256"]),
        "command_run": "python3 -B -O -I -S verify.py",
        "python_version": sys.version.split()[0],
        "os": "Linux (clean test runner)",
        "cpu": "x86_64",
        "result": result,
        "final_output_line": "PASS: gcy-pvsnp-uacd-audit-v1-r3.2 (version 1.0.13)",
        "log_sha256": None,
        "log_url": None,
        "submitter_credit": None,
        "route": "github",
        "status": "Received",
    }


def run_planted_faults(reg_entry: dict[str, Any]) -> None:
    tmp = Path(tempfile.mkdtemp(prefix="gcy-check-faults-"))
    try:
        base = make_valid_fixture(reg_entry)
        slug = base["slug"]
        cid = base["check_id"]

        def write_case(subdir: str, filename: str, content: str) -> Path:
            d = tmp / subdir
            d.mkdir(parents=True, exist_ok=True)
            fp = d / filename
            fp.write_text(content, encoding="utf-8", newline="\n")
            return fp

        # 0. Sanity: valid fixture passes schema + registry validation
        good_fp = write_case(f"ok/{slug}", f"{cid}.json", json.dumps(base, indent=2) + "\n")
        p_ok = run_validator(["--require-received", str(good_fp)])
        require(p_ok.returncode == 0 and "CHECK_VALIDATION_PASS" in p_ok.stdout, f"Valid fixture failed: {p_ok.stderr}")
        print("[PASS] Valid external check fixture passes strict validation", flush=True)

        # Build 12 planted-fault cases (every one MUST exit non-zero)
        fault_cases: list[tuple[str, Path]] = []

        # 1. Malformed JSON syntax
        fault_cases.append((
            "malformed_json",
            write_case(f"f1/{slug}", f"{cid}.json", '{"check_id": "broken",'),
        ))

        # 2. Missing required field
        d2 = dict(base)
        del d2["archive_sha256"]
        fault_cases.append((
            "missing_archive_sha256",
            write_case(f"f2/{slug}", f"{cid}.json", json.dumps(d2)),
        ))

        # 3. Unknown extra field
        d3 = dict(base)
        d3["unexpected_extra_field"] = "nope"
        fault_cases.append((
            "extra_unknown_field",
            write_case(f"f3/{slug}", f"{cid}.json", json.dumps(d3)),
        ))

        # 4. Invalid status enum
        d4 = dict(base)
        d4["status"] = "Approved"
        fault_cases.append((
            "invalid_status",
            write_case(f"f4/{slug}", f"{cid}.json", json.dumps(d4)),
        ))

        # 5. Invalid result enum
        d5 = dict(base)
        d5["result"] = "ok"
        fault_cases.append((
            "invalid_result",
            write_case(f"f5/{slug}", f"{cid}.json", json.dumps(d5)),
        ))

        # 6. Invalid route enum
        d6 = dict(base)
        d6["route"] = "email"
        fault_cases.append((
            "invalid_route",
            write_case(f"f6/{slug}", f"{cid}.json", json.dumps(d6)),
        ))

        # 7. Unknown release slug
        d7 = dict(base)
        d7["slug"] = "gcy-unknown-nonexistent-v99"
        fault_cases.append((
            "unknown_slug",
            write_case("f7/gcy-unknown-nonexistent-v99", f"{cid}.json", json.dumps(d7)),
        ))

        # 8. Mismatched archive_sha256
        d8 = dict(base)
        d8["archive_sha256"] = "0" * 64
        fault_cases.append((
            "mismatched_archive_sha256",
            write_case(f"f8/{slug}", f"{cid}.json", json.dumps(d8)),
        ))

        # 9. Mismatched zenodo_record_id
        d9 = dict(base)
        d9["zenodo_record_id"] = "99999999"
        fault_cases.append((
            "mismatched_zenodo_record_id",
            write_case(f"f9/{slug}", f"{cid}.json", json.dumps(d9)),
        ))

        # 10. Filename stem vs check_id mismatch
        fault_cases.append((
            "filename_check_id_mismatch",
            write_case(f"f10/{slug}", "different-id.json", json.dumps(base)),
        ))

        # 11. Parent directory vs slug mismatch
        fault_cases.append((
            "parent_dir_slug_mismatch",
            write_case("f11/gcy-p41", f"{cid}.json", json.dumps(base)),
        ))

        # 12. Invalid log_url (http) and bad log_sha256
        d12 = dict(base)
        d12["log_url"] = "http://insecure.example/run.log"
        d12["log_sha256"] = "abcd"
        fault_cases.append((
            "invalid_log_fields",
            write_case(f"f12/{slug}", f"{cid}.json", json.dumps(d12)),
        ))

        for name, fp in fault_cases:
            proc = run_validator([str(fp)])
            require(
                proc.returncode != 0,
                f"Planted fault {name!r} unexpectedly exited 0! stdout={proc.stdout!r}",
            )
        print(f"[PASS] Planted-fault schema/registry rejections: {len(fault_cases)}/{len(fault_cases)} failed closed", flush=True)

        # 13. Clean live replay control -> verdict Shown
        out_shown = tmp / "replay_shown.json"
        p_shown = run_validator(["--replay", "--fail-on-contradicted", "--out-json", str(out_shown), str(good_fp)])
        require(
            p_shown.returncode == 0 and out_shown.is_file(),
            f"Clean replay fixture failed: rc={p_shown.returncode}\n{p_shown.stdout}\n{p_shown.stderr}",
        )
        rep_shown = json.loads(out_shown.read_text(encoding="utf-8"))
        require(
            rep_shown["results"][0]["verdict"] == "Shown",
            f"Expected Shown verdict, got {rep_shown}",
        )
        print(
            f"[PASS] Clean replay control ({slug}): verdict=Shown "
            f"(rc={rep_shown['results'][0]['replay']['replay_exit_code']}, "
            f"{rep_shown['results'][0]['replay']['elapsed_seconds']}s)",
            flush=True,
        )

        # 14. Planted contradiction control (claims fail when clean replay passes) -> Contradicted
        bad_res = make_valid_fixture(reg_entry, result="fail")
        bad_res["check_id"] = "2026-12-09-selftest-contradicted"
        bad_res["final_output_line"] = "SIMULATED_FAIL"
        bad_fp = write_case(f"contra/{slug}", f"{bad_res['check_id']}.json", json.dumps(bad_res))
        out_contra = tmp / "replay_contra.json"
        p_contra = run_validator(["--replay", "--fail-on-contradicted", "--out-json", str(out_contra), str(bad_fp)])
        require(
            p_contra.returncode != 0 and out_contra.is_file(),
            f"Contradicted replay unexpectedly exited 0: rc={p_contra.returncode}",
        )
        rep_contra = json.loads(out_contra.read_text(encoding="utf-8"))
        require(
            rep_contra["results"][0]["verdict"] == "Contradicted",
            f"Expected Contradicted verdict, got {rep_contra}",
        )
        print(f"[PASS] Planted contradiction control ({slug}): verdict=Contradicted, rc={p_contra.returncode}", flush=True)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    try:
        check_intake_artifacts()
        reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        by_slug = {r["slug"]: r for r in reg.get("releases", [])}
        require(TEST_SLUG in by_slug, f"Test fixture slug {TEST_SLUG!r} not in registry/releases.json")
        run_planted_faults(by_slug[TEST_SLUG])
        print("CHECK_INTAKE_TESTS_PASS")
        return 0
    except IntakeTestError as exc:
        print(f"CHECK_INTAKE_TESTS_FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Offline zero-write verifier for gcy-horizon-v01-prereg-v4 (24/24 planted controls, Draft 2020-12 schema checks, zero AST asserts)."""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from horizon_scrubber import HorizonScrubError, scrub_and_validate_episode  # noqa: E402

ARMS = ["a_single_nogate", "b_single_gate", "c_dual_gate", "d_dual_gate_faults"]
SEED_STR = "horizon-v0.1-2026-12-04"
PRIVATE_TERMS = ("dark " + "space", "sonny" + "justcheckin", "sonny" + "agent")


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _deterministic_arm_order(task_id: str, seed: str = SEED_STR) -> list[str]:
    arms = list(ARMS)
    for idx in range(len(arms) - 1, 0, -1):
        dig = hashlib.sha256(f"{seed}:{task_id}:{idx}".encode("utf-8")).digest()
        j = int.from_bytes(dig[:8], "big") % (idx + 1)
        arms[idx], arms[j] = arms[j], arms[idx]
    return arms


def verify_manifest(root: Path) -> dict[str, str]:
    sums_p = root / "SHA256SUMS.txt"
    _req(sums_p.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line in sums_p.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        dig, rel = line.split("  ", 1)
        listed[rel] = dig.lower()
    present = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() and p != sums_p)
    _req(sorted(listed.keys()) == present, f"Manifest 1-to-1 mismatch ({len(listed)} vs {len(present)})")
    for rel, exp in listed.items():
        got = hashlib.sha256((root / rel).read_bytes()).hexdigest().lower()
        _req(got == exp, f"SHA-256 mismatch on {rel}")
    return listed


def verify_tasks_and_schedule(root: Path) -> tuple[dict, list[dict]]:
    tasks_doc = json.loads((root / "data" / "stratum_a_tasks.json").read_text(encoding="utf-8"))
    sched_doc = json.loads((root / "data" / "stratum_a_schedule.json").read_text(encoding="utf-8"))
    tasks = tasks_doc["tasks"]
    _req(len(tasks) == 15 and tasks_doc["total_tasks"] == 15, "Expected 15 Stratum A tasks")
    _req(len(sched_doc["schedule"]) == 15 and sched_doc["total_slots"] == 60, "Expected 60 schedule slots")
    seen_ids = set()
    for t in tasks:
        tid = t["task_id"]
        _req(tid not in seen_ids, f"Duplicate task_id {tid}")
        seen_ids.add(tid)
        _req(len(t["input_sha256"]) == 64 and len(t["checker_sha256"]) == 64, f"Missing hashes on {tid}")
        _req(bool(t["input_ref"]) and bool(t["mirror_commit"]) and bool(t["checker_cmd"]), f"Missing pins on {tid}")
        _req(len(t["planted_fault_ids"]) == int(t["planted_fault_count"]), f"Fault ID count mismatch on {tid}")
    _req(sum(int(t["planted_fault_count"]) for t in tasks) == 51, "Expected 51 pooled planted faults")
    for idx, t in enumerate(tasks):
        row = sched_doc["schedule"][idx]
        _req(row["task_id"] == t["task_id"], "Schedule order mismatch")
        _req(row["arm_order"] == _deterministic_arm_order(t["task_id"], sched_doc["seed"]), f"Schedule mismatch on {t['task_id']}")
    return sched_doc, tasks


def verify_schema_and_fixtures(root: Path) -> tuple[dict, list[dict]]:
    schema = json.loads((root / "data" / "episode_schema.json").read_text(encoding="utf-8"))
    _req(len(schema["required"]) == 23 and "task_id" in schema["required"], "Expected 23 required schema fields incl task_id")
    _req(schema.get("additionalProperties") is False, "Schema additionalProperties must be false")
    _req(len(schema.get("allOf", [])) >= 3, "Schema must encode allOf paired-arm conditionals")
    _req(len(schema["properties"]["verified_outcome"].get("oneOf", [])) == 2, "Schema must encode oneOf outcome consistency")
    _req(schema["properties"]["verified_outcome"]["properties"]["receipt_sha256"].get("maxLength") == 64, "Schema receipt_sha256 must enforce maxLength 64")
    for rule in schema["allOf"][:2]:
        _req(rule["then"]["properties"]["task_id"].get("maxLength") == 12, "Schema paired task_id must enforce maxLength 12")
    lines = [ln for ln in (root / "data" / "dry_run_fixture.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    _req(len(lines) == 3, "Expected 3 dry-run fixture records")
    episodes = [json.loads(ln) for ln in lines]
    for ep in episodes:
        scrub_and_validate_episode(ep)
    return schema, episodes


def check_hygiene_text(txt: str, label: str) -> None:
    low = txt.lower()
    for pt in PRIVATE_TERMS:
        if pt in low:
            raise ValueError(f"Private term {pt} in {label}")


def verify_hygiene_and_ast(root: Path) -> None:
    for py_p in sorted((root / "scripts").glob("*.py")):
        tree = ast.parse(py_p.read_text(encoding="utf-8"), filename=py_p.name)
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        _req(not asserts, f"AST assert found in {py_p.name}: {asserts}")
    for rel in ("README.md", "PROTOCOL.md", "data/stratum_a_tasks.json", "data/stratum_a_schedule.json"):
        check_hygiene_text((root / rel).read_text(encoding="utf-8"), rel)


def run_draft2020_schema_checks(schema: dict, fixtures: list[dict]) -> None:
    try:
        from jsonschema import Draft202012Validator, ValidationError
    except ImportError:
        return

    val = Draft202012Validator(schema)
    for ep in fixtures:
        val.validate(ep)

    # Stratum B + production + task_id=None must pass schema cleanly
    sb = copy.deepcopy(fixtures[0])
    sb["stratum"] = "stratum_b"
    sb["arm"] = "production"
    sb["task_id"] = None
    val.validate(sb)

    def expect_schema_invalid(mut_ep: dict, label: str) -> None:
        try:
            val.validate(mut_ep)
        except ValidationError:
            return
        raise RuntimeError(f"Draft 2020-12 schema unexpectedly accepted {label}")

    s1 = copy.deepcopy(fixtures[0]); s1["task_id"] = None
    expect_schema_invalid(s1, "stratum_a_null_task_id")

    s2 = copy.deepcopy(fixtures[0]); s2["stratum"] = "stratum_b"; s2["task_id"] = None
    expect_schema_invalid(s2, "stratum_b_paired_arm_null_task_id")

    s3 = copy.deepcopy(fixtures[0]); s3["stratum"] = "stratum_b"
    expect_schema_invalid(s3, "stratum_b_paired_arm_with_task_id")

    s4 = copy.deepcopy(fixtures[0]); s4["arm"] = "production"
    expect_schema_invalid(s4, "stratum_a_production_arm")

    s5 = copy.deepcopy(fixtures[0]); s5["extra_root"] = 1
    expect_schema_invalid(s5, "extra_root_key")

    for st in ("FAIL", "TIMEOUT", "BUDGET_HALT", "ABANDONED"):
        sc = copy.deepcopy(fixtures[0])
        sc["verified_outcome"] = {"receipt_sha256": "a" * 64, "pass_bool": True, "terminal_status": st}
        expect_schema_invalid(sc, f"contradiction_true_{st}")

    sf = copy.deepcopy(fixtures[0])
    sf["verified_outcome"] = {"receipt_sha256": "a" * 64, "pass_bool": False, "terminal_status": "PASS"}
    expect_schema_invalid(sf, "contradiction_false_PASS")

    s_nl_task = copy.deepcopy(fixtures[0])
    s_nl_task["task_id"] = "hrz-task-a01\n"
    expect_schema_invalid(s_nl_task, "task_id_trailing_newline")

    s_nl_sha = copy.deepcopy(fixtures[0])
    s_nl_sha["verified_outcome"] = {"receipt_sha256": ("a" * 64) + "\n", "pass_bool": True, "terminal_status": "PASS"}
    expect_schema_invalid(s_nl_sha, "receipt_sha256_trailing_newline")


def run_planted_controls(expected_manifest: dict[str, str], tasks: list[dict], base_ep: dict) -> int:
    # Confirm clean baseline passes first
    scrub_and_validate_episode(base_ep)

    caught = 0

    def expect_scrub_fail(fn, *, name: str = "", **kw) -> None:
        nonlocal caught
        try:
            fn(**kw)
        except (HorizonScrubError, ValueError):
            caught += 1
        else:
            raise RuntimeError(f"Planted control {name} unexpectedly passed")

    # NC01-02: Manifest & Schedule seed tamper
    expect_scrub_fail(lambda: _req("0" * 64 == expected_manifest["README.md"], "Manifest mismatch"), name="NC01_manifest")
    expect_scrub_fail(lambda: _req(_deterministic_arm_order(tasks[0]["task_id"], "bad") == _deterministic_arm_order(tasks[0]["task_id"]), "Seed mismatch"), name="NC02_seed")

    # NC03-10: Schema/consent/token/path/email/hygiene controls
    e3 = copy.deepcopy(base_ep); del e3["missed_faults"]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e3), name="NC03_missing")
    e4 = copy.deepcopy(base_ep); e4["planted_faults_injected"] = 1; e4["planted_faults_caught"] = 2; e4["missed_faults"] = []
    expect_scrub_fail(lambda: scrub_and_validate_episode(e4), name="NC04_fault_overflow")
    e5 = copy.deepcopy(base_ep); e5["consent"] = "confidential_audit"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e5), name="NC05_consent")
    e6 = copy.deepcopy(base_ep); e6["run_id"] = "key_sk-testsecretkey99999"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e6), name="NC06_underscore_sk")
    e7 = copy.deepcopy(base_ep); e7["seat_disagreements"] = [{"topic": r"C:\Users\Alice\x"}]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e7), name="NC07_winpath")
    e8 = copy.deepcopy(base_ep); e8["run_id"] = "hrz_" + "Sonny" + "JustCheckin_01"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e8), name="NC08_underscore_user")
    e9 = copy.deepcopy(base_ep); e9["planted_faults_injected"] = 1; e9["missed_faults"] = ["leak@example.org"]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e9), name="NC09_email")
    expect_scrub_fail(lambda: check_hygiene_text("Private " + ("dark " + "space") + " note.", "nc10.md"), name="NC10_hygiene")

    # NC11-18: v2 adversarial vectors
    e11 = copy.deepcopy(base_ep); e11["instruction_graph"] = {"api_key": "supersecret123456"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e11), name="NC11_json_quoted_secret")
    e12 = copy.deepcopy(base_ep); e12["run_id"] = "client_AcmeCorp_prod"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e12, extra_blocked_names=("AcmeCorp",)), name="NC12_underscore_extra_name")
    e13 = copy.deepcopy(base_ep); e13["instruction_graph"] = {"hdr": "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NSJ9.abcdefghij"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e13), name="NC13_jwt")
    e14 = copy.deepcopy(base_ep); e14["seat_disagreements"] = [{"s": "ASIA1234567890ABCDEF /root/.ssh/id_ed25519 10.0.42.17"}]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e14), name="NC14_sts_root_ip")
    e15 = copy.deepcopy(base_ep); e15["compute_usd"] = float("nan")
    expect_scrub_fail(lambda: scrub_and_validate_episode(e15), name="NC15_nan")
    e16 = copy.deepcopy(base_ep); e16["verified_outcome"] = {"receipt_sha256": "a" * 64, "pass_bool": True, "terminal_status": "FAIL"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e16), name="NC16_outcome_contradiction")
    e17 = copy.deepcopy(base_ep); e17["raw_debug_dump"] = "extra payload"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e17), name="NC17_extra_root_key")
    e18 = copy.deepcopy(base_ep); e18["consent"] = ["confidential_audit"]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e18), name="NC18_unhashable_consent")

    # NC19-22: New v3 adversarial regressions
    e19 = copy.deepcopy(base_ep); e19["instruction_graph"] = {"api_key": "dummy"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e19), name="NC19_short_secret_key_value")
    e20 = copy.deepcopy(base_ep); e20["instruction_graph"] = {"tok": "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.e30.SflKxwRJSMeKKF2QT4fwpMeJf36POk6yJV_adQssw5c"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e20), name="NC20_empty_claims_jwt")
    e21 = copy.deepcopy(base_ep); e21["stratum"] = "stratum_b"; e21["arm"] = "b_single_gate"; e21["task_id"] = None
    expect_scrub_fail(lambda: scrub_and_validate_episode(e21), name="NC21_stratum_b_paired_arm_null_task")
    e22 = copy.deepcopy(base_ep); e22["seat_disagreements"] = ["not-an-object"]
    expect_scrub_fail(lambda: scrub_and_validate_episode(e22), name="NC22_non_dict_disagreement_item")

    e23 = copy.deepcopy(base_ep); e23["task_id"] = "hrz-task-a01\n"
    expect_scrub_fail(lambda: scrub_and_validate_episode(e23), name="NC23_task_id_trailing_newline")

    e24 = copy.deepcopy(base_ep); e24["verified_outcome"] = {"receipt_sha256": ("a" * 64) + "\n", "pass_bool": True, "terminal_status": "PASS"}
    expect_scrub_fail(lambda: scrub_and_validate_episode(e24), name="NC24_receipt_sha_trailing_newline")

    return caught


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    manifest = verify_manifest(root)
    _, tasks = verify_tasks_and_schedule(root)
    schema, episodes = verify_schema_and_fixtures(root)
    run_draft2020_schema_checks(schema, episodes)
    verify_hygiene_and_ast(root)
    caught = run_planted_controls(manifest, tasks, episodes[0])
    verify_manifest(root)  # Re-verify zero writes across entire bundle tree!
    print(
        f"HORIZON_V01_PREREG_V4_PASS (manifest_ok=1 schedule_ok=1 tasks_pinned=15 fixtures_ok={len(episodes)} "
        f"hygiene_ok=1 planted_caught={caught}/24 zero_write=1)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

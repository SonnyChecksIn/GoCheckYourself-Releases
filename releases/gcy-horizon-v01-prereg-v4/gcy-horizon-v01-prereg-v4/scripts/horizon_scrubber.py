"""Horizon-v0.1 v4 schema validator and fail-closed secret/PII scrubber (zero AST asserts)."""
from __future__ import annotations

import json
import math
import os
import re
from typing import Any

REQUIRED_FIELDS = frozenset(
    {
        "run_id",
        "task_id",
        "stratum",
        "arm",
        "task_source",
        "domain",
        "horizon_hours",
        "instruction_graph",
        "model_versions",
        "fault_injection_rate",
        "planted_faults_injected",
        "planted_faults_caught",
        "missed_faults",
        "false_done_interceptions",
        "seat_disagreements",
        "human_interventions",
        "approvals_staged",
        "wall_clock_sec",
        "compute_usd",
        "ground_truth_method",
        "verified_outcome",
        "license",
        "consent",
    }
)

VALID_STRATA = frozenset({"stratum_a", "stratum_b"})
VALID_ARMS = frozenset({"a_single_nogate", "b_single_gate", "c_dual_gate", "d_dual_gate_faults", "production"})
VALID_STRATUM_A_ARMS = frozenset({"a_single_nogate", "b_single_gate", "c_dual_gate", "d_dual_gate_faults"})
VALID_TASK_SOURCES = frozenset({"gcy_public_archive", "external", "self_chosen"})
VALID_DOMAINS = frozenset({"math_formal_replay", "physical_engineering_qa", "ci_verification_gate", "optimization_search"})
VALID_GROUND_TRUTH = frozenset({"independent_replay", "external_acceptance", "official_evaluator"})
VALID_CONSENT = frozenset({"scrubbed_horizon_episode", "self_benchmark"})
VALID_STATUSES = frozenset({"PASS", "FAIL", "TIMEOUT", "BUDGET_HALT", "ABANDONED"})
VALID_STRATUM_A_TASK_IDS = frozenset(f"hrz-task-a{i:02d}" for i in range(1, 16))
OUTCOME_KEYS = frozenset({"receipt_sha256", "pass_bool", "terminal_status"})

# Recognize secret-bearing JSON/dict key names regardless of value length or placeholder string (e.g., {"api_key": "dummy"}).
SECRET_KEY_NAME_RE = re.compile(
    r"^(?:api[_-]?key|secret(?:[_-]?key)?|password|passwd|credential|access[_-]?token|auth[_-]?token|private[_-]?key|client[_-]?secret|refresh[_-]?token|bearer[_-]?token|session[_-]?token)$",
    re.IGNORECASE,
)

# Use alphanumeric boundaries (?<![A-Za-z0-9]) / (?![A-Za-z0-9]) so underscores (_) never bypass token/PII detection.
B_L = r"(?<![A-Za-z0-9])"
B_R = r"(?![A-Za-z0-9])"

SENSITIVE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("api_token_sk", re.compile(rf"{B_L}sk-[A-Za-z0-9_-]{{8,}}")),
    ("stripe_key", re.compile(rf"{B_L}sk_(?:live|test)_[A-Za-z0-9]{{12,}}")),
    ("huggingface_token", re.compile(rf"{B_L}hf_[A-Za-z0-9]{{16,}}")),
    ("github_token", re.compile(rf"{B_L}(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{{10,}}")),
    ("github_pat", re.compile(rf"{B_L}github_pat_[A-Za-z0-9_]{{10,}}")),
    ("google_api_key", re.compile(rf"{B_L}AIza[0-9A-Za-z_-]{{16,}}")),
    ("aws_access_key", re.compile(rf"{B_L}(?:AKIA|ASIA)[0-9A-Z]{{16}}{B_R}")),
    ("slack_token", re.compile(rf"{B_L}xox[baprs]-[A-Za-z0-9-]{{10,}}")),
    ("jwt_token", re.compile(rf"{B_L}eyJ[A-Za-z0-9_-]{{4,}}\.(?:e30|ey[A-Za-z0-9_-]{{1,}}|e3[A-Za-z0-9_-]{{1,}})\.[A-Za-z0-9_-]{{4,}}")),
    ("bearer_or_basic_auth", re.compile(rf"{B_L}(?:Bearer|Basic)\s+[A-Za-z0-9._+/=-]{{8,}}", re.IGNORECASE)),
    ("private_key_block", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
    (
        "kv_secret_assignment",
        re.compile(
            r"(?:api[_-]?key|secret|password|credential|access[_-]?token|auth[_-]?token)[\x22\x27]?\s*[:=]\s*[\x22\x27]?[A-Za-z0-9._!/+=-]{1,}",
            re.IGNORECASE,
        ),
    ),
    ("win_user_path", re.compile(r"[A-Za-z]:(?:\\+|/)Users(?:\\+|/)[^\\/\s\x22\x27]+", re.IGNORECASE)),
    ("unix_home_path", re.compile(r"/(?:Users|home)/[^/\s\x22\x27]+|/root(?:/[^\s\x22\x27]*)?")),
    (
        "private_ipv4",
        re.compile(r"(?<!\d)(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}|192\.168\.\d{1,3}\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3})(?!\d)"),
    ),
    ("local_username", re.compile(rf"{B_L}(?:SonnyJustCheckin|SonnyAgent){B_R}", re.IGNORECASE)),
    ("email_address", re.compile(rf"{B_L}[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{{2,}}{B_R}")),
)


class HorizonScrubError(Exception):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _is_finite_nonneg(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v)) and float(v) >= 0.0


def _find_secret_keys(obj: Any) -> list[str]:
    found: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, str) and SECRET_KEY_NAME_RE.match(k.strip()):
                found.append(k)
            found.extend(_find_secret_keys(v))
    elif isinstance(obj, list):
        for item in obj:
            found.extend(_find_secret_keys(item))
    return found


def validate_episode_schema(ep: Any) -> None:
    if not isinstance(ep, dict):
        raise HorizonScrubError("INVALID_TYPE", "Episode must be a JSON object")
    keys = set(ep.keys())
    missing = sorted(REQUIRED_FIELDS - keys)
    if missing:
        raise HorizonScrubError("SCHEMA_MISSING_FIELDS", f"Missing fields: {missing}")
    extra = sorted(keys - REQUIRED_FIELDS)
    if extra:
        raise HorizonScrubError("SCHEMA_EXTRA_FIELDS", f"Unexpected extra fields: {extra}")

    if not isinstance(ep["run_id"], str) or len(ep["run_id"]) < 4:
        raise HorizonScrubError("INVALID_RUN_ID", "run_id must be a string of length >= 4")
    if not isinstance(ep["license"], str) or len(ep["license"].strip()) < 1:
        raise HorizonScrubError("INVALID_LICENSE", "license must be a non-empty string")
    if not isinstance(ep["consent"], str) or ep["consent"] not in VALID_CONSENT:
        raise HorizonScrubError("CONSENT_BLOCKED", f"Consent {ep['consent']!r} blocked from export")

    if not isinstance(ep["stratum"], str) or ep["stratum"] not in VALID_STRATA:
        raise HorizonScrubError("INVALID_STRATUM", f"Invalid stratum: {ep['stratum']!r}")
    if not isinstance(ep["arm"], str) or ep["arm"] not in VALID_ARMS:
        raise HorizonScrubError("INVALID_ARM", f"Invalid arm: {ep['arm']!r}")

    if ep["stratum"] == "stratum_a" or ep["arm"] in VALID_STRATUM_A_ARMS:
        if ep["stratum"] != "stratum_a":
            raise HorizonScrubError("INVALID_STRATUM_PAIRED_ARM", f"Paired arm {ep['arm']!r} requires stratum_a")
        if ep["arm"] not in VALID_STRATUM_A_ARMS:
            raise HorizonScrubError("INVALID_STRATUM_A_ARM", "stratum_a cannot use production arm")
        if not isinstance(ep["task_id"], str) or ep["task_id"] not in VALID_STRATUM_A_TASK_IDS:
            raise HorizonScrubError("INVALID_TASK_ID", f"stratum_a requires valid task_id in hrz-task-a01..a15, got {ep['task_id']!r}")
    else:
        if ep["arm"] != "production":
            raise HorizonScrubError("INVALID_STRATUM_B_ARM", f"stratum_b requires production arm, got {ep['arm']!r}")
        if ep["task_id"] is not None and (not isinstance(ep["task_id"], str) or len(ep["task_id"]) < 4):
            raise HorizonScrubError("INVALID_TASK_ID", "stratum_b task_id must be null or string of length >= 4")

    if not isinstance(ep["task_source"], str) or ep["task_source"] not in VALID_TASK_SOURCES:
        raise HorizonScrubError("INVALID_TASK_SOURCE", f"Invalid task_source: {ep['task_source']!r}")
    if not isinstance(ep["domain"], str) or ep["domain"] not in VALID_DOMAINS:
        raise HorizonScrubError("INVALID_DOMAIN", f"Invalid domain: {ep['domain']!r}")
    if not isinstance(ep["ground_truth_method"], str) or ep["ground_truth_method"] not in VALID_GROUND_TRUTH:
        raise HorizonScrubError("INVALID_GROUND_TRUTH", f"Invalid ground_truth_method: {ep['ground_truth_method']!r}")

    for num_f in ("horizon_hours", "wall_clock_sec", "compute_usd"):
        if not _is_finite_nonneg(ep[num_f]):
            raise HorizonScrubError("INVALID_ECONOMICS", f"{num_f} must be a finite non-negative number")
    if not _is_finite_nonneg(ep["fault_injection_rate"]) or float(ep["fault_injection_rate"]) > 1.0:
        raise HorizonScrubError("INVALID_RATE", "fault_injection_rate outside finite [0, 1]")

    for cnt_f in ("planted_faults_injected", "planted_faults_caught", "false_done_interceptions", "approvals_staged"):
        if not _is_int(ep[cnt_f]) or ep[cnt_f] < 0:
            raise HorizonScrubError("INVALID_COUNTER", f"{cnt_f} must be a non-negative integer")
    if ep["planted_faults_caught"] > ep["planted_faults_injected"]:
        raise HorizonScrubError("INVALID_FAULT_COUNTS", "planted_faults_caught exceeds injected")

    if not isinstance(ep["instruction_graph"], dict):
        raise HorizonScrubError("INVALID_GRAPH", "instruction_graph must be an object")
    for list_field in ("model_versions", "missed_faults", "seat_disagreements", "human_interventions"):
        if not isinstance(ep[list_field], list):
            raise HorizonScrubError("INVALID_LIST_FIELD", f"{list_field} must be a list")
    for obj_list_field in ("seat_disagreements", "human_interventions"):
        if not all(isinstance(item, dict) for item in ep[obj_list_field]):
            raise HorizonScrubError("INVALID_OBJECT_ITEM", f"{obj_list_field} items must be JSON objects")
    if not ep["model_versions"] or not all(isinstance(m, str) and len(m) >= 1 for m in ep["model_versions"]):
        raise HorizonScrubError("INVALID_MODELS", "model_versions must contain non-empty strings")
    if not all(isinstance(mf, str) and len(mf) >= 1 for mf in ep["missed_faults"]):
        raise HorizonScrubError("INVALID_MISSED_FAULTS", "missed_faults items must be non-empty strings")
    if ep["planted_faults_injected"] - ep["planted_faults_caught"] != len(ep["missed_faults"]):
        raise HorizonScrubError("MISSED_FAULTS_COUNT_MISMATCH", "injected - caught != len(missed_faults)")

    outcome = ep["verified_outcome"]
    if not isinstance(outcome, dict) or set(outcome.keys()) != OUTCOME_KEYS:
        raise HorizonScrubError("INVALID_OUTCOME", "verified_outcome must have exact 3 fields")
    sha = outcome.get("receipt_sha256")
    if not isinstance(sha, str) or len(sha) != 64 or not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise HorizonScrubError("INVALID_OUTCOME_SHA", "receipt_sha256 must be 64 lowercase hex chars")
    if not isinstance(outcome.get("pass_bool"), bool):
        raise HorizonScrubError("INVALID_PASS_BOOL", "pass_bool must be boolean")
    if not isinstance(outcome.get("terminal_status"), str) or outcome["terminal_status"] not in VALID_STATUSES:
        raise HorizonScrubError("INVALID_STATUS", f"Invalid terminal_status: {outcome.get('terminal_status')!r}")
    if outcome["pass_bool"] != (outcome["terminal_status"] == "PASS"):
        raise HorizonScrubError("OUTCOME_CONTRADICTION", "pass_bool must equal (terminal_status == 'PASS')")


def scrub_and_validate_episode(ep: dict[str, Any], *, extra_blocked_names: tuple[str, ...] = ()) -> str:
    validate_episode_schema(ep)
    try:
        serialized = json.dumps(ep, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    except ValueError as exc:
        raise HorizonScrubError("NON_FINITE_JSON", f"Non-finite value rejected: {exc}") from exc
    hits: list[str] = []
    if _find_secret_keys(ep):
        hits.append("secret_key_name")
    for label, pattern in SENSITIVE_PATTERNS:
        if pattern.search(serialized):
            hits.append(label)
    lowered = serialized.lower()
    if "sonnyjustcheckin" in lowered or "sonnyagent" in lowered:
        if "local_username" not in hits:
            hits.append("local_username")
    env_names = tuple(item.strip() for item in os.environ.get("HORIZON_PII_DENYLIST", "").split(",") if item.strip())
    for name in tuple(extra_blocked_names) + env_names:
        cleaned = name.strip()
        if cleaned and (
            re.search(rf"{B_L}{re.escape(cleaned)}{B_R}", serialized, re.IGNORECASE)
            or (len(cleaned) >= 5 and cleaned.lower() in lowered)
        ):
            hits.append("blocked_name")
            break
    if hits:
        raise HorizonScrubError("SECRET_PII_BLOCKED", f"Blocked episode export due to: {hits}")
    return serialized

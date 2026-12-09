# External Check Intake & Status State Machine

Independent verification checks for mirrored Zenodo releases can arrive through three intake routes (`github`, `web`, or `api`), all conforming to one canonical JSON Schema: [`schema/check.schema.json`](schema/check.schema.json).

## 1. Status Labels & State Machine

Exactly six GitHub labels represent the lifecycle of an external check (canonical definitions in [`.github/labels-check-intake.json`](.github/labels-check-intake.json)):

| Status Label | Who May Set It | Meaning |
|---|---|---|
| `Received` | Issue template / intake automation / maintainer | External check or report has been submitted and awaits validation and replay. |
| `Replaying` | Maintainer / replay workflow | Clean-runner verification against the mirrored release is underway. |
| `Shown` | **Maintainer only** | Clean-runner replay reproduced a passing check (`result: "pass"`) matching the pinned `zenodo_record_id` and `archive_sha256`; cleared for display. |
| `Contradicted` | **Maintainer only** | Clean-runner replay disagreed with the submitted `result` or exited non-zero. |
| `Not shown` | **Maintainer only** | Submission is invalid, malformed, duplicate, off-topic, or withheld from public display. |
| `Listed` | **Maintainer only** | Maintainer-approved check is merged under `checks/<slug>/<check_id>.json` and listed in the public record. |

### Allowed Transitions

```text
  [Intake: PR / Issue Form / API]
                |
                v
           (Received) -------------> (Not shown)   [maintainer]
                |
                v
          (Replaying) -------------> (Not shown)   [maintainer]
             /     \
            v       v
       (Shown)   (Contradicted)                    [maintainer only]
          |
          v
       (Listed)                                    [maintainer only]
```

**Maintainer finality rule:** Automated CI (`.github/workflows/check-replay.yml`) validates the schema, replays the referenced release in a clean runner, and posts a comment stating **`Shown`** or **`Contradicted`** along with the exact workflow run URL. CI **never** auto-merges a pull request and **never** unilaterally promotes a check to `Shown`, `Contradicted`, or `Listed`. Only a repository maintainer applies those status labels and merges accepted records.

## 2. Pull Request Submission Format (`checks/<slug>/<check_id>.json`)

To submit a machine-readable check by pull request:

1. Add one JSON file at `checks/<slug>/<check_id>.json` matching `schema/check.schema.json`.
2. Ensure `<slug>` matches `slug` inside the JSON and exists in `registry/releases.json`.
3. Ensure `<check_id>` matches `check_id` inside the JSON (`^[a-z0-9][a-z0-9._-]{2,79}$`).
4. Ensure `zenodo_record_id` and `archive_sha256` match `registry/releases.json` and `releases/<slug>/ZENODO-MIRROR.json` exactly.
5. Set `"route": "github"` and `"status": "Received"`.
6. Optional fields `log_sha256`, `log_url`, and `submitter_credit` may be omitted or set to `null` (anonymous submissions are allowed).
7. Do **not** modify any files under `releases/`.

### Required & Optional Schema Fields

| Field | Required | Type / Constraint |
|---|---|---|
| `check_id` | Yes | `^[a-z0-9][a-z0-9._-]{2,79}$` (matches filename stem) |
| `slug` | Yes | `^gcy-[a-z0-9-]+$` (must exist in `registry/releases.json`) |
| `zenodo_record_id` | Yes | `^[0-9]+$` (must match registry) |
| `archive_sha256` | Yes | `^[0-9a-f]{64}$` (must match registry and `ZENODO-MIRROR.json`) |
| `command_run` | Yes | Non-empty string (`<= 500` chars) |
| `python_version` | Yes | Non-empty string (`<= 120` chars) |
| `os` | Yes | Non-empty string (`<= 120` chars) |
| `cpu` | Yes | Non-empty string (`<= 120` chars) |
| `result` | Yes | `"pass"` or `"fail"` |
| `final_output_line` | Yes | Non-empty string (`<= 500` chars) |
| `log_sha256` | Optional | `^[0-9a-f]{64}$` or `null` |
| `log_url` | Optional | `https://...` (`<= 500` chars) or `null` |
| `submitter_credit` | Optional | String (`<= 120` chars) or `null` (anonymous allowed) |
| `route` | Yes | `"web"`, `"github"`, or `"api"` |
| `status` | Yes | `"Received"`, `"Replaying"`, `"Shown"`, `"Contradicted"`, `"Not shown"`, or `"Listed"` |

## 3. Issue Form & API Intake Routes

- **GitHub Issue Forms (`.github/ISSUE_TEMPLATE/`):** Use the structured **Replay result**, **Discrepancy**, or **Citation fix** forms when opening an issue.
- **Draft HTTP API (`docs/api/openapi.yaml`):** Specification for `POST /api/v1/checks` using the identical schema (specification only; edge intake worker is deployed separately).

## 4. Local Validation & Planted-Fault Self-Test

Both scripts are Python 3 standard-library-only with `0` AST `assert` statements and fail closed:

```bash
# Validate one check JSON against schema/check.schema.json and registry parity
python3 -B -O -I -S scripts/validate_check.py checks/<slug>/<check_id>.json

# Validate and replay the referenced release with its recorded verifier
python3 -B -O -I -S scripts/validate_check.py --replay checks/<slug>/<check_id>.json

# Run planted-fault tests (malformed JSON, hash mismatch, bad status, contradicted verdict, plus clean replay)
python3 -B -O -I -S scripts/test_check_intake.py

# Run repository hygiene and mirror integrity audit
python3 -B -O -I scripts/audit_repo.py
```

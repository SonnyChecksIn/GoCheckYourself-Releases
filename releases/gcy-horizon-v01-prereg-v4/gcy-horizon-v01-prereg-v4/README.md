# gcy-horizon-v01-prereg-v4

Offline pre-registration kit for **Horizon-v0.1** (v4). Contains **0 live evaluation episodes** (`3` synthetic dry-run fixture records in `data/dry_run_fixture.jsonl`).

## Replay & Verification (Zero External Packages Required, Zero Writes)

```bash
python3 -B -O -I scripts/verify_bundle.py
```

Expected pass line:

```text
HORIZON_V01_PREREG_V4_PASS (manifest_ok=1 schedule_ok=1 tasks_pinned=15 fixtures_ok=3 hygiene_ok=1 planted_caught=24/24 zero_write=1)
```

# Post-Seal Preregistration Scope Clarification (gcy-erdos128-phase3-v1-rc10, 2026-12-08)

- **Applies To:** `gcy-erdos128-phase3-v1-rc10` (verification hardening superseding prior `gcy-erdos128-phase3-v1-rc9`).
- **Untouched Sealed Dec 7 Files:** `data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md`, `data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md.ots`, and `data/PREDICTIONS-SEALED-ERDOS128-LEVELS.sha256` remain byte-for-byte identical to the prior archive (SHA-256 `f31346cb17baf0105f985441957b4d349789e7881fcda124daf902c592151282`, OpenTimestamps proof `2026-12-07T19:18Z`).
- **Scope Boundary (`OPEN`, zero ceiling claims):** The bundled Dec 7 file records prospective certificate-hierarchy predictions for level-8 (`0.025291`) and level-9 (`0.0245`) ceilings for downstream hierarchy work. Zero claims are made in `gcy-erdos128-phase3-v1-rc10` for level-8 or level-9 ceilings (`OPEN`).
- **Phase-3 Theorem Scope (`PROVED` vs `OPEN`):** Formal Lean verification here establishes `253/10000 = 0.0253` (`Erdos128.erdos_128_sparse_half_253_10000`, `410` canonical 8-vertex hosts) and does NOT resolve the Erdős–Rousseau Problem #128 threshold (`1/50 = 0.0200`, `OPEN`).

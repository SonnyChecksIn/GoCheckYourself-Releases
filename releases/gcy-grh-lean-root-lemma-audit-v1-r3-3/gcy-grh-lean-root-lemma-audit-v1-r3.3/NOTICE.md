# License and Attribution Notice (`gcy-grh-lean-root-lemma-audit-v1-r3.3`)

## 1. Release Bundle License (Go Check Yourself)

The independent audit report, LaTeX source and compiled PDF (`paper/gcy-grh-lean-root-lemma-audit-v1-r3.3.*`), verification scripts (`verify.py`, `scripts/gcy_claims.py`, `scripts/gcy_receipts.py`), manifest (`claims.json`), Lean replay receipt (`logs/v4341_stepanov_replay.log`), and intake/boundary JSON files (`data/*.json`) authored by **Sonny** (`Go Check Yourself`, `https://gocheckyourself.org`) are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-CC-BY-4.0.txt`, `https://creativecommons.org/licenses/by/4.0/`). The standalone extraction `lean/H1AuxLemma.lean` redistributes extracted/transcribed declarations from `lsernau/grh-lean` under the **Apache License, Version 2.0** (`LICENSE-APACHE-2.0.txt`), with upstream `lsernau/grh-lean` and Mathlib4 terms preserved as below.

## 2. Upstream Repository & Credits (`lsernau/grh-lean`)

- **Repository:** `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`)
- **Copyright & License:** Copyright 2026 **Anthropic, PBC**, licensed under the **Apache License, Version 2.0** (full text in `LICENSE-APACHE-2.0.txt`). Authored by **`lsernau`** and colleagues at Anthropic, rewriting and condensing **Levent Alpöge**'s Lean 4 formalization (`https://alpo.ge/remark.pdf`).
- **Upstream Mathematical Literature Credited in `grh-compact/src/New/Main.lean`:** **Pritsker**, **Granville–Stark**, **Bombieri**, **van Frankenhuijsen**, **Weil**, **Ghate–Jana**, and **Imai–Koskivirta**.
- **Lean 4 & Mathlib4 Dependencies (per upstream `NOTICE` & `ATTRIBUTION.md`):**
  - **Lean 4** (`https://github.com/leanprover/lean4`, Apache 2.0) and **mathlib4** (`https://github.com/leanprover-community/mathlib4`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache 2.0, Copyright the Mathlib authors), plus `batteries`, `aesop`, `Qq`, `ProofWidgets4`, `import-graph`, `LeanSearchClient`, and `plausible` (Apache 2.0), and `Cli` (`leanprover/lean4-cli`, MIT License, Copyright (c) 2021 `mhuisi`).
  - `lean/H1AuxLemma.lean` extracts declarations from `grh-compact/src/New/TwistedHecke/RootLemma.lean` and `TwistingData.lean` under Apache License 2.0 (`LICENSE-APACHE-2.0.txt`); `README.md`, `REPORT.md`, and `H1AuxLemma.lean` record the standalone extraction changes (`H1Aux` namespace, `v4.34.1` `stepanov_count` check, and uncompiled `root_lemma` status).

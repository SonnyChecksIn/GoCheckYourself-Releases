# License and Attribution Notice (`gcy-anthropic-isp-audit-v1.1.11`)

## 1. Release Bundle License (Go Check Yourself)

The independent audit prose, LaTeX source and compiled PDF (`paper/gcy-anthropic-isp-audit-v1.1.11.*`), verification scripts and claim manifest (`verify.py`, `scripts/gcy_claims.py`, `scripts/gcy_receipts.py`, `claims.json`, `REVIEW-ALLOWLIST.md`, `FINDINGS-CLOSURE.md`, `REPRODUCE.md`, `data/STAGE-RECEIPTS.json`), pure-Mathlib Lean wrapper and non-closed control files (`lean/GcyIspWrapper.lean`, `lean/GcyIspNegControl.lean`, `lean/GcyIspNonClosedNegation.lean`), and replay logs created by **Sonny** (`Go Check Yourself`, `https://gocheckyourself.org`) are released under the **Creative Commons Attribution 4.0 International (CC BY 4.0)** license (`https://creativecommons.org/licenses/by/4.0/`).

## 2. Upstream Repository & Credits (`anthropics/formal-math :: isp-hilbert-spaces`)

This audit inspects and replays the public formalization:
- **Repository:** `https://github.com/anthropics/formal-math` (`isp-hilbert-spaces/`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`)
- **Copyright & License:** Copyright 2026 **Anthropic, PBC**, licensed under the **Apache License, Version 2.0**. The upstream repository is not redistributed inside this audit deposit.
- **Upstream Mathlib4 & Tooling Dependencies (as credited in upstream `NOTICE`):**
  - **Lean 4** (`https://github.com/leanprover/lean4`, Apache License 2.0) and **mathlib4** (`https://github.com/leanprover-community/mathlib4`, Apache License 2.0), plus `batteries`, `aesop`, `Qq`, `ProofWidgets4`, `import-graph`, `LeanSearchClient`, and `plausible` (Apache License 2.0), and `Cli` (`leanprover/lean4-cli`, MIT License, Copyright (c) 2021 `mhuisi`).
  - Specific Mathlib4 file authors acknowledged in upstream `NOTICE`:
    - **Patrick Massot**, **Johannes Hölzl** (`Mathlib/Analysis/Normed/Ring/Basic.lean`, Copyright (c) 2018 Patrick Massot, Apache 2.0)
    - **Jeremy Avigad**, **Leonardo de Moura**, **Mario Carneiro** (`Mathlib/Algebra/Order/Ring/Abs.lean`, Copyright (c) 2016 Jeremy Avigad, Apache 2.0)
    - **Kim Morrison** (`Mathlib/RingTheory/Polynomial/Pochhammer.lean`, Copyright (c) 2020 Kim Morrison, Apache 2.0)
    - **Scott Carnahan** (`Mathlib/RingTheory/Binomial.lean`, Copyright (c) 2023 Scott Carnahan, Apache 2.0)
    - **Heather Macbeth** (`Mathlib/Analysis/InnerProductSpace/l2Space.lean`, Copyright (c) 2022 Heather Macbeth, Apache 2.0)
- **External Kernel Checkers & Export Tools Used in Replay:**
  - Official Lean 4 `leanchecker` (`leanprover/lean4:v4.34.1`, Apache 2.0)
  - `lean4export` v3.1.0 (Lean 4 declaration exporter, Apache 2.0) and `nanoda_bin` (`https://github.com/ammkrn/nanoda_lib.git`, commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`)
  - `lean4lean --fresh` (Lean-in-Lean kernel checker, Apache 2.0)

## 3. Companion Exposition & Primary Literature Cited

- **René-Louis Baire** (1899), Baire Category Theorem (used in `lean/GcyIspNonClosedNegation.lean`).
- **Cătălin Badea** (Dec 2026), *"A Hilbert space operator without non-trivial closed invariant subspaces: The coupled-block construction explained"*, Hexagon `hexagon:2612.00458v1`.
- **C. J. Read** (1985), *Bull. London Math. Soc.* 17(4), 305–317.
- **Per H. Enflo** (1987), *Acta Math.* 158, 213–313; and preprint `arXiv:2305.15442v2` (6 Apr 2024; v1 24 May 2023).
- **Charles W. Neville** (2023), preprint `arXiv:2307.08176v2` (21 Jul 2023; v1 17 Jul 2023).

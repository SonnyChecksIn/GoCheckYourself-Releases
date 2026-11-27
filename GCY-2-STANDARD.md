# The GCY-2 Verification Standard

**Version 2.0** | Go Check Yourself (`https://gocheckyourself.org/standard/`) | Author: Sonny

GCY-2 specifies the packaging, replay, formal-checking, numerical-rounding, provenance, and hygiene requirements for an offline-verifiable mathematical deposit. Every claim in a GCY-2 archive is backed by deterministic data and executable checks that an independent referee can replay offline without trusting the build environment.

---

## Six Pillars Mapped to Gates `G1`–`G11`

| Pillar | Gates | Mandatory Requirement |
|---|---|---|
| **1. Deterministic Archive & Root Anchor** | `G1`, `G7` | Single root folder, `0` directory entries, `0` extra fields or comments, UTF-8 LF text with no BOM, `SHA256SUMS.txt` covering every non-checksum member 1-to-1, dual-build byte-identical, and zero stray working files. The published archive SHA-256 digest is the root cryptographic integrity anchor; internal manifest and parity checks guard against accidental drift. |
| **2. Offline Zero-Write Replay** | `G2` | Unpacking to a fresh directory and running `python -O -I scripts/verify_bundle.py` (plus `--skip-lean`, and `--exact-stdlib` where applicable) exits `0`, writes `0` bytes inside the unpacked directory by default, contains `0` Python AST `assert` statements, and prints measured per-stage runtimes. |
| **3. Anti-Spoofing Lean 4 Kernel Replay** | `G3`, `G4` | Lean 4.34.1 deposits compile with `-DwarningAsError=true`, replay all constants at `trustLevel = 0`, allow `0 sorry`, `0 admit`, `0 native_decide`, and `0 Classical.choice`, and cryptographically pin canonical kernel `Expr` types for every target theorem (`B3`) plus transitive local helper `(levelParams, type, value)` digests (`B3+`) so both `: True := trivial` and redefined-helper counterfeits fail. Passing `--lean <path>` or `LEAN_BIN` prepends the binary's parent directory to subprocess `PATH` for `Lean.findSysroot` on clean machines, fails closed with exit `1` and zero fallback to `~/.elan` or ambient `PATH` on invalid binaries (`B4`), and checks `lean --version` and exact axiom sets explicitly (`B4+`). |
| **4. Outward Rounding & Full-Scope Replay** | `G5`, `G6` | Every displayed lower bound truncates strictly downward and every displayed upper bound or bracket width rounds strictly upward; normalized diagnostics never round `< 1` margins up to `1.0000`, stored JSON upper-bound fields never sit below the certified interval, and the verifier actively checks stored fields against recomputed bounds. Default verification replays the complete certificate claimed in the manuscript; partial sampling is permitted only behind an explicit `--quick` / `--sample-leaves` flag and never described as full replay. |
| **5. Provenance Parity, Honest Scope & Hygiene** | `G7`, `G8`, `G9` | `MANUSCRIPT.md`, `README.md`, and deposit metadata match verbatim on title, archive checksums, section numbering, verdicts, table percentages, citation years, attribution, and measured runtimes. Every deposit carries an explicit Formal-to-Informal Bridge table separating paper analytic proofs from zero-Mathlib Lean algebraic/combinatorial cores, explicit evidence tags (`PROVED`, `COMPUTED`, `CONDITIONAL`, `CITED`, `CONJECTURED`, `OPEN`), explicit `OPEN` walls and non-goals, narrow subfield framing, and zero unreachable companion `PROVED` claims. Archives contain zero personal identifying data, zero local filesystem paths, zero private method or tool traces, and zero generator source code or third-party outreach drafts. |
| **6. Adversarial Controls & Zero-Install Access** | `G10`, `G11` | Every deposit bundles built-in planted negative controls — Python controls mutating real certificate/data paths and Lean controls asserting expected tactic or type-mismatch errors on stderr rather than bare non-zero exit — backed by external tamper probes covering weakened Lean theorem types, helper mutations, prose verdict drift, stray files or empty directories, invalid `--lean` paths, and wrong-direction rounding. Where algebraically feasible (exact rational, integer, covering-array, or finite-field RREF certificates), the verifier provides a zero-dependency pure-Python `--exact-stdlib` mode so any referee can replay live on a bare machine. |

---

## Standard Evidence Labels

- **`PROVED`** — Complete deduction verified by paper proof and/or kernel-checked formal proof (with exact formal scope stated in the Bridge table).
- **`COMPUTED`** — Certified finite calculation replayed from scratch by the offline verifier (exact integer/rational arithmetic or rigorous interval arithmetic).
- **`CONDITIONAL`** — Result valid under explicitly stated external hypotheses or published peer-reviewed theorems, separated from unrefereed preprints.
- **`CITED`** — Result taken from published literature or an attributed public repository, with primary-source citation and exact scope.
- **`CONJECTURED`** — Unproved pattern or heuristic estimate, never presented as a theorem.
- **`OPEN`** — Unresolved boundary, non-goal, or problem wall stated plainly alongside the proved results.

---

## Standard Verification Recipe

```bash
# 1. Verify the published archive SHA-256 against the deposit record (root integrity anchor)
sha256sum <archive>.zip

# 2. Unpack into a clean directory and run full offline verification (0 writes inside bundle)
unzip <archive>.zip && cd <bundle-root>
python -O -I scripts/verify_bundle.py

# Optional modes:
python -O -I scripts/verify_bundle.py --skip-lean
python -O -I scripts/verify_bundle.py --lean /path/to/lean
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean   # where supported (G11)
```

Automated compliance auditing against `G1`–`G11` is enforced by `gcy2_release_gate.py check <archive>.zip [--metadata <metadata>.md] [--live]` (schema `gcy2-report/1`, exit `0` = PASS, exit `1` = FAIL with exact rule IDs and `file:line` diagnostics).

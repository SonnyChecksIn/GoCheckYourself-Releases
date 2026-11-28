# The GCY Standard

**Spec ID:** `gcy-standard/2026` | **Historical release-spec aliases:** `GCY-2`, `GCY-1` | **Canonical URL:** `https://gocheckyourself.org/standard/` | **Author:** Sonny | **License:** CC BY 4.0

The GCY Standard (spec `gcy-standard/2026`; historical release-gate alias `GCY-2`) specifies the packaging, replay, formal-checking, numerical-rounding, provenance, and hygiene requirements for an offline-verifiable mathematical deposit. Every claim in a published archive is backed by deterministic data and executable checks that an independent referee can replay offline without trusting the build environment.

> **Verify in 10 Seconds · Zero Trust Required**
> Download any CC BY 4.0 zip from Zenodo or [GitHub Releases](https://github.com/SonnyChecksIn/GoCheckYourself-Releases), verify its SHA-256 digest, and run the pure-Python stdlib verifier (3–13 s, zero installs on supported deposits):
> ```bash
> python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
> ```
> See [Start Here](https://gocheckyourself.org/start-here/), [clean-machine GitHub Actions CI logs](https://github.com/SonnyChecksIn/GoCheckYourself-Releases/actions), and [Request for Independent Review](https://gocheckyourself.org/review/).

---

## Factual Check Stamps (Not a 1–5 Grade)

Every flagship deposit displays compact Check Stamps recording *which concrete checks have actually been executed*. Check Stamps are factual descriptors rather than a hierarchical score: a bundle using exact integer arithmetic carries `Exact`, a bundle using 256/384-bit Arb enclosures carries `Interval`, and every deposit states its independent outside-review count candidly as `External (N)`.

| Check Stamp | Factual Requirement |
|---|---|
| **`Replay`** | Standalone offline verifier + 1-to-1 `SHA256SUMS.txt` manifest + built-in planted negative controls (Python and Lean tamper tests) + public clean-machine [GitHub Actions CI](https://github.com/SonnyChecksIn/GoCheckYourself-Releases/actions) run exiting `0`. |
| **`Exact`** | Zero-float exact integer, rational, combinatorial, or finite-field arithmetic verification (frequently supporting zero-dependency pure-Python `--exact-stdlib` replay). |
| **`Interval`** | Rigorous arbitrary-precision ball/interval arithmetic (256-bit or 384-bit Arb enclosures with strictly outward rounding and stored-bound parity checks). |
| **`Kernel`** | Standalone zero-Mathlib Lean 4.34.1 kernel replay (`trustLevel = 0`, `0 sorry`, `0 admit`, `0 native_decide`, `0 Classical.choice`, plus `B3+` cryptographic target and transitive helper pinning). |
| **`External (N)`** | Count `N` of independent external confirmations logged outside Sonny's PC on the [External Checks Log](https://gocheckyourself.org/review/). Explicitly displays `External (0)` until an independent reviewer reproduces and logs a check. |

---

## How This Work Is Checked (Public Workflow)

Every published deposit on Go Check Yourself passes the same public five-step checking loop before a Zenodo DOI is minted. None of these steps require trusting the author's PC or build environment: every artifact produced in steps 2–5 is packaged openly so an outside referee can rerun or falsify it offline.

1. **Problem Scope & Cited Baselines:** State the exact mathematical target, record all prior peer-reviewed theorems and public benchmarks explicitly under `CITED`, and list every unresolved wall and non-goal under `OPEN` before releasing a certificate.
2. **Exact & Interval Offline Verification:** Write a standalone, deterministic, zero-write verifier (`python -O -I scripts/verify_bundle.py`) that replays the full certificate from published data using exact integer/rational/combinatorial arithmetic (with pure-Python `--exact-stdlib` where feasible) and/or 256/384-bit Arb ball enclosures with strictly outward rounding.
3. **Planted Negative Controls:** Bundle built-in tamper tests in both Python and Lean that intentionally corrupt certificate entries, weaken theorem statements, alter helper definitions, or flip rounding directions, verifying that every planted fault fails loudly with the expected diagnostic.
4. **Zero-Mathlib Lean 4 Kernel Replay:** Formalize the algebraic, combinatorial, and certificate-bookkeeping core in standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, `0 sorry`, `0 Classical.choice`, `B3+` target and transitive helper pinning), paired with a Formal-to-Informal Bridge table separating paper analysis from kernel-checked code.
5. **Clean-Machine CI, Zenodo Receipts & Open Review:** Seal deterministic CC BY 4.0 zips with 1-to-1 `SHA256SUMS.txt` manifests, publish permanently to Zenodo and [GitHub Releases](https://github.com/SonnyChecksIn/GoCheckYourself-Releases), execute the full suite on a clean Ubuntu + Lean 4.34.1 [GitHub Actions runner](https://github.com/SonnyChecksIn/GoCheckYourself-Releases/actions), and publish specific referee attack points on [Request for Independent Review](https://gocheckyourself.org/review/).

---

## Six Pillars Mapped to Gates `G1`–`G11`

| Pillar | Gates | Mandatory Requirement |
|---|---|---|
| **1. Deterministic Archive & Root Anchor** | `G1`, `G7` | Single root folder, `0` directory entries, `0` extra fields or comments, UTF-8 LF text with no BOM, `SHA256SUMS.txt` covering every non-checksum member 1-to-1, dual-build byte-identical, and zero stray working files. The published archive SHA-256 digest is the root cryptographic integrity anchor; internal manifest and parity checks guard against accidental drift. |
| **2. Offline Zero-Write Replay** | `G2` | Unpacking to a fresh directory and running `python -O -I scripts/verify_bundle.py` (plus `--skip-lean`, and `--exact-stdlib` where applicable) exits `0`, writes `0` bytes inside the unpacked directory by default, contains `0` Python AST `assert` statements, and prints measured per-stage runtimes. |
| **3. Anti-Spoofing Lean 4 Kernel Replay** | `G3`, `G4` | Lean 4.34.1 deposits compile with `-DwarningAsError=true`, replay all constants at `trustLevel = 0`, allow `0 sorry`, `0 admit`, `0 native_decide`, and `0 Classical.choice`, and cryptographically pin canonical kernel `Expr` types for every target theorem (`B3`) plus transitive local helper `(levelParams, type, value)` digests (`B3+`) so both `: True := trivial` and redefined-helper counterfeits fail. Passing `--lean <path>` or `LEAN_BIN` prepends the binary's parent directory to subprocess `PATH` for `Lean.findSysroot` on clean machines, fails closed with exit `1` and zero fallback to `~/.elan` or ambient `PATH` on invalid binaries (`B4`), and checks `lean --version` and exact axiom sets explicitly (`B4+`). |
| **4. Outward Rounding & Full-Scope Replay** | `G5`, `G6` | Every displayed lower bound truncates strictly downward and every displayed upper bound or bracket width rounds strictly upward; normalized diagnostics never round `< 1` margins up to `1.0000`, stored JSON upper-bound fields never sit below the certified interval, and the verifier actively checks stored fields against recomputed bounds. Default verification replays the complete certificate claimed in the manuscript; partial sampling is permitted only behind an explicit `--quick` / `--sample-leaves` flag and never described as full replay. |
| **5. Provenance Parity, Honest Scope & Hygiene** | `G7`, `G8`, `G9` | `MANUSCRIPT.md`, `README.md`, and deposit metadata match verbatim on title, archive checksums, section numbering, verdicts, table percentages, citation years, attribution, and measured runtimes. Every deposit carries an explicit Formal-to-Informal Bridge table separating paper analytic proofs from zero-Mathlib Lean algebraic/combinatorial cores, explicit evidence tags (`Lean-Checked`, `Paper Proof (Unrefereed)`, `COMPUTED`, `CONDITIONAL`, `CITED`, `CONJECTURED`, `OPEN`, with backward-compatible machine enum tag `PROVED`), explicit `OPEN` walls and non-goals, narrow subfield framing, and zero unreachable companion `PROVED` claims. Archives contain zero personal identifying data, zero local filesystem paths, zero private method or tool traces, and zero generator source code or third-party outreach drafts. |
| **6. Adversarial Controls & Zero-Install Access** | `G10`, `G11` | Every deposit bundles built-in planted negative controls — Python controls mutating real certificate/data paths and Lean controls asserting expected tactic or type-mismatch errors on stderr rather than bare non-zero exit — backed by external tamper probes covering weakened Lean theorem types, helper mutations, prose verdict drift, stray files or empty directories, invalid `--lean` paths, and wrong-direction rounding. Where algebraically feasible (exact rational, integer, covering-array, or finite-field RREF certificates), the verifier provides a zero-dependency pure-Python `--exact-stdlib` mode so any referee can replay live on a bare machine. |

---

## Standard Evidence Labels

- **`Lean-Checked`** — Finite, combinatorial, or algebraic statement replayed by the standalone zero-Mathlib Lean `4.34.1` kernel (`trustLevel = 0`, `0 sorry`, `0 admit`, `0 native_decide`, `0 Classical.choice`, with `B3+` target and helper pinning).
- **`Paper Proof (Unrefereed)`** — Author's human prose deduction in `MANUSCRIPT.md` (for example, continuum limits or analytical bridge steps outside Lean), explicitly separated from kernel-checked code and awaiting independent specialist review.
- **`PROVED`** — Legacy umbrella tag retained for backward compatibility in earlier Zenodo archives and `gcy-v1` JSON cards; on current report pages, claims previously grouped under `PROVED` are split explicitly into **Lean-Checked** vs. **Paper Proof (Unrefereed)**, with exact formal scope stated in the Formal-to-Informal Bridge and Semantic Audit tables.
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

**Backwards-compatibility note:** Machine manifests identify this specification as `gcy-standard/2026` and retain `GCY-2` and `GCY-1` as historical release-spec aliases (alongside card schema `/api/v1/schema/gcy-v1.json`) so existing Zenodo archives, citation metadata, and automated checkers remain valid without modification.

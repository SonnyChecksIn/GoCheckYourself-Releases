# GCY-1 Verification & GitHub Mirroring Standard

**Standard ID:** `GCY-1` *(superseded for new deposits by [`GCY-2-STANDARD.md`](GCY-2-STANDARD.md); this document remains the normative mirror-layout contract for both GCY-1 and GCY-2 releases)*  
**Community:** [Go Check Yourself](https://zenodo.org/communities/gocheckyourself) (`https://gocheckyourself.org`)  
**Canonical Mirror Repository:** `https://github.com/SonnyChecksIn/GoCheckYourself-Releases`  
**Author:** Sonny (`@SonnyChecksIn`)  
**License:** CC-BY-4.0

---

## 1. Purpose

Zenodo provides permanent, immutable DOI-minted archival storage for zipped research deposits, while GitHub provides transparent, browsable, diffable source inspection, continuous Lean 4.34.1 + Python verification (GitHub Actions), and static reference documentation (GitHub Pages).

The **GCY-1 GitHub Mirroring Standard** defines how every live Zenodo deposit in the *Go Check Yourself* community is mirrored into this repository with **bit-for-bit fidelity**, **zero binary zip bloat in Git history**, **machine-checked schemas**, and **one-command ingestion** for future deposits.

---

## 2. The GCY-1 8-Gate Release Standard

Every deposit mirrored in this repository passes all eight GCY-1 quality gates before archival on Zenodo and mirroring to GitHub:

| Gate | Name | Requirement |
|---|---|---|
| **Gate 1** | Standardized Naming & Deterministic Archive Layout | Canonical archive slug `gcy-<id>-<topic>-v<N>.zip` unpacking into a single clean root directory with UTF-8 encoding (no BOM) and zero build caches (`__pycache__`, `.pyc`, `.olean`, OS clutter). |
| **Gate 2** | Self-Contained Mathematics | Complete definitions, explicit derivations, concrete witnesses or integer coordinates, and transparent paper-to-formalism bridges inside the bundled manuscript. |
| **Gate 3** | Evidence Boundaries & Outward Rounding | Every claim labeled explicitly as `PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, or `OPEN`. Upper bounds round outward upward; lower bounds round outward downward. All open limits are stated explicitly. |
| **Gate 4** | Primary-Source Attribution ("Standing on the Shoulders of Giants") | Every prior researcher and published benchmark credited accurately with verified primary-source DOIs, arXiv identifiers, or permanent URLs; zero unpublished internal identifiers. |
| **Gate 5** | Fresh-Unzip Offline Verification & Planted Negative Controls | `SHA256SUMS.txt` covers every payload file; pure-stdlib Python verifier (ideally zero `assert` statements for `python -O -I` safety) plus standalone zero-Mathlib Lean 4.34.1 `trustLevel = 0` kernel replay (`CheckReplay.lean`, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) and paired planted negative controls that genuinely fail. |
| **Gate 6** | Zero-Defect Hygiene & Compliance Scan | Automated check confirming `0` local filesystem paths, `0` personal contact data or emails, `0` vendor/tool credit, `0` hype or restricted terms, and `0` stray build files. |
| **Gate 7** | Independent Hostile Referee Audit | Pre-release adversarial review checking derivations, boundary labels, citations, numerical parity, and tamper probes prior to Zenodo deposit. |
| **Gate 8** | Zenodo Archival & Bit-Identical GitHub Mirroring | Zenodo Version DOI minted (`CC-BY-4.0`, `Go Check Yourself` community), official `.zip` SHA-256 and MD5 pinned in `ZENODO-MIRROR.json` + `registry/releases.json`, unpacked bundle verified `100%` against `SHA256SUMS.txt`, and `README.md` + `docs/` regenerated deterministically. |

---

## 3. Objective 5-Tier Verification Ladder

| Tier | Label | Required Mechanical Evidence |
|---|---|---|
| **Tier 1** | Sealed Artifact | Exact `SHA256SUMS.txt` cryptographic manifest over all payload files. |
| **Tier 2** | Planted-Control Reproducibility | Offline verifier script plus `>= 1` genuine planted negative control rejected. |
| **Tier 3** | Kernel Replay (`trustLevel = 0`) | Standalone zero-Mathlib Lean 4.34.1 compilation and `Lean.Kernel.Environment.replay` via `CheckReplay.lean`. |
| **Tier 4** | Constructive Core + Lean Refutation | Zero-`Classical.choice` (or `axioms = []`) target declarations paired with `*_planted_fail.lean` files genuinely refuted by the Lean kernel. |
| **Tier 5** | Dual Independent Verification | Kernel replay + independent zero-float / outward-interval / exact-arithmetic cross-check + full Python and Lean planted controls. |

---

## 4. Evidence Boundary Taxonomy

Every mathematical statement across manuscripts, registries, README tables, and GitHub Pages uses explicit disjoint labels (GCY-2 adds `CONDITIONAL`; see [`GCY-2-STANDARD.md`](GCY-2-STANDARD.md)):

- **`PROVED`** — Established by a complete mathematical proof or machine-checked Lean 4.34.1 kernel theorem (`trustLevel = 0`, `0` `Classical.choice`). Where a result combines a Lean-checked discrete core with an elementary real-analysis bridge in the manuscript, both parts are stated explicitly.
- **`COMPUTED`** — Established by deterministic exact-arithmetic, outward-rounded interval, or high-precision numerical computation verified by the bundled offline verifier.
- **`CONDITIONAL`** — Result valid under explicitly stated external hypotheses or published peer-reviewed theorems, separated from unrefereed preprints.
- **`CITED`** — Published or publicly archived prior work attributed to its original researchers.
- **`CONJECTURED`** — Mathematical hypothesis supported by heuristic or partial evidence without a complete proof.
- **`OPEN`** — Unresolved mathematical problem, gap, or conditional dependency explicitly outside what the deposit proves.

---

## 5. Repository Layout Contract

```text
repo/
├── schema/release.schema.json          # JSON Schema Draft 2020-12 contract
├── registry/releases.json              # Single source of truth for all mirrored deposits
├── releases/
│   └── <slug>/
│       ├── ZENODO-MIRROR.json          # Pinned Zenodo DOI, zip SHA-256/MD5, direct download URL, inner file index
│       └── <bundle_root_dir>/          # Exact unpacked contents of the published Zenodo zip (ZERO extra files!)
├── scripts/
│   ├── mirror_release.py               # One-command ingestion of any new Zenodo release zip
│   ├── verify_all.py                   # Unified SHA-256 + native verifier runner
│   ├── build_pages.py                  # Deterministic README table + docs/ static site builder
│   └── audit_repo.py                   # Zero-defect pre-push hygiene, AST, schema, checksum, HTML & link gate
├── docs/                               # Static GitHub Pages showcase (zero external CDN assets)
└── .github/workflows/                  # Pinned Lean 4.34.1 + Python verification CI & Pages deployment
```

### Why `<bundle_root_dir>/` Is Preserved Inside `releases/<slug>/`

Strict GCY-1 verifiers (including `gcy-p34`, `gcy-p54-v2`, `gcy-p17`, `gcy-p18`, and `gcy-dbn-0170-v1`) recursively scan their bundle root directory and reject **any** unmanifested extra file. Separating the GitHub mirror envelope (`releases/<slug>/ZENODO-MIRROR.json`) from the unmodified unpacked Zenodo root (`releases/<slug>/<bundle_root_dir>/`) keeps every inner file **100% bit-identical** to the published Zenodo archive while allowing every release's own `verify_bundle.py` to pass unmodified.

### Line-Ending Integrity (`.gitattributes`)

The root `.gitattributes` sets `releases/** -text` so Git never converts `CRLF` to `LF` (or vice versa) inside mirrored releases. Deposits containing hash-sealed `CRLF` certificate or receipt files (`gcy-p41`, `gcy-p54-v2`, `gcy-dbn-0170-v1`) therefore pass `SHA256SUMS.txt` identically on Windows, Linux, and macOS.

### Companion Large Archives

Archives exceeding Git-friendly sizes (such as `gcy-p41`'s `534,036,480`-byte `gcy-p41-erdos36-all-413-leaf-certs-v1.tar`) are **not** committed into Git history. Instead, their exact filename, byte length, SHA-256, MD5, and direct Zenodo download URL are pinned inside both `releases/<slug>/ZENODO-MIRROR.json` and `registry/releases.json`.

---

## 6. One-Command Workflow for Every Future Zenodo Deposit

Once a new GCY-1 release archive has been published on Zenodo and assigned a live Version DOI:

```bash
# 1. Ingest the published zip, verify SHA256SUMS.txt, write ZENODO-MIRROR.json,
#    update registry/releases.json, and regenerate README.md + docs/
python -I scripts/mirror_release.py \
  --zip path/to/gcy-<slug>.zip \
  --slug gcy-<slug> \
  --record-id <ZENODO_RECORD_ID> \
  --doi 10.5281/zenodo.<ZENODO_RECORD_ID> \
  --concept-doi 10.5281/zenodo.<CONCEPT_ID> \
  --version 1.0.0 \
  --publication-date YYYY-MM-DD \
  --domain "<Domain>" \
  --title "<Exact Zenodo Title>" \
  --short-title "<Concise Display Title>" \
  --headline "<Concise Bound or Result>" \
  --summary "<Plain Summary>"

# 2. Run the zero-defect pre-push hygiene, schema, checksum, HTML & link gate
python -O -I scripts/audit_repo.py

# 3. Run full offline verification on the newly mirrored release (and/or full suite)
python -O -I scripts/verify_all.py --release gcy-<slug>
```

No manual HTML editing, README table editing, or checksum transcription is required.

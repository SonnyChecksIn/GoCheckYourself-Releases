# Changes from `gcy-mlkem-family-v1.2.3` to `gcy-mlkem-family-v1.2.4`

- **Baseline (`v1.2.3` archive SHA-256):** `98189f310614d4960703743d3c3cb4cbac74d837c942d7c6aea5f32849482bf6`
- **License conflict resolved:** Replaced `gcy-mlkem512-dt-proof-v1.1.zip` (`9f56b894bf7f1aa095c678ca2a2b5d50e2fd089f24f0a37a383738af0113eaa0`, private-labelled) with `gcy-mlkem512-dt-proof-v1.2.zip` (`fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89`, `CC BY 4.0` + `LICENSE-CC-BY-4.0.txt` for Sonny's original material; all `4` V8 MIT License blocks preserved verbatim). All `6` ML-KEM-512 `data/` files and numeric digests remain byte-identical.
- **All 3 previously unchanged inner zips remain byte-identical (`768`, `C10C`, `1024`).**
- **Scientific & verifier hardening (§§1–8):** Explicit `K-PKE` adaptive expectation-of-maximum experiment (`E_K[max_m Pr_R[fail|K]] <= 2^-138.0355`, Hofheinz–Hövelmanns–Kiltz §2.1 & Bindel et al. Def. 1) + two-models comparison with Stehlé; sensitivity/`T_4` headroom table (`~7.84%`), cutoff margins (`D=2,140,356` & `2,942,489`), Burnside counts, and `C10D` table SHA (`13ef8fc3...`); wide-integer straddle guards in `phase_b_t3_svp.cpp` & `phase_c3_full.cpp`; `--ubsan` shipped-cert default + `--regenerate-c10c` flag; `--skip-cpp` `4/4` numerical / `SKIPPED` C++ separation; controlled `rc=4` C3 exits (no aborts); and split Quick Start commands.

## File-by-File SHA-256 Comparison (`v1.2.3` vs `v1.2.4`)

| File | Status | Old SHA-256 (`v1.2.3`) | New SHA-256 (`v1.2.4`) |
|---|---|---|---|
| `CHANGES-v1.2.3.md` | REMOVED | `05777196fe438f0bf8664185f3fb39e130becfc3d2d57a1dc29006ba85e12337` | `(absent)` |
| `CITATION.cff` | UPDATED | `7c5a2ed9e14b082b68eed53e61899a0886950649e44993071b84bac2389179ad` | `a1d7b8a470409ce3186d625f6705d416145cbf45f3d03755798653e209d9f81b` |
| `LICENSE-CC-BY-4.0.txt` | UNCHANGED | `485c9569f88b1f893356db62d1f13c8a5f9e01b8c56b10d75ff7846bc202ff46` | `485c9569f88b1f893356db62d1f13c8a5f9e01b8c56b10d75ff7846bc202ff46` |
| `README.md` | UPDATED | `a188f6e3cc39708049a32f944272ba8efdfa8d2af7a98a241de20fde3c3e2910` | `1d5e24c0cbcb325b7c03ea8745f04810e38480d9e954b214973da5ae73495508` |
| `RELEASE-CHECKLIST.md` | UPDATED | `80a43c7ba12d2e85cf5103a5bbe8705d26bdb3b3aecf38eb328d861621d44f7e` | `f3be1892ce09150e5ad0d43e3e3640308bdee641f3418190fb732534e4710a0e` |
| `SOURCES-AND-HASHES-PUBLIC.json` | UPDATED | `35f1f2a54cd8c4e9bb2f1adbd9c552ed97e7e4582b7c081e99ad139eff202d53` | `5d7d267ee306e18e820d2b81821529a9ed8041baff1efa810efdabd6c4e80d8f` |
| `THIRD-PARTY-NOTICES.md` | UPDATED | `29a24cfb21e4fc742c0db6315903c158254b24ac91730dfa620b98be8138456d` | `564892c338ec64ed00441d42946f104e606525465c6c185f15db6a75a27486e7` |
| `gcy-mlkem1024-dt-replay.zip` | UNCHANGED | `c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac` | `c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac` |
| `gcy-mlkem512-dt-proof-v1.1.zip` | REMOVED | `9f56b894bf7f1aa095c678ca2a2b5d50e2fd089f24f0a37a383738af0113eaa0` | `(absent)` |
| `gcy-mlkem512-dt-proof-v1.2.zip` | ADDED | `(absent)` | `fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89` |
| `gcy-mlkem768-c10c-cert.zip` | UNCHANGED | `9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921` | `9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921` |
| `gcy-mlkem768-dt-replay.zip` | UNCHANGED | `f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f` | `f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f` |
| `mlkem-family-public.pdf` | UPDATED | `901570c258533d94577c95d1d643a13aeec95bc8d8c8fde7201011d53bf15f79` | `5079f6f2a9d78df3223ed3966dc7b0c5871bef942056e04e54ad9337b64f00f9` |
| `mlkem-family-public.tex` | UPDATED | `d396d53809370f6932b08e96648acdac5c8274454395b28f14786b3373a6adaf` | `f64ae3994525bd373a04ec953d7e7f1c774a5f47d18bafac743891baaa09bc39` |
| `verify_mlkem_family.py` | UPDATED | `808813a7114c7c7ccd87cf9e841cd6576f2d2e3d4e41e20aa4c3d2dced4cb876` | `d1148f7a7e5acdf16985330d1336588ad588e24a793b354a66b3a24d5f04c8bb` |

## Text Diffs vs `v1.2.3`

### Diff: `CITATION.cff`

```diff
--- v1.2.3/CITATION.cff
+++ v1.2.4/CITATION.cff
@@ -5,7 +5,7 @@
   - name: "Sonny"
     website: "https://gocheckyourself.org"
 type: dataset
-version: "1.2.3"
+version: "1.2.4"
 date-released: "2026-12-06"
 license: CC-BY-4.0
 url: "https://gocheckyourself.org/"
@@ -24,7 +24,7 @@
   authors:
     - name: "Sonny"
   year: 2026
-  notes: "Preprint and offline-verifiable family archive staged for Zenodo deposit (GCY bundle gcy-mlkem-family-v1.2.3)."
+  notes: "Preprint and offline-verifiable family archive staged for Zenodo deposit (GCY bundle gcy-mlkem-family-v1.2.4)."
 references:
   - type: article
     title: "Dependency-Aware ROM/CBD Correctness Bounds for ML-KEM-768 at the Heuristic Failure Scale"
```

### Diff: `README.md`

```diff
--- v1.2.3/README.md
+++ v1.2.4/README.md
@@ -1,50 +1,57 @@
-# ML-KEM Family Verification Package (`gcy-mlkem-family-v1.2.3`, version 1.2.3)
+# ML-KEM Family Verification Package (`gcy-mlkem-family-v1.2.4`, version 1.2.4)
 
-Prepared by Sonny (`Go Check Yourself`, `https://gocheckyourself.org`) on 6 December 2026, uniting all three NIST FIPS 203 ML-KEM parameter sets (**ML-KEM-512**, **ML-KEM-768** + complete **C10C**, and **ML-KEM-1024**) along the dependency-aware `ROM/CBD` route of Aurélie Duriez and Christophe Tommasini (`arXiv:2609.09983v1`), with earlier fixed-message bounds credited to A. Qayyum and S. V. Bezzateev (`Zenodo 21458662`, 2026) and priority credits to Damien Stehlé (`IACR ePrint 2026/3104`).
+Prepared by Sonny (`Go Check Yourself`, `https://gocheckyourself.org`) on 6 December 2026 under **CC BY 4.0** (`LICENSE-CC-BY-4.0.txt`) for all original material (including `gcy-mlkem512-dt-proof-v1.2.zip`; V8 companion artifacts remain under their verbatim MIT License in `THIRD-PARTY-NOTICES.md`). Unites all three NIST FIPS 203 ML-KEM parameter sets (**ML-KEM-512**, **ML-KEM-768** + complete **C10C**, and **ML-KEM-1024**) along the dependency-aware `ROM/CBD` route of Aurélie Duriez and Christophe Tommasini (`arXiv:2609.09983v1`), with earlier fixed-message bounds credited to A. Qayyum and S. V. Bezzateev (`Zenodo 21458662`, 2026) and priority credits to Damien Stehlé (`IACR ePrint 2026/3104`).
 
-## Headline Family Summary (`ROM/CBD` abstraction)
+## Headline Family Summary (Declared `ROM/CBD` Experiment)
 
-- **ML-KEM-768 (`k = 3`, `CITED` + `COMPUTED`):** Replays Duriez–Tommasini's theorem (`P_* <= 2^-164.81`, `-log2 P_* = 164.8107...`, `2^-164.82` rejected by arithmetic boundary check; canonical V8 fraction digest `46bcd82e...51ea47`). For C10C, their lattice argument and orbit list are verified by our independently written C++17/GMP checker and compact certificate (`2,666` ordinary orbits, `T = {0, 16, 35}` `10` short codewords, exact closure `u_3 < 2^-65`, `CONDITIONAL` on 3 cited Sec. 5.5 reductions; reviewed 3 Dec and replayed on native macOS ARM64 6 Dec 2026 by external reviewers). Direct verification of the shipped C10C certificate (`0ff8fc6b...7566`) is the standard procedure on both Linux x86-64 and macOS ARM64; byte-for-byte C10C regeneration is Linux x86-64 only (`219` of `2,666` ordinary-orbit basis records differ on macOS ARM64 due to 53- vs 64-bit `long double` significand while still passing the exact verifier with the same witness). Earlier fixed-message bound `2^-127.4` (`QB26`, as cited in Stehlé Table 1).
-- **ML-KEM-1024 (`k = 4`, `COMPUTED` + `CONDITIONAL` + `CITED`):** Rank-4 replay via Duriez–Tommasini's pure-integer standard-library `spectral_cert_int.py` gives `P_{*,1024} <= 2^-174.96` (`-log2 P_* ~ 174.9612`, `2^-174.97` rejected by arithmetic boundary check; SHA-256 `eb98dd70...cf06048`), giving the same threshold at two decimal places (`2^-174.96`) as Stehlé (`IACR ePrint 2026/3104`), who holds priority for *"the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"* (reviewed 3 Dec 2026 by external reviewers). Earlier fixed-message bound `2^-157.2` (`QB26`).
-- **ML-KEM-512 (`k = 2`, `PROVED` + `COMPUTED` + `CONDITIONAL` / `OPEN`):** New, tighter bound than Stehlé (`2^-138.93` fixed / `2^-137.93` adaptive) by a different route: fixed-message `P_portable <= P_pinned <= 2^-138.941` (sealed JSON `W^8`: `138.941741613631898901872 +/- 3.90e-23`, exact `N/D` SHA-256 `cc455dc6...ab4232`; portable `W^4`: `138.941741613649869757...`), and adaptive joint-event `E_0 union E_1` `<= 2^-138.0355` (sealed JSON `W^8` interval: `[138.0355275389255234827 +/- 1.76e-20]`, Stage `[5/5]` `W^8` reconstruction with portable enclosures: `138.035527538925522872...`, and portable `W^4`: `138.035527538935112129...`; all three lie strictly between `138.0355` and `138.036`, so `-log2 P_adaptive approx 138.036` and `<= 2^-138.036` is false and rejected by arithmetic boundary check). Earlier fixed-message bound `2^-80.6` (`QB26`); Damien Stehlé (`IACR ePrint 2026/3104`) holds priority for *"the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"*. The `k = 2` adaptations of the Duriez–Tommasini lemmas (`CBD_3` four-half strata and `|T| >= 4` block-shift step) remain **`CONDITIONAL` / `OPEN` pending external review of the `k = 2` adaptations**.
+- **ML-KEM-768 (`k = 3`, `CITED` + `COMPUTED`):** Replays Duriez–Tommasini's theorem (`P_* <= 2^-164.81`, `-log2 P_* = 164.8107...`, `2^-164.82` rejected by arithmetic boundary check; canonical V8 fraction digest `46bcd82e...51ea47`). For C10C, their lattice argument and orbit list are verified by our independently written C++17/GMP checker and compact certificate (`2,666` ordinary orbits, `T = {0, 16, 35}` `10` short codewords, exact closure `u_3 < 2^-65`, `CONDITIONAL` on 3 cited Sec. 5.5 reductions). Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Native macOS ARM64 V8 replays ran on 6 Dec 2026.) Direct verification of the shipped C10C certificate (`0ff8fc6b...7566`) is standard on both Linux x86-64 and macOS ARM64; byte-for-byte C10C regeneration is Linux x86-64 reference-only (`219` differing basis records / `412c0c35...` with default `-ffp-contract=on` or `224` differing records / `e2a35ccc...` with `-ffp-contract=off` on Apple Clang 21.0.0 ARM64, both passing all `2,667` orbits with witness `2,976,923`). Earlier fixed-message bound `2^-127.4` (`QB26`).
+- **ML-KEM-1024 (`k = 4`, `COMPUTED` + `CONDITIONAL` + `CITED`):** Rank-4 replay via pure-integer standard-library `spectral_cert_int.py` gives `P_{*,1024} <= 2^-174.96` (`-log2 P_* ~ 174.9612`, `2^-174.97` rejected; SHA-256 `eb98dd70...cf06048`), giving the same threshold at two decimal places (`2^-174.96`) as Stehlé (`IACR ePrint 2026/3104`), who holds priority for *"the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"* (confirmed in the independent review of `v1.2.3`, scoped to the declared `ROM/CBD` experiment and finite certificates). Earlier fixed-message bound `2^-157.2` (`QB26`).
+- **ML-KEM-512 (`k = 2`, `PROVED` + `COMPUTED` + `CONDITIONAL`):** Proven in the declared `ROM/CBD` experiment (fixed-message `P_portable <= P_pinned <= 2^-138.941`, sealed JSON `W^8`: `138.941741613631898901872 +/- 3.90e-23`, exact `N/D` SHA-256 `cc455dc6...ab4232`, portable `W^4`: `138.941741613649869757...`; and adaptive `K-PKE` experiment `E_K[ max_{m in {0,1}^256} Pr_R[ Dec(sk, Enc(pk, m; R)) != m | K ] ] <= 2^-138.0355` for a key-aware selector choosing `m` before an independent fresh tape `R = (r, e_1, e_2)`, citing Hofheinz–Hövelmanns–Kiltz §2.1 and Bindel et al. Def. 1). `138.941` and `138.0355` are the chosen certified cutoffs at displayed precision (`-log2 P_adaptive approx 138.036`; `<= 2^-138.036` is false and rejected). Three adaptive expressions (`[138.0355275389255234827 +/- 1.76e-20]`, `138.035527538925522872...`, and `138.035527538935112129...`) agree cleanly; adaptive headline has `~7.84%` additional `T_4` headroom (`c_max = 1.078391`). Two-model comparison: Damien Stehlé (`IACR ePrint 2026/3104`, Lean `4.36.0`) proves `<= 2^-138.93` (fixed) and `<= 2^-137.93` (adaptive) in a separate `(Q)ROM` model, holding priority as quoted above, while our declared `ROM/CBD` experiment gives cutoffs `0.01174` bits (fixed) and `0.10553` bits (adaptive) smaller (`QB26` earlier fixed-message `2^-80.6`). Confirmed by Aurélie Duriez and Christophe Tommasini in their independent `v1.2.3` review on native macOS ARM64 (`6 Dec 2026`, V8 capsule + `83,392`-orbit scan; scope: declared `ROM/CBD` experiment and finite certificates).
 
 ## Contents
 
-- `README.md` — overview, headline bounds, and verification commands
-- `RELEASE-CHECKLIST.md` — cross-platform WSL2 & macOS ARM64 verification matrix and `OPEN` boundaries
-- `CHANGES-v1.2.3.md` — file-by-file SHA-256 ledger and diffs against `v1.2.2`
-- `THIRD-PARTY-NOTICES.md` — attributions and verbatim V8 MIT License notice
-- `CITATION.cff` — citation metadata (`Sonny` only, CC BY 4.0)
+- `README.md` — overview, adaptive experiment statement, model comparison, and split Quick Start commands
+- `RELEASE-CHECKLIST.md` — cross-platform WSL2 & macOS ARM64 verification matrix, `T_4`/cutoff margins, Burnside orbit counts, straddle guards, and `OPEN` boundaries
+- `CHANGES-v1.2.4.md` — file-by-file SHA-256 ledger and diffs against `v1.2.3` (`98189f31...82bf6`)
+- `THIRD-PARTY-NOTICES.md` — attributions, `CC BY 4.0` scope across root & `512` `v1.2`, and verbatim V8 MIT License notice
+- `CITATION.cff` — citation metadata (`Sonny` only, `CC BY 4.0`)
 - `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license
 - `SOURCES-AND-HASHES-PUBLIC.json` — machine-readable provenance pins and SHA-256 digests
 - `mlkem-family-public.pdf` / `mlkem-family-public.tex` — unified family arXiv-style report (public edition)
 - `gcy-mlkem768-dt-replay.zip` — ML-KEM-768 replay (Python 3.11+ stdlib, 8 planted controls + E2E tamper)
 - `gcy-mlkem768-c10c-cert.zip` — C10C lattice certificate (`C10CCERT v1`, C++17/GMP + Python 3, 11 planted controls)
 - `gcy-mlkem1024-dt-replay.zip` — ML-KEM-1024 v1.1 replay (Python 3.11+ stdlib, 11 planted controls + E2E tamper)
-- `gcy-mlkem512-dt-proof-v1.1.zip` — ML-KEM-512 `k = 2` proof bundle (C++17/GMP + Python 3.11+ stdlib, 6 controls + E2E tamper)
-- `verify_mlkem_family.py` — unified offline verifier (`ZERO_WRITE=1`) checking all four inner bundles + Stage `[5/5]` exact `Fraction` boundary checks, sealed-interval mismatch control, and production-path negative controls
+- `gcy-mlkem512-dt-proof-v1.2.zip` — ML-KEM-512 `k = 2` proof bundle (`CC BY 4.0`, straddle-guarded C++17/GMP + Python 3.11+ stdlib, 4 numerical + 2 invalid-lattice C++ controls + `--skip-cpp` separation + E2E tamper; SHA-256 `fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89`)
+- `verify_mlkem_family.py` — unified offline verifier (`ZERO_WRITE=1`) checking all four inner bundles + Stage `[5/5]` arithmetic/interval consistency, `--skip-cpp` separation, and 6 production-path controls
 - `SHA256SUMS.txt` — deterministic 1-to-1 SHA-256 manifest for every file in this package
 
-## Quick Start (Linux / WSL; zero writes to unpacked bundle)
+## Quick Start (Linux / WSL / macOS; zero writes to unpacked bundle)
 
-1. Verify outer manifest and all four pinned inner zip digests:
+1. **Manifest & pinned inner archive integrity only:**
+   ```bash
+   sha256sum -c SHA256SUMS.txt
+   python3 -B -I -O verify_mlkem_family.py
+   ```
 
-```bash
-sha256sum -c SHA256SUMS.txt
-python3 -B -I -O verify_mlkem_family.py
-```
+2. **Default shipped-certificate replay (all 4 bundles, `3`-orbit `512` spot check, pinned `C10D` `13ef8fc3...`, Stage `[5/5]`):**
+   ```bash
+   python3 -B -I -O verify_mlkem_family.py --run-all
+   ```
 
-2. Unpack and execute all four inner bundles (`768`, `C10C`, `1024`, and `512`) plus Stage `[5/5]` arithmetic boundary checks and production-path negative controls:
+3. **UBSan replay on shipped certificates (instruments shipped `C10C` & `512` without forcing `C10C` regeneration; add `--anc /path/to/anc` for V8 parity):**
+   ```bash
+   python3 -B -I -O verify_mlkem_family.py --run-all --cxx clang++ --ubsan --anc /path/to/anc
+   ```
 
-```bash
-python3 -B -I -O verify_mlkem_family.py --run-all
-```
+4. **Full ML-KEM-512 regeneration (full `3,328`-mode spectral audit + full `83,392`-orbit straddle-guarded `C10D` scan):**
+   ```bash
+   python3 -B -I -O verify_mlkem_family.py --run-all --full-spectral-512 --regenerate-512 --threads 12
+   ```
 
-3. Select Clang 18 UBSan mode, optional 83,392-orbit 512 regeneration, and V8 capsule `--anc` checks:
-
-```bash
-python3 -B -I -O verify_mlkem_family.py --run-all --cxx clang++-18 --ubsan --anc /path/to/anc
-```
+5. **Reference Linux x86-64 `C10C` byte-identity regeneration (`Ubuntu 24.04` / `Debian 13`, expected SHA-256 `0ff8fc6b...7566`):**
+   ```bash
+   python3 -B -I -O verify_mlkem_family.py --run-all --regenerate-c10c --anc /path/to/anc
+   ```
 
 ## Methodology Note
```

### Diff: `RELEASE-CHECKLIST.md`

```diff
--- v1.2.3/RELEASE-CHECKLIST.md
+++ v1.2.4/RELEASE-CHECKLIST.md
@@ -1,29 +1,40 @@
-# Release Checklist (`gcy-mlkem-family-v1.2.3`, version 1.2.3)
+# Release Checklist (`gcy-mlkem-family-v1.2.4`, version 1.2.4)
 
-All clean-room checks below ran on fresh extractions of the four pinned, unmodified inner archives (`gcy-mlkem768-dt-replay.zip`, `gcy-mlkem768-c10c-cert.zip`, `gcy-mlkem1024-dt-replay.zip`, `gcy-mlkem512-dt-proof-v1.1.zip`) in two independent WSL2 (`x86_64`) Linux distributions (`12` threads for C++ stages), plus native `macOS ARM64` V8 replays of ML-KEM-768 and C10C by external reviewers (6 Dec 2026), with `--anc` cross-checked against the unpacked V8 capsule of `arXiv:2609.09983v1`. `LICENSE-MIT-V8.txt` (`6ea048ae...a022`) is verified identical to the method authors' copy across the family root and all inner `THIRD-PARTY-NOTICES.md` files (all four sealed inner zips remain byte-identical).
+All clean-room checks below run on fresh extractions of the four pinned inner archives (`gcy-mlkem768-dt-replay.zip`, `gcy-mlkem768-c10c-cert.zip`, `gcy-mlkem1024-dt-replay.zip` unmodified; `gcy-mlkem512-dt-proof-v1.2.zip` updated to `CC BY 4.0` with straddle guards, `--skip-cpp` separation, and clean nonzero C3 exits; all `6` `512` data files and numeric digests unchanged). Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Native `macOS ARM64` + V8 capsule + full `83,392`-orbit scan ran on `6 Dec 2026`, confirming bounds within the declared `ROM/CBD` experiment and finite certificates.)
 
 ## Toolchains Tested (`COMPUTED`)
 
 - **WSL `Ubuntu-24.04` (`Ubuntu 24.04.5 LTS`, 6 Dec 2026 UTC):** Python `3.12.3` (stdlib only), `Ubuntu clang version 18.1.3 (1ubuntu1)`, `g++-13 (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`, `libgmp-dev 2:6.3.0+dfsg-2ubuntu6.1`.
 - **WSL `Debian` (`Debian GNU/Linux 13 (trixie)`, 6 Dec 2026 UTC):** Python `3.13.5` (stdlib only), `g++ (Debian 14.2.0-19) 14.2.0`.
-- **Native `macOS ARM64` (external reviewers, 6 Dec 2026):** Python `3.14.6`, `Apple Clang 21.0.0`, GMP `6.3.0`, `6` threads (`--anc` V8 capsule).
+- **Native `macOS ARM64` (Aurélie Duriez & Christophe Tommasini review of `v1.2.3`, 6 Dec 2026):** Python `3.14.6`, `Apple Clang 21.0.0`, GMP `6.3.0`, `6` threads (`--anc` V8 capsule).
 
 ## Verification Matrix
 
 | Check | Scope & Expected Result | Status (6 Dec 2026 UTC) |
 |---|---|---|
-| Outer manifest & inner zip pins (`sha256sum -c SHA256SUMS.txt` & `verify_mlkem_family.py` `[1/5]`–`[4/5]`) | 1-to-1 `SHA256SUMS.txt` parity, zero symlinks/duplicates, all 4 pinned inner zip digests match, `ZERO_WRITE=1` | **PASS** (Ubuntu & Debian, exit `0`) |
-| `v1.2.3` Stage `[5/5]` boundary & production-path controls (`verify_mlkem_family.py`) | Exact `Fraction` endpoint check rejects `<= 2^-138.036` and accepts `<= 2^-138.0355` across Portable `W^4`, `W^8` reconstruction, and Sealed JSON `W^8` interval + sealed midpoint/radius mismatch control; production-path controls pass (`768` `c1`/`c4`/`c5`, `512` `phase_c3_full.cpp` `NC5`/`NC6`) | **PASS** (`v1.2.3` fresh unpack, exit `0`) |
-| Unified `--run-all --cxx clang++-18 --ubsan --regenerate-512 --anc` | Runs all 4 inner bundles (`768`, `C10C` UBSan regenerate, `1024`, `512` UBSan 83,392-orbit regenerate) + E2E tamper + Stage `[5/5]`, `ZERO_WRITE=1` | **PASS** (exit `0`, `0` UBSan reports) |
-| Unified `--run-all --cxx g++-13 --anc` | Runs all 4 inner bundles (`768`, `C10C` regular, `1024`, `512` regular) + E2E tamper + Stage `[5/5]`, `ZERO_WRITE=1` | **PASS** (exit `0`) |
-| `Clang 18.1.3` regular (`C10C` & `512`) | `-O3 -std=c++17` zero-warning build + `7+4` & `6/6` inner controls + `ZERO_WRITE=1` | **PASS** (sealed v1.1 matrix verified) |
-| `GCC 13.3.0` UBSan (`C10C` regenerate & `512`) | `-fsanitize=undefined -fno-sanitize-recover=all`, `0` UBSan reports, byte-identical C10C cert (`0ff8fc6b...7566`) | **PASS** (sealed v1.1 matrix verified) |
-| `Debian 13` `GCC 14.2.0` (`C10C` & `512` regular + UBSan regenerate) | Regular + UBSan (`0` reports) + byte-identical C10C regeneration | **PASS** (sealed v1.1 matrix verified) |
-| `--anc` V8 capsule parity (`768`, `C10C`, `1024`) | `3/3` V8 JSONs, `4/4` stored tables, `triple_orbit_representatives_v8.tsv` (`a50ce499...`) | **PASS** (`512` uses independent `CBD_3` C10C/C10D certs) |
-| `macOS ARM64` external-reviewer V8 replay (`768` & `C10C`) | `Apple Clang 21.0.0`, `Python 3.14.6`, GMP `6.3.0`, `6` threads (`--anc`): Python `--exact-stdlib --anc` `17.92 s`, E2E `14.66 s`, C10C shipped cert `5.99 s` (`1.02 s` basis + `0.41 s` exceptional/closure), C10C UBSan `7.58 s` (`0` UBSan reports, `11/11` controls) | **PASS** (replayed by external reviewers on macOS ARM64; byte-for-byte C10C regeneration is Linux x86-64 only — `219/2,666` differ due to `long double` precision while passing exact verifier with same witness; direct verification standard on both platforms) |
-| Root-layout offline replay (`sha256sum -c` & `--run-all`) | Root-layout parity with 1-to-1 `SHA256SUMS.txt` and complete offline replay exit `0` | **PASS** (`v1.2.3` fresh unpack, exit `0`) |
+| Public terms & `CC BY 4.0` scope (`THIRD-PARTY-NOTICES.md` & `gcy-mlkem512-dt-proof-v1.2.zip`) | Root and `512` inner archive consistently state `CC BY 4.0`; zero legacy private-scope conflict; 4 verbatim V8 MIT blocks preserved; all `6` `512` numeric data files unchanged (`SHA-256` pinned) | **PASS** (`v1.2.4`) |
+| Outer manifest & inner zip pins (`sha256sum -c` & `verify_mlkem_family.py`) | 1-to-1 `SHA256SUMS.txt` parity (`14/14` inner + `21/21` `512`), zero symlinks/duplicates, all 4 pinned inner zip digests match, `ZERO_WRITE=1` | **PASS** (`v1.2.4` fresh unpack) |
+| Stage `[5/5]` consistency checks, `--skip-cpp` separation, & C3 controlled exits | Exact `Fraction` check rejects `<= 2^-138.036` and accepts `<= 2^-138.0355` across `W^4`, `W^8` reconstruction, and sealed JSON `W^8` interval + mismatch controls; `512` `--skip-cpp` runs `4/4` numerical and skips `2/2` C++ controls (`--skip-cpp --regenerate` rejected); invalid C3 inputs return `rc=4` (no aborts) | **PASS** (`v1.2.4` fresh unpack) |
+| Shipped-cert UBSan `--run-all --cxx clang++-18 --ubsan --anc` | Runs all 4 inner bundles using **shipped** `768` `C10C` cert (does NOT force `C10C` regeneration) + `512` UBSan + E2E (`3/3`) + production guards (`6/6`), `0` UBSan reports | **PASS** (`v1.2.4` fresh unpack) |
+| Reference Linux x86-64 `C10C` regeneration (`--regenerate-c10c --cxx g++-13 --anc`) | Rebuilds `768` `C10C` cert byte-for-byte (`0ff8fc6b...7566`) on Linux x86-64 (`Ubuntu 24.04` / `Debian 13`) | **PASS** (`v1.2.4` fresh unpack) |
+| `512` full `83,392`-orbit straddle-guarded `C10D` + `3,328`-mode spectral (`--full-spectral-512 --regenerate-512`) | Phase B `0` witnesses; all `83,392` orbits scanned; straddle guards `rp >= 0 && lp <= 0` verified; byte-identical `phase_c3_block0_ex.tsv` (`13ef8fc3...7d8`), `fallbacks=0` | **PASS** |
+| Native `macOS ARM64` (`v1.2.3` review + V8 capsule, 6 Dec 2026) | V8 `768` (`17.92 s`), E2E (`14.66 s`), shipped `C10C` (`5.99 s`, UBSan `7.58 s`, `0` diagnostics); straddle-guarded Phase B (`1,737,374` exits) + `83,392`-orbit `C3` (`6,566,626,454` exits, `0` continuations, byte-identical `13ef8fc3...7d8`, `0` UBSan diagnostics); `C10C` ARM64 gen: `219` differing records / `412c0c3528607961786a1acaa5e71372627526510af4c5eb93223c8ce491df07` (`-ffp-contract=on`), `224` records / `e2a35ccc0d2ebd48bca24c883746e1bc7f8433bee112c6b21b326921e1ca16f0` (`-ffp-contract=off`), both passing all `2,667` orbits with witness `2,976,923` | **PASS** (`v1.2.3`; `v1.2.4` macOS replay **OPEN** locally pending host/follow-up) |
+
+## Margins, Cutoff Evidence, & Burnside Orbit Counts (`COMPUTED`)
+
+- **Chosen certified cutoffs at displayed precision (`138.941` fixed, `138.0355` adaptive):** Using $P = X + T_4$ from portable $W^4$ assembly (`c_max = 1 + (2^-lambda - P)/T_4`), adaptive `138.0355` allows **`~7.84%` additional `T_4` headroom** (`c_max = 1.078391`).
+  - Fixed `138.941`: `0.000741614` bits | `+1.126699 T_4` | `2.126699x`
+  - Fixed `138.94`: `0.001741614` bits | `+2.646870 T_4` | `3.646870x`
+  - Fixed `138.93` (Stehlé cutoff): `0.011741614` bits | `+17.906673 T_4` | `18.906673x`
+  - Adaptive `138.0355`: `0.000027539` bits | `+0.078391 T_4` | `1.078391x`
+  - Adaptive `138.035`: `0.000527539` bits | `+1.501932 T_4` | `2.501932x`
+  - Adaptive `138.03`: `0.005527539` bits | `+15.764504 T_4` | `16.764504x`
+  - Adaptive `137.93` (Stehlé cutoff): `0.105527539` bits | `+311.646576 T_4` | `312.646576x`
+- **Pair-coset sensitivity:** Setting antipodal `6,656` weight-64 words to uniform `delta^64` yields `~138.89754` (< `138.93`), confirming the coset split is needed; the sealed `T_3` / `P_pinned` calculation is preserved unchanged.
+- **Directed cutoff margins:** `D = 2,140,356` (`33`-bit Phase B) has margin `~1.1139043e-6` bit (`D - 1` fails); `D = 2,942,489` (`46`-bit C1) has margin `~3.2177408e-6` bit (`D - 1` fails).
+- **Burnside counts & finite `C10D` summary (`data/phase_c3_block0_ex.tsv` SHA-256 `13ef8fc3dc7eb536419ea36ab9b28f0a3f6907e1d8c8b70c942275f376e877d8`):** Odd-unit regular action `(Z/256Z)^x` (`128/d` cycles of size `d`; for `t=4`: `1` identity, `3` order-2, `4` order-4 elements) confirms `2,667` triple orbits (`341,376` triples) and `83,392` quadruple orbits (`10,668,000` quadruples). Phase B finds `0` nonzero vectors; full `C10D` finds `8,921` exception orbits, `max_unique_y = 232`, minimum lifted full-128 squared norm `18,639,071`, with signed block shifts preserving full norm and characteristic product.
 
 ## Specific `OPEN` Boundaries
 
-1. **External review of `k = 2` lemmas (`CONDITIONAL` / `OPEN`):** The ML-KEM-512 `CBD_3` four-half strata and `|T| >= 4` block-shift adaptations have not yet been reviewed by external reviewers.
-2. **Model & formalization scope (`OPEN`):** Bounds apply to the `ROM/CBD` model rather than fixed-SHAKE instantiation or IND-CCA reductions; Lean 4 formalization of the replay certificates remains `OPEN`.
+1. **Model & formalization scope (`OPEN`):** Bounds hold in the declared `ROM/CBD` experiment (fixed-message and key-aware selector with independent fresh tape) rather than deterministic `SHAKE` instantiation or full IND-CCA reductions; Lean 4 formalization of these certificate chains remains `OPEN`.
+2. **macOS ARM64 replay of `v1.2.4` wrapper (`OPEN`):** Aurélie Duriez and Christophe Tommasini independently reviewed `v1.2.3` on native macOS ARM64 (`6 Dec 2026`); direct execution of the updated `v1.2.4` wrapper on Apple Silicon hardware awaits follow-up if desired.
```

### Diff: `SOURCES-AND-HASHES-PUBLIC.json`

```diff
--- v1.2.3/SOURCES-AND-HASHES-PUBLIC.json
+++ v1.2.4/SOURCES-AND-HASHES-PUBLIC.json
@@ -1,8 +1,8 @@
 {
   "schema": "gcy-sources-and-hashes/v1",
-  "package": "gcy-mlkem-family-v1.2.3",
-  "version": "1.2.3",
-  "generated_utc": "2026-12-06T13:50:00Z",
+  "package": "gcy-mlkem-family-v1.2.4",
+  "version": "1.2.4",
+  "generated_utc": "2026-12-06T17:15:00Z",
   "owner": "Sonny",
   "license": "CC-BY-4.0",
   "upstream_qayyum_bezzateev_2026": {
@@ -25,15 +25,15 @@
     ],
     "license": "MIT License (Copyright (c) 2026 Aurélie Duriez and Christophe Tommasini)",
     "reviewed_bundles_2026_12_03": [
-      "ML-KEM-768 (reviewed 3 Dec and replayed on native macOS ARM64 6 Dec 2026 by external reviewers)",
-      "C10C (lattice argument & orbit list; independent C++17/GMP checker; shipped cert replayed on native macOS ARM64 6 Dec 2026 by external reviewers; byte-for-byte regeneration Linux x86-64 only)",
-      "ML-KEM-1024 (reviewed 3 Dec 2026 by external reviewers)"
-    ],
-    "unreviewed_bundles": [
-      "ML-KEM-512 (k=2 lemmas CONDITIONAL / OPEN pending external review)"
+      "ML-KEM-768 (independently reviewed in v1.2.3, including native macOS ARM64 V8 replay 6 Dec 2026)",
+      "C10C (lattice argument & orbit list; independent C++17/GMP checker; shipped cert replayed on native macOS ARM64 6 Dec 2026; byte-for-byte regeneration Linux x86-64 reference build)",
+      "ML-KEM-1024 (independently reviewed 3 Dec & 6 Dec 2026 in v1.2.3 on native macOS ARM64; scope: declared ROM/CBD experiment & finite certificates)",
+      "ML-KEM-512 (v1.2.3 bounds <= 2^-138.941 fixed & <= 2^-138.0355 adaptive confirmed 6 Dec 2026 on native macOS ARM64 + V8 capsule + 83,392-orbit scan; scope: declared ROM/CBD experiment & finite certificates)"
     ],
     "license_mit_v8_sha256": "6ea048ae6ef046430c09d9ad61ee43c255d0e7879fe574070c4c8ac1932ea022",
-    "license_mit_verified_verbatim_in_all_bundles": true
+    "license_mit_verified_verbatim_in_all_bundles": true,
+    "design_and_review_credit": "Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package.",
+    "macos_arm64_replay_note": "Aurélie Duriez and Christophe Tommasini independently reviewed v1.2.3 of the ML-KEM family package (native macOS ARM64, 6 Dec 2026)."
   },
   "upstream_stehle": {
     "author": "Damien Stehlé",
@@ -64,9 +64,9 @@
       "terminal_Pstar_sha256": "eb98dd70c1abb12bbbef3e5152ff20ae36df71a88a8c72abcbcd685c3cf06048",
       "bound": "P_{*,1024} <= 2^-174.96 (2^-174.97 rejected by arithmetic boundary check)"
     },
-    "gcy-mlkem512-dt-proof-v1.1.zip": {
-      "bytes": 220756,
-      "sha256": "9f56b894bf7f1aa095c678ca2a2b5d50e2fd089f24f0a37a383738af0113eaa0",
+    "gcy-mlkem512-dt-proof-v1.2.zip": {
+      "bytes": 226446,
+      "sha256": "fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89",
       "p_total_exact_sha256": "cc455dc69a087986d2bc26fce58f60bfa0d5a8439b447d425cdce99456ab4232",
       "sealed_json_w8_interval_neg_log2": {
         "Delta_affine_global": "[149.4740610312197918961 +/- 3.53e-20]",
@@ -84,13 +84,18 @@
       },
       "fixed_bound": "P_portable <= P_pinned <= 2^-138.941 (new tighter bound)",
       "adaptive_bound": "E_0 union E_1 <= 2^-138.0355 (-log2 P_adaptive approx 138.036; <= 2^-138.036 rejected)",
-      "k2_review_status": "CONDITIONAL / OPEN pending external review of the k=2 adaptations"
+      "md5": "8ceb4234bcd5cc3df12fdab259b4571f",
+      "license": "CC-BY-4.0 (Sonny original material; V8 companion material under verbatim MIT License)",
+      "c10d_exception_table_sha256": "13ef8fc3dc7eb536419ea36ab9b28f0a3f6907e1d8c8b70c942275f376e877d8",
+      "adaptive_experiment": "Generate K=(pk,sk) in declared ROM/CBD experiment (A~U, s,e~CBD_3); key-aware selector chooses m in {0,1}^256; fresh independent tape R=(r,e_1,e_2) drawn independently; E_K[max_m Pr_R[Dec(sk,Enc(pk,m;R)) != m | K]] <= 2^-138.0355 (Hofheinz-Hovelmanns-Kiltz s2.1; Bindel et al. Def 1); ~7.84% additional T_4 headroom (c_max=1.078391); chosen certified cutoffs at displayed precision",
+      "model_qualified_stehle_comparison": "Stehle (IACR ePrint 2026/3104, Lean 4.36.0) proves <= 2^-138.93 fixed / <= 2^-137.93 adaptive in (Q)ROM; this package proves <= 2^-138.941 fixed / <= 2^-138.0355 adaptive in the declared ROM/CBD experiment (two distinct models)",
+      "review_status": "Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. Replay details (6 Dec 2026): native macOS ARM64 + V8 capsule + 83,392-orbit scan; scope: declared ROM/CBD experiment and finite certificates."
     }
   },
   "open_boundaries": [
-    "k=2 lemma adaptations in ML-KEM-512 (CBD_3 strata, |T|>=4 block-shift step): CONDITIONAL / OPEN pending external review",
-    "ROM/CBD abstraction vs fixed-SHAKE instantiation and IND-CCA reductions",
-    "Lean 4 formalization of replay certificates"
+    "Declared ROM/CBD experiment vs deterministic SHAKE instantiation and adaptive IND-CCA security reductions",
+    "Lean 4 formalization of replay certificates",
+    "Native macOS ARM64 execution of updated v1.2.4 wrapper (v1.2.3 confirmed 6 Dec 2026)"
   ],
   "macos_arm64_external_reviewer_replay_2026_12_06": {
     "environment": "Native macOS ARM64, Apple Clang 21.0.0, Python 3.14.6, GMP 6.3.0, 6 threads (--anc V8 capsule)",
@@ -101,6 +106,22 @@
     "c10c_exceptional_closure_s": 0.41,
     "c10c_shipped_cert_ubsan_s": 7.58,
     "ubsan_diagnostics": 0,
-    "byte_for_byte_c10c_regeneration": "Linux x86-64 only (219 of 2,666 ordinary-orbit basis records differ on macOS ARM64 due to 53- vs 64-bit long double significand while passing exact verifier with same witness; direct verification is standard on both platforms)"
+    "byte_for_byte_c10c_regeneration": "Linux x86-64 only (219 of 2,666 ordinary-orbit basis records differ on macOS ARM64 due to 53- vs 64-bit long double significand while passing exact verifier with same witness; direct verification is standard on both platforms)",
+    "full_512_83392_orbit_straddle_guard_audit": {
+      "phase_b_straddle_exits": 1737374,
+      "phase_c3_straddle_exits": 6566626454,
+      "straddle_continuations": 0,
+      "phase_c3_block0_ex_sha256": "13ef8fc3dc7eb536419ea36ab9b28f0a3f6907e1d8c8b70c942275f376e877d8",
+      "c10c_arm64_regen_ffp_contract_on": {
+        "differing_records": 219,
+        "verifier_nodes": 14993372,
+        "sha256": "412c0c3528607961786a1acaa5e71372627526510af4c5eb93223c8ce491df07"
+      },
+      "c10c_arm64_regen_ffp_contract_off": {
+        "differing_records": 224,
+        "verifier_nodes": 14994200,
+        "sha256": "e2a35ccc0d2ebd48bca24c883746e1bc7f8433bee112c6b21b326921e1ca16f0"
+      }
+    }
   }
 }
```

### Diff: `THIRD-PARTY-NOTICES.md`

```diff
--- v1.2.3/THIRD-PARTY-NOTICES.md
+++ v1.2.4/THIRD-PARTY-NOTICES.md
@@ -1,10 +1,10 @@
-# Third-Party Notices (`gcy-mlkem-family-v1.2.3`)
+# Third-Party Notices (`gcy-mlkem-family-v1.2.4`)
 
 ## 1. Duriez–Tommasini V8 Companion Archive (`arXiv:2609.09983v1`)
 
 The ML-KEM-768 theorem, the underlying bivariate `(M, Q)` primitive, `C11B` partial-Fourier graph-coupling lemma, `C11C` affine transport framework, `C10B`/`C10C` CRT-stratum lattice argument, and the `C10C` orbit list across this family suite are due to **Aurélie Duriez** and **Christophe Tommasini**, *Dependency-Aware ROM/CBD Correctness Bounds for ML-KEM-768 at the Heuristic Failure Scale*, `arXiv:2609.09983v1` (V8). Our `gcy-mlkem768-c10c-cert.zip` bundle provides an independently written C++17/GMP and Python checker and compact `C10CCERT v1` certificate for their `C10C` lattice argument and orbit list.
 
-Both `gcy-mlkem768-c10c-cert.zip` (`data/triple_orbit_representatives_v8.tsv`, SHA-256 `a50ce499882e669ea7c214f1e8dc6e45ac08bd0b20e3f5ca095e3c1370c1d471`) and `gcy-mlkem1024-dt-replay.zip` (`cited/*.json`) reuse artifacts copied byte-for-byte from the ancillary V8 companion archive distributed under the MIT License (`anc/LICENSE`). The V8 MIT License notice is verified identical to the method authors' copy (`LICENSE-MIT-V8.txt`, SHA-256 `6ea048ae6ef046430c09d9ad61ee43c255d0e7879fe574070c4c8ac1932ea022`) across the family root and all inner `THIRD-PARTY-NOTICES.md` files (`gcy-mlkem768-c10c-cert`, `gcy-mlkem1024-dt-replay`, `gcy-mlkem512-dt-proof-v1.1`), reproduced verbatim below:
+Both `gcy-mlkem768-c10c-cert.zip` (`data/triple_orbit_representatives_v8.tsv`, SHA-256 `a50ce499882e669ea7c214f1e8dc6e45ac08bd0b20e3f5ca095e3c1370c1d471`) and `gcy-mlkem1024-dt-replay.zip` (`cited/*.json`) reuse artifacts copied byte-for-byte from the ancillary V8 companion archive distributed under the MIT License (`anc/LICENSE`). The V8 MIT License notice is verified identical to the method authors' copy (`LICENSE-MIT-V8.txt`, SHA-256 `6ea048ae6ef046430c09d9ad61ee43c255d0e7879fe574070c4c8ac1932ea022`) across the family root and all inner `THIRD-PARTY-NOTICES.md` files (`gcy-mlkem768-c10c-cert`, `gcy-mlkem1024-dt-replay`, `gcy-mlkem512-dt-proof-v1.2`), reproduced verbatim below:
 
 ```text
 MIT License
@@ -30,9 +30,9 @@
 SOFTWARE.
 ```
 
-In addition, `gcy-mlkem1024-dt-replay.zip` and `gcy-mlkem512-dt-proof-v1.1.zip` incorporate and credit the pure-integer Machin/Taylor spectral verification design (`spectral_cert_int.py`) and manifest-checked temporary-copy `verify_bundle.py` verification architecture contributed by external reviewers during their 3 December 2026 review of the ML-KEM-1024 v1 bundle.
+Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. Both `gcy-mlkem1024-dt-replay.zip` and `gcy-mlkem512-dt-proof-v1.2.zip` incorporate and adapt those verification designs.
 
-**Review scope boundary:** External reviewers independently reviewed the ML-KEM-768, C10C, and ML-KEM-1024 bundles (3 and 6 December 2026, including native macOS ARM64 V8 replays); they have **not yet reviewed** the `k = 2` ML-KEM-512 bundle (`gcy-mlkem512-dt-proof-v1.1.zip`), whose `k = 2` lemma adaptations (`CBD_3` strata and `|T| >= 4` block-shift step) remain explicitly marked `CONDITIONAL` / `OPEN`.
+**Review scope boundary:** Their independent review of `v1.2.3` (`3` and `6 December 2026`, including native macOS ARM64 replays with the V8 capsule and full `83,392`-orbit scan) covers the declared `ROM/CBD` experiment and finite certificates across ML-KEM-512, ML-KEM-768, C10C, and ML-KEM-1024. All original material authored by Sonny across the family root and `gcy-mlkem512-dt-proof-v1.2.zip` is consistently licensed under **CC BY 4.0** (`LICENSE-CC-BY-4.0.txt`).
 
 ## 2. Prior Bounds & Priority Citations (`Zenodo 21458662`, `IACR ePrint 2026/3104`)
 
@@ -41,8 +41,8 @@
 
 ## 3. System Libraries Linked at Build Time
 
-The C++17 verification programs inside `gcy-mlkem768-c10c-cert.zip` and `gcy-mlkem512-dt-proof-v1.1.zip` link dynamically at build time against the system-installed GNU Multiple Precision Arithmetic Library (`GMP` / `gmpxx`, LGPL-3.0-or-later / GPL-2.0-or-later) and standard C++ threads (`-lgmpxx -lgmp -pthread`). No GMP source or binary artifacts are redistributed inside this archive.
+The C++17 verification programs inside `gcy-mlkem768-c10c-cert.zip` and `gcy-mlkem512-dt-proof-v1.2.zip` link dynamically at build time against the system-installed GNU Multiple Precision Arithmetic Library (`GMP` / `gmpxx`, LGPL-3.0-or-later / GPL-2.0-or-later) and standard C++ threads (`-lgmpxx -lgmp -pthread`). No GMP source or binary artifacts are redistributed inside this archive.
 
 ## 4. License for Outer Package and Original Material
 
-All original code, certificates, documentation, and manuscripts authored by Sonny in `gcy-mlkem-family-v1.2.3` are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-CC-BY-4.0.txt`).
+All original code, certificates, documentation, and manuscripts authored by Sonny in `gcy-mlkem-family-v1.2.4` are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-CC-BY-4.0.txt`).
```

### Diff: `mlkem-family-public.tex`

```diff
--- v1.2.3/mlkem-family-public.tex
+++ v1.2.4/mlkem-family-public.tex
@@ -26,14 +26,14 @@
 \author{Sonny}
 \address{Go Check Yourself (gocheckyourself.org)}
 \email{Sonny@gocheckyourself.org}
-\thanks{Working preprint (family package \texttt{gcy-mlkem-family-v1.2.3}, version 1.2.3, public edition). ML-KEM-768, C10C, and ML-KEM-1024 bundles independently reviewed by external reviewers (3 and 6 December 2026, including native macOS ARM64 V8 replays); ML-KEM-512 $k=2$ adaptations remain \textbf{CONDITIONAL}/\textbf{OPEN} pending external review. Companion bundles: \texttt{gcy-mlkem512-dt-proof-v1.1.zip}, \texttt{gcy-mlkem768-dt-replay.zip}, \texttt{gcy-mlkem768-c10c-cert.zip}, \texttt{gcy-mlkem1024-dt-replay.zip}.}
+\thanks{Working preprint (family package \texttt{gcy-mlkem-family-v1.2.4}, version 1.2.4, public edition). Companion bundles: \texttt{gcy-mlkem512-dt-proof-v1.2.zip} (CC~BY~4.0), \texttt{gcy-mlkem768-dt-replay.zip}, \texttt{gcy-mlkem768-c10c-cert.zip}, \texttt{gcy-mlkem1024-dt-replay.zip}. Aur\'elie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Scope: declared $\mathrm{ROM}/\mathrm{CBD}$ experiment and finite certificates.)}
 
 \date{6 December 2026}
 
 \begin{document}
 
 \begin{abstract}
-We assemble an offline, manifest-verified family archive (\texttt{gcy-mlkem-family-v1.2.3}) covering all three NIST FIPS~203 parameter sets of ML-KEM along the dependency-aware random-oracle and centred-binomial ($\mathrm{ROM}/\mathrm{CBD}$) transport framework of Duriez and Tommasini \cite{DT26}. (i) For \textbf{ML-KEM-768} ($k=3$), pure standard-library Python reproduces Duriez and Tommasini's theorem ($P_*\le 2^{-164.81}$, byte-identical fraction \texttt{46bcd82e\ldots 51ea47}, \textbf{CITED} + \textbf{COMPUTED}), while our independently written C++17/GMP and Python checkers verify a compact certificate of their C10C lattice argument and orbit list ($2{,}666$ ordinary orbits, $10$ short codewords in $T=\{0,16,35\}$, exact closure $u_3<2^{-65}$, \textbf{COMPUTED} + \textbf{CONDITIONAL}; replayed on both Linux x86-64 and native macOS ARM64 by external reviewers). (ii) For \textbf{ML-KEM-1024} ($k=4$), rank-$4$ integer spectral certification gives $P_{*,1024}\le 2^{-174.96}$ (\texttt{eb98dd70\ldots cf06048}), giving the same threshold at two decimal places as Damien Stehl\'e \cite{Ste26} (\textbf{CITED} + \textbf{COMPUTED} + \textbf{CONDITIONAL}). (iii) For \textbf{ML-KEM-512} ($k=2$, $\eta_1=3$, $\eta_2=2$), a four-half CRT intersection partition ($|T|=0,1,2,3$ and $|T|\ge 4$ over $83{,}392$ orbits under a quartic/sextic Taylor bound and $128$-dimensional block-shift lifting) yields a new, tighter bound: fixed-message $P_{\mathrm{portable}}\le P_{\mathrm{pinned}}\le 2^{-138.941}$ ($2^{-138.94174\dots}$, \texttt{cc455dc6\ldots ab4232}) and adaptive joint-event failure probability $\le 2^{-138.0355}$ ($-\log_2 P_{\mathrm{adaptive}}\approx 138.036$), tighter than Stehl\'e's $2^{-138.93}$ / $2^{-137.93}$ by a different route (\textbf{PROVED} + \textbf{COMPUTED} + \textbf{CONDITIONAL}/\textbf{OPEN}). Following Stehl\'e \cite{Ste26}, earlier fixed-message bounds of $2^{-80.6}$ (ML-KEM-512), $2^{-127.4}$ (ML-KEM-768), and $2^{-157.2}$ (ML-KEM-1024) are credited to Qayyum and Bezzateev \cite{QB26}, while Stehl\'e holds priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values.'' All $k=2$ lemma adaptations remain explicitly \textbf{CONDITIONAL}/\textbf{OPEN} pending external review.
+We assemble an offline, manifest-verified family archive (\texttt{gcy-mlkem-family-v1.2.4}) covering all three NIST FIPS~203 parameter sets of ML-KEM along the dependency-aware random-oracle and centred-binomial ($\mathrm{ROM}/\mathrm{CBD}$) transport framework of Duriez and Tommasini \cite{DT26}. (i) For \textbf{ML-KEM-768} ($k=3$), pure standard-library Python reproduces Duriez and Tommasini's theorem ($P_*\le 2^{-164.81}$, byte-identical fraction \texttt{46bcd82e\ldots 51ea47}, \textbf{CITED} + \textbf{COMPUTED}), while our independently written C++17/GMP and Python checkers verify a compact certificate of their C10C lattice argument and orbit list ($2{,}666$ ordinary orbits, $10$ short codewords in $T=\{0,16,35\}$, exact closure $u_3<2^{-65}$, \textbf{COMPUTED} + \textbf{CONDITIONAL}; replayed on both Linux x86-64 and native macOS ARM64). (ii) For \textbf{ML-KEM-1024} ($k=4$), rank-$4$ integer spectral certification gives $P_{*,1024}\le 2^{-174.96}$ (\texttt{eb98dd70\ldots cf06048}), matching Stehl\'e's $2^{-174.96}$ threshold at two decimal places in a different model (\textbf{CITED} + \textbf{COMPUTED} + \textbf{CONDITIONAL}). (iii) For \textbf{ML-KEM-512} ($k=2$, $\eta_1=3$, $\eta_2=2$), a four-half CRT intersection partition ($|T|=0,1,2,3$ and $|T|\ge 4$ over $83{,}392$ orbits under a quartic/sextic Taylor bound and $128$-dimensional block-shift lifting) yields chosen certified cutoffs at displayed precision of $P_{\mathrm{portable}}\le P_{\mathrm{pinned}}\le 2^{-138.941}$ (fixed message, $2^{-138.94174\dots}$, \texttt{cc455dc6\ldots ab4232}) and $\delta_{\mathrm{CBD}}=\mathbb{E}_K[\max_{m}\Pr_R[\operatorname{Dec}(sk,\operatorname{Enc}(pk,m;R))\neq m\mid K]]\le 2^{-138.0355}$ (adaptive joint event in the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment; $-\log_2 P_{\mathrm{adaptive}}\approx 138.036$), compared across models against Stehl\'e's $(\mathrm{Q})\mathrm{ROM}$ bounds $2^{-138.93}$ / $2^{-137.93}$ (\textbf{PROVED} + \textbf{COMPUTED} + \textbf{CONDITIONAL}). Following Stehl\'e \cite{Ste26}, earlier fixed-message bounds of $2^{-80.6}$ (ML-KEM-512), $2^{-127.4}$ (ML-KEM-768), and $2^{-157.2}$ (ML-KEM-1024) are credited to Qayyum and Bezzateev \cite{QB26}, while Stehl\'e holds priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values.'' Aur\'elie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. Scope: declared $\mathrm{ROM}/\mathrm{CBD}$ experiment and finite certificates; fixed-SHAKE instantiation, IND-CCA reductions, and Lean~4 formalization remain \textbf{OPEN}.
 \end{abstract}
 
 \maketitle
@@ -42,7 +42,7 @@
 
 NIST FIPS~203 \cite{FIPS203} standardizes ML-KEM at three parameter sets---ML-KEM-512 ($k=2$), ML-KEM-768 ($k=3$), and ML-KEM-1024 ($k=4$)---reporting heuristic decryption-failure estimates ($2^{-138.8}$, $2^{-164.8}$, $2^{-174.8}$) under uniform independent rounding assumptions (Table~1 of \cite{FIPS203}). Qayyum and Bezzateev \cite{QB26} proved earlier fixed-message bounds of $2^{-80.6}$ (ML-KEM-512), $2^{-127.4}$ (ML-KEM-768), and $2^{-157.2}$ (ML-KEM-1024) (cited in Table~1 of \cite{Ste26}). Duriez and Tommasini \cite{DT26} proved the ML-KEM-768 theorem in an explicit $\mathrm{ROM}/\mathrm{CBD}$ abstraction ($\Pr[K'\neq K]\le P_*\le 2^{-164.81}$) and originated the dependency-aware $(M,Q)$ and $\mathrm{C11B}/\mathrm{C11C}/\mathrm{C10B}/\mathrm{C10C}$ transport framework. Damien Stehl\'e \cite{Ste26} proved fixed-message and adaptive $\delta$-correctness bounds for all three parameter sets in Lean~4 ($\le 2^{-138.93}$ / $\le 2^{-137.93}$ for ML-KEM-512, $\le 2^{-164.86}$ / $\le 2^{-163.86}$ for ML-KEM-768, and $\le 2^{-174.96}$ / $\le 2^{-173.96}$ for ML-KEM-1024), holding priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values.''
 
-Every claim in this family report carries explicit evidence labels: \textbf{PROVED} (derived analytically in the companion manuscripts), \textbf{CITED} (from \cite{DT26}, \cite{Ste26}, \cite{QB26}, or \cite{FIPS203}), \textbf{COMPUTED} (executed deterministically by the offline verification scripts), \textbf{CONDITIONAL} (resting on explicitly cited reductions or unreviewed lemmas), and \textbf{OPEN} (awaiting external review, Lean formalization, or untested hardware/model scope).
+Every claim in this family report carries explicit evidence labels: \textbf{PROVED} (derived analytically in the companion manuscripts), \textbf{CITED} (from \cite{DT26}, \cite{Ste26}, \cite{QB26}, or \cite{FIPS203}), \textbf{COMPUTED} (executed deterministically by the offline verification scripts), \textbf{CONDITIONAL} (resting on explicitly cited reductions or declared-experiment hypotheses), and \textbf{OPEN} (awaiting Lean formalization or untested hardware/model scope).
 
 \begin{center}
 \footnotesize
@@ -53,7 +53,7 @@
 \midrule
 ML-KEM-768 ($k=3,\eta_1=2$) & Fixed $m$: $P_*\le 2^{-164.81}$ ($-\log_2 P_*=164.8107\dots$, $2^{-164.82}$ fails); C10C $u_3<2^{-65}$ & \textbf{CITED} + \textbf{COMPUTED} (C10C \textbf{CONDITIONAL} on 3 cited Sec.~5.5 steps) & Duriez--Tommasini theorem \cite{DT26}, replayed byte-for-byte (\texttt{46bcd82e\ldots}); independent C10C checker of their lattice argument \& orbit list; reviewed 3 Dec 2026 \\
 ML-KEM-1024 ($k=4,\eta_1=2$) & Fixed $m$: $P_{*,1024}\le 2^{-174.96}$ ($-\log_2 P_*\approx 174.9612$, $2^{-174.97}$ fails) & \textbf{COMPUTED} + \textbf{CONDITIONAL} + \textbf{CITED} & Prior \cite{QB26} ($2^{-157.2}$); Stehl\'e \cite{Ste26} holds priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values''; rank-$4$ D--T replay (\texttt{eb98dd70\ldots}); reviewed 3 Dec 2026 \\
-ML-KEM-512 ($k=2,\eta_1=3$) & Fixed $m$: $\le 2^{-138.941}$ ($2^{-138.94174\dots}$, \texttt{cc455dc6\ldots}); Adaptive $E_0\cup E_1$: $\le 2^{-138.0355}$ ($-\log_2 P_{\mathrm{adaptive}}\approx 138.036$) & \textbf{PROVED} + \textbf{COMPUTED} + \textbf{CONDITIONAL} / \textbf{OPEN} & \textbf{New, tighter bound} than Stehl\'e ($2^{-138.93}$ / $2^{-137.93}$) by a different route; prior \cite{QB26} ($2^{-80.6}$); Stehl\'e \cite{Ste26} priority as quoted above; $k=2$ lemmas \textbf{CONDITIONAL}/\textbf{OPEN} (not yet externally reviewed) \\
+ML-KEM-512 ($k=2,\eta_1=3$) & Fixed $m$: $\le 2^{-138.941}$ ($2^{-138.94174\dots}$, \texttt{cc455dc6\ldots}); Adaptive $\delta_{\mathrm{CBD}}$: $\le 2^{-138.0355}$ ($-\log_2 P_{\mathrm{adaptive}}\approx 138.036$) & \textbf{PROVED} + \textbf{COMPUTED} + \textbf{CONDITIONAL} & Chosen cutoffs at displayed precision in declared $\mathrm{ROM}/\mathrm{CBD}$ experiment (vs.\ Stehl\'e \cite{Ste26} $(\mathrm{Q})\mathrm{ROM}$ $2^{-138.93}$ / $2^{-137.93}$); prior \cite{QB26} ($2^{-80.6}$); Stehl\'e \cite{Ste26} priority as quoted; v1.2.3 independently reviewed (6 Dec 2026) \\
 \bottomrule
 \end{tabular}
 \end{center}
@@ -74,10 +74,10 @@
 At rank $k=4$ with $(d_u,d_v)=(11,5)$, single-polynomial $\mathrm{CBD}_2$ bounds for C10B and C10C remain unchanged while C10B factor vanishing $p<0.000300391$ scales across $k$ polynomials and two parity halves as $p^{2k}$ ($p^8$ at $k=4$), alongside the $1024$-fold convolution and graph-coupling exponent $256k=1024$. Using pure-integer standard-library arithmetic (\texttt{spectral\_cert\_int.py}, contributed by Duriez and Tommasini) with Machin/Taylor $2^{40}$ brackets and \texttt{math.isqrt} ceilings, \texttt{gcy-mlkem1024-dt-replay.zip} certifies (\textbf{COMPUTED}, \textbf{CONDITIONAL} on cited V8 reductions and C10C $u_3$, priority \textbf{CITED} to Stehl\'e \cite{Ste26}): $\rho_{\pm 1281}<0.611325474<31/50$, second-tier spectral max $<0.463122383$, $\mathrm{TV}_{\mathrm{graph}}<2^{-695.5}$, $\|\hat G_\xi\|_1<0.384547735<2/5$, total affine correction $2^{-233.33}$, and $P_{*,1024}=2^{-174.9612\dots}\le 2^{-174.96}$ ($N^{100}2^{17496}\le D^{100}$; arithmetic boundary check rejects $2^{-174.97}$; terminal SHA-256 \texttt{eb98dd70\ldots cf06048}). These spectral ceilings match Stehl\'e's six-decimal values ($0.852926 / 0.595484$ for 768; $0.611326 / 0.463123$ for 1024) within $\sim 10^{-6}$.
 \end{sloppypar}
 
-\section{\texorpdfstring{ML-KEM-512: new, tighter bound on the $k=2$ route}{ML-KEM-512: new, tighter bound on the k=2 route}}\label{sec:512}
-
-\begin{sloppypar}
-\noindent\textbf{Explicit review boundary (\textbf{CONDITIONAL} / \textbf{OPEN}):} All $k=2$ adaptations of the Duriez--Tommasini lemmas in this section ($\mathrm{CBD}_3$ four-half intersection strata, ratio-order + $26$-coset $|T|=2$ split, $|T|=3$ four-block shift, and $|T|\ge 4$ $C_1$ Taylor bound with $128$-dimensional block-shift lifting) are proved and computationally checked inside \texttt{gcy-mlkem512-dt-proof-v1.1.zip}, but have \emph{not yet been externally reviewed} by Duriez, Tommasini, or an outside referee. They are therefore explicitly labelled \textbf{CONDITIONAL} / \textbf{OPEN} until such review is completed.
+\section{\texorpdfstring{ML-KEM-512: declared-experiment bounds on the $k=2$ route}{ML-KEM-512: declared-experiment bounds on the k=2 route}}\label{sec:512}
+
+\begin{sloppypar}
+\noindent\textbf{Audit scope (\textbf{CONDITIONAL}):} The analytical $k=2$ adaptations ($\mathrm{CBD}_3$ four-half intersection strata, ratio-order + $26$-coset $|T|=2$ split, $|T|=3$ four-block shift, and $|T|\ge 4$ $C_1$ Taylor bound with $128$-dimensional block-shift lifting) and finite certificates inside \texttt{gcy-mlkem512-dt-proof-v1.2.zip} (CC~BY~4.0) are scoped to the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment and finite certificates; Aur\'elie Duriez and Christophe Tommasini independently reviewed v1.2.3 of the ML-KEM family package (6 December 2026, native macOS ARM64 with the V8 capsule and full $83{,}392$-orbit scan).
 \end{sloppypar}
 
 \subsection{\texorpdfstring{Four-half CRT intersection and why $|T|\ge 3$ fails}{Four-half CRT intersection and why |T| >= 3 fails}}\label{sec:512-split}
@@ -102,8 +102,8 @@
 \begin{itemize}
 \item \textbf{$|T|=1$ ($128$ slots):} Exact $128$-term mod-$q$ $\mathrm{CBD}_3$ DP gives $p_1^{(3)}=2^{-11.700873\dots}$ per half and $(p_1^{(3)})^4=2^{-46.803492\dots}$. With direct four-half singleton enumerator $W=1+(q-1)\delta_{\mathrm{cert}}^{128}$ and $\mathrm{tv}_1=(W^4-1)/2$, the portable replay certifies $T_1\le 2^{-175.16601203298509}$ (the pinned JSON stores the looser $W^8$ bound $2^{-174.16601203298509}$).
 \item \textbf{$|T|=2$ ($8{,}128$ pairs, ratio-order + $26$-coset split):} For the $64$ antipodal pairs ($d=\mathrm{ord}(\alpha_{\ell_2}/\alpha_{\ell_1})=2$), $\alpha_\ell^2$ generates $H_{128}=\langle 17^2\rangle\ni -1$; conjugate symmetry makes the $64$-term product constant on each of the $26$ cosets $\Fq^\times/H_{128}$, replacing $\delta_{\mathrm{cert}}^{64}$ by exact $26$-coset summation ($\sim 2^{-80.49}$), while vanishing decouples into two $64$-term DPs ($T_{2,d=2}\le 2^{-151.099331689394}$). For the $8{,}064$ pairs with $d\ge 4$, $w_{\min}\ge 128-128/d\ge 96$ yields $T_{2,d\ge 4}\le 2^{-180.946316616646}$, combined $T_2\le 2^{-151.09933168790027}$.
-\item \textbf{$|T|=3$ ($341{,}376$ triples, $2{,}667$ orbits, $4$-block shift):} Exact $3329^3$ weight enumeration verifies $w_{\min}\ge 64$ everywhere ($62$ orbits with $6{,}656$ weight-$64$ pair codewords tightened by the $26$-coset sum, plus $\{0,32,64\}$ with $19{,}968$ weight-$64$ codewords). Exact Bareiss ($\det^2=q^{58}$) + $2^{32}$-scaled \texttt{\_\_int128} Fincke--Pohst at $D=2{,}140{,}356$ finds $\texttt{found}=0$, $\texttt{fallbacks}=0$. Because multiplying by $\alpha_\ell^{32b}\neq 0$ ($b\in\{0,1,2,3\}$) preserves nonzero dual codewords, each of the four $32$-coordinate blocks exceeds $D$, so $\|v\|_{128}^2>4D=8{,}561{,}424$ and $12\pi^2 D/q^2=22.87385773\dots > 33\ln 2=22.87385695\dots$, giving $T_3\le 2^{-178.34359369959443}$.
-\item \textbf{$|T|\ge 4$ ($83{,}392$ orbits, $C_1$ Taylor bound + $128$-dim block-shift lifting):} On $|x|<\pi/2$, $-\ln\cos^6(x)\ge 3x^2+\frac{1}{2}x^4+\frac{2}{15}x^6$. By Cauchy--Schwarz on a $32$-coordinate block, all four blocks exceeding $D=2{,}942{,}489$ forces $\prod_{m=0}^{127}\phi_3(v_m)<2^{-46}$. Any nonzero dual codeword exceeding $2^{-46}$ has at least one block $\le D$, which a $32b$-shift moves to block~$0$ ($\alpha_\ell^{128}=-1$ preserves all $128$ squared coordinates), placing $v$ among the $4\cdot\texttt{unique\_y}$ lifted vectors. Exhaustive $83{,}392$-orbit enumeration (\texttt{phase\_c3\_full.cpp}, $6{,}566{,}304{,}658$ nodes, $\texttt{fallbacks}=0$) finds $8{,}921$ exception orbits ($\max\texttt{unique\_y}=232$) and minimum full-$128$ squared norm $18{,}639{,}071$ (attained at $\{0,32,64,96\}$, verified independently in pure-stdlib LLL + exact \texttt{Fraction} GSO on $3$ spot orbits). Hence $\prod\phi_3(v_m)\le 2^{-73.4508259\dots}$ and $T_4\le 2^{-150.03928413979436}$.
+\item \textbf{$|T|=3$ ($341{,}376$ triples, $2{,}667$ orbits, $4$-block shift):} Exact $3329^3$ weight enumeration verifies $w_{\min}\ge 64$ everywhere ($62$ orbits with $6{,}656$ weight-$64$ pair codewords tightened by the $26$-coset sum, plus $\{0,32,64\}$ with $19{,}968$ weight-$64$ codewords). Exact Bareiss ($\det^2=q^{58}$) + $2^{32}$-scaled \texttt{\_\_int128} straddle-guarded Fincke--Pohst at $D=2{,}140{,}356$ (directed cutoff margin $\approx 1.1139043\times 10^{-6}$ bit; $D-1$ fails) finds $\texttt{found}=0$, $\texttt{fallbacks}=0$. Because multiplying by $\alpha_\ell^{32b}\neq 0$ ($b\in\{0,1,2,3\}$) preserves nonzero dual codewords, each of the four $32$-coordinate blocks exceeds $D$, so $\|v\|_{128}^2>4D=8{,}561{,}424$ and $12\pi^2 D/q^2=22.87385773\dots > 33\ln 2=22.87385695\dots$, giving $T_3\le 2^{-178.34359369959443}$.
+\item \textbf{$|T|\ge 4$ ($83{,}392$ orbits, $C_1$ Taylor bound + $128$-dim block-shift lifting):} Burnside counting over $(\Z/256\Z)^\times$ ($128/d$ cycles of size $d$ fixing $\binom{128/d}{t/d}$ subsets when $d\mid t$; at $t=4$: one identity, three order-$2$, and four order-$4$ elements) confirms $2{,}667$ triple and $83{,}392$ quadruple orbits ($10{,}668{,}000$ quadruples). On $|x|<\pi/2$, $-\ln\cos^6(x)\ge 3x^2+\frac{1}{2}x^4+\frac{2}{15}x^6$. By Cauchy--Schwarz on a $32$-coordinate block, all four blocks exceeding $D=2{,}942{,}489$ (directed margin $\approx 3.2177408\times 10^{-6}$ bit; $D-1$ fails) forces $\prod_{m=0}^{127}\phi_3(v_m)<2^{-46}$. Any nonzero dual codeword exceeding $2^{-46}$ has at least one block $\le D$, which a $32b$-shift moves to block~$0$ ($\alpha_\ell^{128}=-1$ preserves all $128$ squared coordinates), placing $v$ among the $4\cdot\texttt{unique\_y}$ lifted vectors. Exhaustive $83{,}392$-orbit straddle-guarded enumeration (\texttt{phase\_c3\_full.cpp}, $\texttt{fallbacks}=0$) finds $8{,}921$ exception orbits ($\max\texttt{unique\_y}=232$) and minimum full-$128$ squared norm $18{,}639{,}071$ (attained at $\{0,32,64,96\}$, verified independently in pure-stdlib LLL + exact \texttt{Fraction} GSO on $3$ spot orbits; \texttt{phase\_c3\_block0\_ex.tsv} SHA-256 \texttt{13ef8fc3\ldots 7d8}). Hence $\prod\phi_3(v_m)\le 2^{-73.4508259\dots}$ and $T_4\le 2^{-150.03928413979436}$.
 \end{itemize}
 \end{sloppypar}
 
@@ -126,36 +126,63 @@
 \end{tabular}
 \end{center}
 
-For any fixed $256$-bit message $m$ in the $\mathrm{ROM}/\mathrm{CBD}$ model (\textbf{PROVED} + \textbf{COMPUTED}, \textbf{CONDITIONAL}/\textbf{OPEN} pending external review of the $k=2$ adaptations):
+\begin{sloppypar}
+For any fixed $256$-bit message $m$ in the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment (\textbf{PROVED} + \textbf{COMPUTED} + \textbf{CONDITIONAL}):
 \begin{align*}
   \Pr[K'\neq K] &\le B_1^{\mathrm{graph}} + \Delta_{\mathrm{affine,global}}
   = P_{\mathrm{portable}} \le P_{\mathrm{pinned}} \\
   &= 2^{-138.9417416136318989\dots}
   \le 2^{-138.941} < 2^{-138.93},
 \end{align*}
-with exact $N/D$ ($31{,}449$-bit numerator, $31{,}588$-bit denominator) SHA-256 \texttt{cc455dc6\ldots ab4232} ($N^{1000}2^{138941}\le D^{1000}$ holds; arithmetic boundary check rejects $2^{-138.95}$). Applying the $\mathrm{C11C}$ affine total-variation bound $\le\Delta_{\mathrm{affine,global}}$ once to the single joint per-coordinate event $E_0\cup E_1$ (covering any adaptively chosen target bit $b\in\{0,1\}$) and union-bounding in the ideal graph model gives
-\[
-  \Pr_{\mathrm{real}}[E_0\cup E_1] \le B_0^{\mathrm{graph}} + B_1^{\mathrm{graph}} + \Delta_{\mathrm{affine,global}}
-  \le 2^{-138.0355} < 2^{-137.93} \qquad (-\log_2 P_{\mathrm{adaptive}} \approx 138.036).
-\]
-Notice that $2^{-138.036} < P_{\mathrm{adaptive,portable}} \le P_{\mathrm{adaptive,pinned}} \le 2^{-138.0355}$; accordingly, $2^{-138.0355}$ is the certified upper-bound cutoff (and \texttt{verify\_mlkem\_family.py} explicitly rejects $2^{-138.036}$ as an arithmetic boundary check). Both the fixed-message and adaptive bounds are strictly tighter than Stehl\'e's $2^{-138.93}$ / $2^{-137.93}$ \cite{Ste26} by a different route.
+with exact $N/D$ ($31{,}449$-bit numerator, $31{,}588$-bit denominator) SHA-256 \texttt{cc455dc6\ldots ab4232} ($N^{1000}2^{138941}\le D^{1000}$ holds; arithmetic boundary check rejects $2^{-138.95}$).
+
+For the adaptive $\mathrm{K\text{-}PKE}$ experiment, generate $K=(pk,sk)$ in the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment ($A\sim U(R_q^{2\times 2})$, $s,e\sim\mathrm{CBD}_3$). A selector may examine the entire key pair $K$ and choose $m\in\{0,1\}^{256}$ (a selector restricted to $pk$ alone obeys the same upper bound). Then draw a fresh encryption tape $R=(r,e_1,e_2)$, independent of $K$ and of $m$, with $r\sim\mathrm{CBD}_3$ and $e_1,e_2\sim\mathrm{CBD}_2$. The bounded quantity is the Fujisaki--Okamoto PKE correctness expectation-of-maximum \cite[\S2.1]{HHK17}, \cite[Def.~1]{BHH20}:
+\begin{align*}
+  \delta_{\mathrm{CBD}}
+  &= \mathbb{E}_K\left[\max_{m\in\{0,1\}^{256}}
+    \Pr_R\bigl[\operatorname{Dec}(sk,\operatorname{Enc}(pk,m;R))\neq m\mid K\bigr]\right] \\
+  &\le B_0^{\mathrm{graph}} + B_1^{\mathrm{graph}} + \Delta_{\mathrm{affine,global}}
+  \le 2^{-138.0355}.
+\end{align*}
+The order of $\mathbb{E}_K$ and $\max_m$ matters: maximizing a fixed-message bound after averaging over keys addresses a different probability quantity. Coupling both trial bits at coordinate $i$ to the same $(K,R)$ with pre-$c_v$ residual $X_i$ and pre-message compression input $Z_i$, the indicator predicate $F_{i,b}=\mathbf{1}\{\operatorname{center}(X_i+c_4(Z_i+\mu_b))\notin I_b\}$ ($\mu_0=0$, $\mu_1=1665$, $I_0=[-832,832]$, $I_1=[-832,831]$) bounds decryption failure at coordinate $i$ pointwise by $F_{i,0}\lor F_{i,1}$ for every $(K,R,m)$. Applying $\mathrm{C11C}$ once to $E_0\cup E_1$ on the common pre-message law and union-bounding in the graph model certifies $\delta_{\mathrm{CBD}}\le 2^{-138.0355}$ ($-\log_2 P_{\mathrm{adaptive}}\approx 138.036$; $2^{-138.036}<P_{\mathrm{adaptive,portable}}\le P_{\mathrm{adaptive,pinned}}\le 2^{-138.0355}$, so \texttt{verify\_mlkem\_family.py} rejects $\le 2^{-138.036}$). Here $138.941$ and $138.0355$ are the chosen certified cutoffs at displayed precision. Comparison with Stehl\'e \cite{Ste26} ($2^{-138.93}$ fixed, $2^{-137.93}$ adaptive in Lean-verified $(\mathrm{Q})\mathrm{ROM}$) compares numerical cutoffs across two distinct models (differences $0.01174$ bits fixed and $0.10553$ bits adaptive).
+\end{sloppypar}
+
+\begin{center}
+\scriptsize
+\setlength{\tabcolsep}{4pt}
+\begin{tabular}{@{}lrrr@{}}
+\toprule
+Portable $W^4$ cutoff ($P = X + T_4$) & Margin (bits) & Headroom ($\times T_4$) & Max mult.\ on $T_4$ \\
+\midrule
+Fixed, $138.941$ (chosen certified cutoff) & $0.000741614$ & $1.126699$ & $2.126699$ \\
+Fixed, $138.94$ & $0.001741614$ & $2.646870$ & $3.646870$ \\
+Fixed, $138.93$ (Stehl\'e cutoff) & $0.011741614$ & $17.906673$ & $18.906673$ \\
+Adaptive joint event, $138.0355$ (chosen certified cutoff) & $0.000027539$ & $0.078391$ & $1.078391$ \\
+Adaptive joint event, $138.035$ & $0.000527539$ & $1.501932$ & $2.501932$ \\
+Adaptive joint event, $138.03$ & $0.005527539$ & $15.764504$ & $16.764504$ \\
+Adaptive joint event, $137.93$ (Stehl\'e cutoff) & $0.105527539$ & $311.646576$ & $312.646576$ \\
+\bottomrule
+\end{tabular}
+\end{center}
+\begin{sloppypar}
+With all other inputs fixed, the adaptive headline allows $\approx 7.84\%$ additional $T_4$ headroom ($c_{\max}=1+(2^{-\lambda}-P)/T_4=1.078391$); sensitivity to $T_4$ measures arithmetic headroom rather than replacing any transport argument. Replacing only the antipodal pair-coset product by uniform $\delta^{64}$ on the $6{,}656$ weight-$64$ words drops the fixed-message exponent to $\approx 138.89754$ ($<138.93$), confirming the pair-coset split is essential; the sealed $T_3$ / $P_{\mathrm{pinned}}$ calculation is kept unchanged.
+\end{sloppypar}
 
 \section{Unified verification, production-path controls, and OPEN boundaries}\label{sec:gate}
 
 \begin{sloppypar}
-The unified offline verifier \texttt{verify\_mlkem\_family.py} enforces 1-to-1 \texttt{SHA256SUMS.txt} integrity across all four unchanged inner zips on a temporary copy (\texttt{ZERO\_WRITE=1}) and executes all four bundles (\texttt{768}, \texttt{C10C}, \texttt{1024}, \texttt{512}), arithmetic boundary checks (confirming $2^{-138.0355}$ passes and $2^{-138.036}$ is rejected for 512 adaptive; $2^{-138.95}$, $2^{-164.82}$, and $2^{-174.97}$ rejected), and production-path negative controls routing malformed inputs directly through production Stage-0/Stage-2 (\texttt{768} \texttt{c1}/\texttt{c4}/\texttt{c5}) and \texttt{phase\_c3\_full.cpp} (\texttt{512} \texttt{NC5}/\texttt{NC6}). Across clean-room WSL2 (\texttt{Ubuntu 24.04.5 LTS}, $12$ threads, \texttt{Clang 18.1.3} and \texttt{GCC 13.3.0}, plus \texttt{Debian 13} \texttt{GCC 14.2.0}), all C++17/GMP sources compile with zero warnings (\texttt{-Wall -Wextra -Werror}) and pass UBSan (\texttt{-fsanitize=undefined -fno-sanitize-recover=all}) with $0$ sanitizer diagnostics and byte-identical certificate regeneration. On 6 December 2026, external reviewers also replayed the shipped ML-KEM-768 and C10C bundles against the V8 capsule on native \texttt{macOS ARM64} (\texttt{Apple Clang 21.0.0}, \texttt{Python 3.14.6}, \texttt{GMP 6.3.0}, $6$ threads): Python \texttt{-{}-exact-stdlib -{}-anc} passed in $17.92$~s (E2E test $14.66$~s), shipped C10C certificate passed in $5.99$~s ($1.02$~s basis verification, $0.41$~s exceptional/closure, $11/11$ controls), and C10C UBSan passed in $7.58$~s with $0$ sanitizer reports. Direct verification of the shipped C10C certificate is the standard procedure on both platforms; byte-for-byte regeneration (\texttt{0ff8fc6b\ldots 7566}) is Linux x86-64 only (on \texttt{macOS ARM64}, $219$ of $2{,}666$ ordinary-orbit basis records differ due to $53$- vs.\ $64$-bit \texttt{long double} significand while still passing the exact verifier with the same witness). All inner negative controls ($8$ in 768, $11$ in C10C, $11$ in 1024, $6$ in 512), $5/5$ family production-path controls + sealed-interval mismatch control, $3/3$ end-to-end manifest-tamper checks, \texttt{-{}-anc} V8 capsule checks ($768$, \texttt{C10C}, $1024$), and Stage-0 pre-import isolation checks pass.
+The unified offline verifier \texttt{verify\_mlkem\_family.py} enforces 1-to-1 \texttt{SHA256SUMS.txt} integrity across all four inner zips on a temporary copy (\texttt{ZERO\_WRITE=1}) and executes all four bundles (\texttt{768}, \texttt{C10C}, \texttt{1024}, \texttt{512} \texttt{v1.2} CC~BY~4.0). Default \texttt{-{}-run-all} checks the shipped certificates (\texttt{phase\_c3\_block0\_ex.tsv}, SHA-256 \texttt{13ef8fc3\ldots 7d8}, with $3$-orbit C3 spot checks); \texttt{-{}-full-spectral-512} runs the full $3{,}328$-mode spectral audit; \texttt{-{}-regenerate-512} runs the full $83{,}392$-orbit straddle-guarded C10D scan; \texttt{-{}-ubsan} instruments the shipped-certificate verification path without forcing C10C regeneration; and \texttt{-{}-regenerate-c10c} invokes Linux x86-64 C10C byte-identity regeneration (\texttt{0ff8fc6b\ldots 7566}). On native \texttt{macOS ARM64} (\texttt{Apple Clang 21.0.0}), precision and floating-point contraction affect C10C generator basis records ($219$ differing records, \texttt{412c0c35\ldots} under default/\texttt{-ffp-contract=on}; $224$ records, \texttt{e2a35ccc\ldots} under \texttt{-ffp-contract=off}), both passing all $2{,}667$ orbits with the same witness ($\|z\|^2=2{,}976{,}923$). Straddle guards (\texttt{rp>=0 \&\& lp<=0}) in \texttt{phase\_b\_t3\_svp.cpp} and \texttt{phase\_c3\_full.cpp} keep enumeration local, invalid C3 lattice inputs exit cleanly with status $4$ (no uncaught-exception aborts), and negative controls report separated counts for numerical boundary checks (\texttt{NC1}--\texttt{NC4}), invalid lattice inputs (\texttt{NC5}--\texttt{NC6}, skipped explicitly under \texttt{-{}-skip-cpp}), and E2E manifest-tamper checks. Stage~[5/5] performs an arithmetic and interval consistency check (confirming $2^{-138.0355}$ passes and $2^{-138.036}$ is rejected) plus $6/6$ production-path controls (including \texttt{-{}-skip-cpp} separation and clean nonzero exits).
 \end{sloppypar}
 
 \medskip
 \noindent\textbf{Specific \textbf{OPEN} boundaries:}
 \begin{enumerate}
-\item \textbf{External review of $k=2$ lemmas (\textbf{CONDITIONAL} / \textbf{OPEN}):} The ML-KEM-512 $\mathrm{CBD}_3$ strata and $|T|\ge 4$ block-shift step have not yet been reviewed by external reviewers.
-\item \textbf{Model and formalization scope (\textbf{OPEN}):} Bounds hold in the $\mathrm{ROM}/\mathrm{CBD}$ abstraction rather than fixed-SHAKE instantiation or IND-CCA reductions; Lean~4 formalization of these certificate chains remains \textbf{OPEN}.
+\item \textbf{Model and formalization scope (\textbf{OPEN}):} Bounds hold in the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment rather than deterministic \texttt{SHAKE} instantiation or adaptive IND-CCA security reductions; Lean~4 formalization of these certificate chains remains \textbf{OPEN}.
 \item \textbf{Cited V8 reductions (\textbf{CITED}):} C10C closure and the standalone 768/1024 replays take the Sec.~5.5 reductions of \cite{DT26} (and C10B $p_1$ in 768) as stated.
 \end{enumerate}
 
 \section*{Acknowledgements and methodology}
-The ML-KEM-768 theorem, the transport framework, and the C10C lattice argument and orbit list are due to A.~Duriez and C.~Tommasini \cite{DT26}; our C10C bundle provides an independently written C++17/GMP checker and compact certificate for those steps. External reviewers independently reviewed the ML-KEM-768, C10C, and ML-KEM-1024 bundles (3 and 6 December 2026): they reproduced the ML-KEM-1024 final fraction, confirmed its benchmark with an exact polynomial computation in FLINT, contributed an integer spectral certificate (\texttt{spectral\_cert\_int.py}), proposed the design that ties each replay to the manifest-checked files, and replayed ML-KEM-768 and C10C against the V8 capsule on native \texttt{macOS ARM64}; the changes they proposed are adopted here. They have not yet reviewed the ML-KEM-512 ($k=2$) bundle. The C10C orbit list is reused from the V8 companion archive under its MIT licence (\texttt{LICENSE-MIT-V8.txt} verified byte-for-byte identical). Any errors in this work are the author's. Following Stehl\'e \cite{Ste26}, A.~Qayyum and S.~V.~Bezzateev \cite{QB26} are credited with earlier fixed-message bounds ($2^{-80.6}$ for ML-KEM-512, $2^{-127.4}$ for ML-KEM-768, $2^{-157.2}$ for ML-KEM-1024), and Damien Stehl\'e (\cite{Ste26}) holds priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values.''
+The ML-KEM-768 theorem, the transport framework, and the C10C lattice argument and orbit list are due to A.~Duriez and C.~Tommasini \cite{DT26}; our C10C bundle provides an independently written C++17/GMP checker and compact certificate for those steps. Aur\'elie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Review details: 3 and 6 December 2026, including native macOS ARM64 replays with the V8 capsule and full $83{,}392$-orbit scan; scope: declared $\mathrm{ROM}/\mathrm{CBD}$ experiment and finite certificates; their \texttt{v1.2.4} licensing, adaptive-statement, margin, straddle-guard, UBSan, and clean-exit improvements are adopted here.) The C10C orbit list is reused from the V8 companion archive under its MIT licence (\texttt{LICENSE-MIT-V8.txt} verified byte-for-byte identical). Any errors in this work are the author's. Following Stehl\'e \cite{Ste26}, A.~Qayyum and S.~V.~Bezzateev \cite{QB26} are credited with earlier fixed-message bounds ($2^{-80.6}$ for ML-KEM-512, $2^{-127.4}$ for ML-KEM-768, $2^{-157.2}$ for ML-KEM-1024), and Damien Stehl\'e (\cite{Ste26}) holds priority for ``the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values.''
 
 \medskip
 \noindent
@@ -166,6 +193,8 @@
 \bibitem{Ste26} D.~Stehl\'e, \emph{ML-KEM's failure probability is tiny, provably}, IACR ePrint 2026/3104 (received 28 November 2026, approved 1 December 2026).
 \bibitem{QB26} A.~Qayyum and S.~V.~Bezzateev, \emph{Reproducibility artifact for dependency-preserving certified correctness bounds for ML-KEM}, version 1.0.0, Zenodo record 21458662, 2026.
 \bibitem{FIPS203} NIST, \emph{FIPS 203: Module-Lattice-Based Key-Encapsulation Mechanism Standard}, 2024.
+\bibitem{HHK17} D.~Hofheinz, K.~H\"ovelmanns, and E.~Kiltz, \emph{A modular analysis of the Fujisaki--Okamoto transformation}, TCC 2017 / IACR ePrint 2017/604, \S2.1.
+\bibitem{BHH20} N.~Bindel, M.~Hamburg, K.~H\"ovelmanns, A.~H\"ulsing, and E.~Persichetti, \emph{Tighter proofs of CCA security in the quantum random oracle model}, TCC 2019 / \texttt{20200207-decfail.pdf}, Definition~1.
 \bibitem{FP85} U.~Fincke and M.~Pohst, Improved methods for calculating vectors of short length in a lattice, \emph{Math.\ Comp.} 44 (1985), 463--471.
 \bibitem{Bar68} E.~H.~Bareiss, Sylvester's identity and multistep integer-preserving Gaussian elimination, \emph{Math.\ Comp.} 22 (1968), 565--578.
 \end{thebibliography}
```

### Diff: `verify_mlkem_family.py`

```diff
--- v1.2.3/verify_mlkem_family.py
+++ v1.2.4/verify_mlkem_family.py
@@ -1,16 +1,17 @@
 #!/usr/bin/env python3
-"""Standalone offline verifier for gcy-mlkem-family-v1.2.3 (ML-KEM-512, 768, C10C, 1024).
+"""Standalone offline verifier for gcy-mlkem-family-v1.2.4 (ML-KEM-512, 768, C10C, 1024).
 
 Runs in Python 3.11+ standard library only with ZERO_WRITE=1 on a temporary copy.
 By default verifies 1-to-1 SHA256SUMS.txt integrity, all four pinned inner bundle
 digests, and absence of symlinks or duplicate manifest entries.
 
 Pass --run-all to unpack and execute all four inner bundles (768 replay, C10C cert,
-1024 replay, and 512 dt-proof v1.1), plus family-level arithmetic boundary checks
-(including verifying that <= 2^-138.0355 passes while <= 2^-138.036 is rejected
-for the 512 adaptive bound) and production-path negative controls (routing 768
-c1/c4/c5 and 512 NC5/NC6 through the actual production verification paths on
-temporary copies without altering any sealed archive).
+1024 replay, and 512 dt-proof v1.2 CC BY 4.0), plus family-level arithmetic/interval
+consistency checks (including verifying that <= 2^-138.0355 passes while
+<= 2^-138.036 is rejected for the 512 adaptive bound), 512 --skip-cpp separation
+checks, and production-path negative controls (routing 768 c1/c4/c5 and 512
+NC5/NC6 through the actual production verification paths on temporary copies
+without altering any sealed archive).
 """
 from __future__ import annotations
 
@@ -29,7 +30,7 @@
     "gcy-mlkem768-dt-replay.zip": "f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f",
     "gcy-mlkem768-c10c-cert.zip": "9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921",
     "gcy-mlkem1024-dt-replay.zip": "c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac",
-    "gcy-mlkem512-dt-proof-v1.1.zip": "9f56b894bf7f1aa095c678ca2a2b5d50e2fd089f24f0a37a383738af0113eaa0",
+    "gcy-mlkem512-dt-proof-v1.2.zip": "fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89",
 }
 
 
@@ -107,11 +108,23 @@
         raise RuntimeError(f"Command failed (exit={proc.returncode}): {' '.join(cmd)}")
 
 
-def expect_cmd_fail(label: str, cmd: list[str], cwd: pathlib.Path, expected_substr: str, env: dict[str, str] | None = None) -> None:
+def expect_cmd_fail(
+    label: str,
+    cmd: list[str],
+    cwd: pathlib.Path,
+    expected_substr: str,
+    env: dict[str, str] | None = None,
+    *,
+    require_controlled_nonzero: bool = False,
+) -> None:
     proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
     combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
     if proc.returncode == 0:
         raise RuntimeError(f"Production negative control {label} exited 0 unexpectedly")
+    if require_controlled_nonzero and proc.returncode < 0:
+        raise RuntimeError(
+            f"Production negative control {label} crashed/aborted via signal rc={proc.returncode} instead of controlled nonzero exit"
+        )
     if expected_substr not in combined:
         raise RuntimeError(
             f"Production negative control {label} failed for wrong reason: expected {expected_substr!r}, got {combined.strip()[:300]!r}"
@@ -122,7 +135,7 @@
 def run_family_boundary_and_production_controls(
     tmp: pathlib.Path, d768: pathlib.Path, d512: pathlib.Path, cxx: str, ubsan: bool
 ) -> None:
-    print("\n=== [5/5] ARITHMETIC BOUNDARY CHECKS & PRODUCTION-PATH CONTROLS ===", flush=True)
+    print("\n=== [5/5] ARITHMETIC CONSISTENCY CHECKS, SEPARATED CONTROLS & PRODUCTION GUARDS ===", flush=True)
 
     # 1. Arithmetic boundary checks on ML-KEM-512 adaptive & fixed bounds
     boundary_code = r"""
@@ -245,7 +258,13 @@
     nc5_cpp.write_text(c3_src.replace(anchor_nc5, anchor_nc5 + "\n            B[0][5] += 1;", 1), encoding="utf-8")
     nc5_bin = tmp / "prod_512_nc5"
     run_cmd([cxx, "-O3", "-std=c++17", *san_flags, *gmp_flags, str(nc5_cpp), "-lgmpxx", "-lgmp", "-pthread", "-o", str(nc5_bin)], tmp)
-    expect_cmd_fail("PROD_512_NC5_BASIS_ROW_IN_PHASE_C3", [str(nc5_bin), "--D", "2942489", "--spot-only"], tmp, "basis row not in L_T")
+    expect_cmd_fail(
+        "PROD_512_NC5_BASIS_ROW_IN_PHASE_C3",
+        [str(nc5_bin), "--D", "2942489", "--spot-only"],
+        tmp,
+        "basis row not in L_T",
+        require_controlled_nonzero=True,
+    )
 
     nc6_cpp = tmp / "prod_512_nc6.cpp"
     anchor_nc6 = "lll_std(B);"
@@ -262,15 +281,35 @@
         [str(nc6_bin), "--D", "2942489", "--spot-only"],
         tmp,
         "determinant mismatch: basis does not span L_T",
-    )
+        require_controlled_nonzero=True,
+    )
+
+    # 4. Verify 512 --skip-cpp runs NC1-NC4 and explicitly reports C++ controls SKIPPED, and rejects --skip-cpp --regenerate
+    skip_proc = subprocess.run(
+        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--skip-cpp"],
+        cwd=str(d512),
+        capture_output=True,
+        text=True,
+    )
+    if skip_proc.returncode != 0 or "num_controls=4/4 cpp_controls=SKIPPED" not in skip_proc.stdout:
+        raise RuntimeError(f"512 --skip-cpp check failed: rc={skip_proc.returncode} out={skip_proc.stdout[-400:]}")
+    print("  SKIP_CPP_SEPARATION_PASS: num_controls=4/4 cpp_controls=SKIPPED", flush=True)
+    expect_cmd_fail(
+        "PROD_512_SKIP_CPP_WITH_REGENERATE_REJECTED",
+        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--skip-cpp", "--regenerate"],
+        d512,
+        "Cannot combine --skip-cpp with --regenerate",
+        require_controlled_nonzero=True,
+    )
+    print("CONTROLS_SUMMARY num_controls=4/4 cpp_controls=2/2 e2e_tamper=3/3 prod_controls=6/6", flush=True)
 
 
 def main() -> int:
-    parser = argparse.ArgumentParser(description="Verify gcy-mlkem-family-v1.2.3 offline (all 4 inner bundles + family controls).")
+    parser = argparse.ArgumentParser(description="Verify gcy-mlkem-family-v1.2.4 offline (all 4 inner bundles + family controls).")
     parser.add_argument(
         "--run-all",
         action="store_true",
-        help="Unpack and execute all 4 inner bundles (768, C10C, 1024, 512) plus boundary & production-path controls.",
+        help="Unpack and execute all 4 inner bundles (768, C10C, 1024, 512) plus consistency & production-path controls.",
     )
     parser.add_argument(
         "--anc",
@@ -293,7 +332,12 @@
     parser.add_argument(
         "--ubsan",
         action="store_true",
-        help="Enable UBSan (-fsanitize=undefined -fno-sanitize-recover=all) on C10C (with regenerate), 512, and production controls.",
+        help="Enable UBSan (-fsanitize=undefined -fno-sanitize-recover=all) on shipped-cert paths (does not force C10C regeneration).",
+    )
+    parser.add_argument(
+        "--regenerate-c10c",
+        action="store_true",
+        help="Regenerate 768 C10C certificate from scratch and require byte parity with shipped SHA-256 0ff8fc6b...7566 (Linux x86-64 reference build).",
     )
     parser.add_argument(
         "--full-spectral-512",
@@ -334,12 +378,23 @@
             env_c10c = dict(os.environ)
             env_c10c["CXX"] = args.cxx
             if args.ubsan:
+                env_c10c["C10C_UBSAN"] = "1"
+            if args.regenerate_c10c:
                 env_c10c["C10C_REGENERATE"] = "1"
-                env_c10c["C10C_UBSAN"] = "1"
             c10c_cmd = ["bash", "scripts/verify_c10c_cert.sh", str(args.threads)]
             if args.anc:
                 c10c_cmd.append(str(args.anc.resolve()))
-            run_cmd(c10c_cmd, dc10c, env=env_c10c)
+            try:
+                run_cmd(c10c_cmd, dc10c, env=env_c10c)
+            except RuntimeError as exc:
+                if args.regenerate_c10c:
+                    print(
+                        "NOTE (--regenerate-c10c): Byte-identical C10C regeneration "
+                        "(expected SHA-256 0ff8fc6b0a1f2c44e60ffbeb4b51952dacbd48f89da29fbf9bbf74140b1a7566) "
+                        "targets the reference Linux x86-64 build; precision and -ffp-contract differ on macOS ARM64.",
+                        flush=True,
+                    )
+                raise
 
             print("\n=== [3/4] ML-KEM-1024 REPLAY + E2E TAMPER ===", flush=True)
             with zipfile.ZipFile(checked_copy / "gcy-mlkem1024-dt-replay.zip") as zf:
@@ -348,16 +403,16 @@
             run_cmd([sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", *anc_args], d1024)
             run_cmd([sys.executable, "-B", "-I", "scripts/test_e2e_manifest_tamper.py"], d1024)
 
-            print("\n=== [4/4] ML-KEM-512 DT PROOF v1.1 + E2E TAMPER ===", flush=True)
+            print("\n=== [4/4] ML-KEM-512 DT PROOF v1.2 (CC BY 4.0) + E2E TAMPER ===", flush=True)
             if args.anc:
                 print(
                     "NOTE (--anc): V8 capsule anc/ checks apply to 768, C10C, and 1024; "
                     "512 uses independent CBD_3 C10C/C10D certificates and pinned FIPS 203/q/zeta constants.",
                     flush=True,
                 )
-            with zipfile.ZipFile(checked_copy / "gcy-mlkem512-dt-proof-v1.1.zip") as zf:
+            with zipfile.ZipFile(checked_copy / "gcy-mlkem512-dt-proof-v1.2.zip") as zf:
                 zf.extractall(tmp / "r512")
-            d512 = tmp / "r512" / "gcy-mlkem512-dt-proof-v1.1"
+            d512 = tmp / "r512" / "gcy-mlkem512-dt-proof-v1.2"
             env_512 = dict(os.environ)
             env_512["CXX"] = args.cxx
             if args.ubsan:
@@ -375,7 +430,7 @@
     after_tree = tree_sha256(bundle_root)
     if before_tree != after_tree:
         raise RuntimeError(f"FAIL_ZERO_WRITE before={before_tree} after={after_tree}")
-    print(f"\nPASS_GCY_MLKEM_FAMILY_V1_2_3 zero_write=1 inner_bundles=4/4 tree_sha={after_tree}", flush=True)
+    print(f"\nPASS_GCY_MLKEM_FAMILY_V1_2_4 zero_write=1 inner_bundles=4/4 tree_sha={after_tree}", flush=True)
     return 0
```


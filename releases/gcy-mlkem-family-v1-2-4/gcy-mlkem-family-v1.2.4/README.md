# ML-KEM Family Verification Package (`gcy-mlkem-family-v1.2.4`, version 1.2.4)

Prepared by Sonny (`Go Check Yourself`, `https://gocheckyourself.org`) on 6 December 2026 under **CC BY 4.0** (`LICENSE-CC-BY-4.0.txt`) for all original material (including `gcy-mlkem512-dt-proof-v1.2.zip`; V8 companion artifacts remain under their verbatim MIT License in `THIRD-PARTY-NOTICES.md`). Unites all three NIST FIPS 203 ML-KEM parameter sets (**ML-KEM-512**, **ML-KEM-768** + complete **C10C**, and **ML-KEM-1024**) along the dependency-aware `ROM/CBD` route of Aurélie Duriez and Christophe Tommasini (`arXiv:2609.09983v1`), with earlier fixed-message bounds credited to A. Qayyum and S. V. Bezzateev (`Zenodo 21458662`, 2026) and priority credits to Damien Stehlé (`IACR ePrint 2026/3104`).

## Headline Family Summary (Declared `ROM/CBD` Experiment)

- **ML-KEM-768 (`k = 3`, `CITED` + `COMPUTED`):** Replays Duriez–Tommasini's theorem (`P_* <= 2^-164.81`, `-log2 P_* = 164.8107...`, `2^-164.82` rejected by arithmetic boundary check; canonical V8 fraction digest `46bcd82e...51ea47`). For C10C, their lattice argument and orbit list are verified by our independently written C++17/GMP checker and compact certificate (`2,666` ordinary orbits, `T = {0, 16, 35}` `10` short codewords, exact closure `u_3 < 2^-65`, `CONDITIONAL` on 3 cited Sec. 5.5 reductions). Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Native macOS ARM64 V8 replays ran on 6 Dec 2026.) Direct verification of the shipped C10C certificate (`0ff8fc6b...7566`) is standard on both Linux x86-64 and macOS ARM64; byte-for-byte C10C regeneration is Linux x86-64 reference-only (`219` differing basis records / `412c0c35...` with default `-ffp-contract=on` or `224` differing records / `e2a35ccc...` with `-ffp-contract=off` on Apple Clang 21.0.0 ARM64, both passing all `2,667` orbits with witness `2,976,923`). Earlier fixed-message bound `2^-127.4` (`QB26`).
- **ML-KEM-1024 (`k = 4`, `COMPUTED` + `CONDITIONAL` + `CITED`):** Rank-4 replay via pure-integer standard-library `spectral_cert_int.py` gives `P_{*,1024} <= 2^-174.96` (`-log2 P_* ~ 174.9612`, `2^-174.97` rejected; SHA-256 `eb98dd70...cf06048`), giving the same threshold at two decimal places (`2^-174.96`) as Stehlé (`IACR ePrint 2026/3104`), who holds priority for *"the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"* (confirmed in the independent review of `v1.2.3`, scoped to the declared `ROM/CBD` experiment and finite certificates). Earlier fixed-message bound `2^-157.2` (`QB26`).
- **ML-KEM-512 (`k = 2`, `PROVED` + `COMPUTED` + `CONDITIONAL`):** Proven in the declared `ROM/CBD` experiment (fixed-message `P_portable <= P_pinned <= 2^-138.941`, sealed JSON `W^8`: `138.941741613631898901872 +/- 3.90e-23`, exact `N/D` SHA-256 `cc455dc6...ab4232`, portable `W^4`: `138.941741613649869757...`; and adaptive `K-PKE` experiment `E_K[ max_{m in {0,1}^256} Pr_R[ Dec(sk, Enc(pk, m; R)) != m | K ] ] <= 2^-138.0355` for a key-aware selector choosing `m` before an independent fresh tape `R = (r, e_1, e_2)`, citing Hofheinz–Hövelmanns–Kiltz §2.1 and Bindel et al. Def. 1). `138.941` and `138.0355` are the chosen certified cutoffs at displayed precision (`-log2 P_adaptive approx 138.036`; `<= 2^-138.036` is false and rejected). Three adaptive expressions (`[138.0355275389255234827 +/- 1.76e-20]`, `138.035527538925522872...`, and `138.035527538935112129...`) agree cleanly; adaptive headline has `~7.84%` additional `T_4` headroom (`c_max = 1.078391`). Two-model comparison: Damien Stehlé (`IACR ePrint 2026/3104`, Lean `4.36.0`) proves `<= 2^-138.93` (fixed) and `<= 2^-137.93` (adaptive) in a separate `(Q)ROM` model, holding priority as quoted above, while our declared `ROM/CBD` experiment gives cutoffs `0.01174` bits (fixed) and `0.10553` bits (adaptive) smaller (`QB26` earlier fixed-message `2^-80.6`). Confirmed by Aurélie Duriez and Christophe Tommasini in their independent `v1.2.3` review on native macOS ARM64 (`6 Dec 2026`, V8 capsule + `83,392`-orbit scan; scope: declared `ROM/CBD` experiment and finite certificates).

## Contents

- `README.md` — overview, adaptive experiment statement, model comparison, and split Quick Start commands
- `RELEASE-CHECKLIST.md` — cross-platform WSL2 & macOS ARM64 verification matrix, `T_4`/cutoff margins, Burnside orbit counts, straddle guards, and `OPEN` boundaries
- `CHANGES-v1.2.4.md` — file-by-file SHA-256 ledger and diffs against `v1.2.3` (`98189f31...82bf6`)
- `THIRD-PARTY-NOTICES.md` — attributions, `CC BY 4.0` scope across root & `512` `v1.2`, and verbatim V8 MIT License notice
- `CITATION.cff` — citation metadata (`Sonny` only, `CC BY 4.0`)
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license
- `SOURCES-AND-HASHES-PUBLIC.json` — machine-readable provenance pins and SHA-256 digests
- `mlkem-family-public.pdf` / `mlkem-family-public.tex` — unified family arXiv-style report (public edition)
- `gcy-mlkem768-dt-replay.zip` — ML-KEM-768 replay (Python 3.11+ stdlib, 8 planted controls + E2E tamper)
- `gcy-mlkem768-c10c-cert.zip` — C10C lattice certificate (`C10CCERT v1`, C++17/GMP + Python 3, 11 planted controls)
- `gcy-mlkem1024-dt-replay.zip` — ML-KEM-1024 v1.1 replay (Python 3.11+ stdlib, 11 planted controls + E2E tamper)
- `gcy-mlkem512-dt-proof-v1.2.zip` — ML-KEM-512 `k = 2` proof bundle (`CC BY 4.0`, straddle-guarded C++17/GMP + Python 3.11+ stdlib, 4 numerical + 2 invalid-lattice C++ controls + `--skip-cpp` separation + E2E tamper; SHA-256 `fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89`)
- `verify_mlkem_family.py` — unified offline verifier (`ZERO_WRITE=1`) checking all four inner bundles + Stage `[5/5]` arithmetic/interval consistency, `--skip-cpp` separation, and 6 production-path controls
- `SHA256SUMS.txt` — deterministic 1-to-1 SHA-256 manifest for every file in this package

## Quick Start (Linux / WSL / macOS; zero writes to unpacked bundle)

1. **Manifest & pinned inner archive integrity only:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   python3 -B -I -O verify_mlkem_family.py
   ```

2. **Default shipped-certificate replay (all 4 bundles, `3`-orbit `512` spot check, pinned `C10D` `13ef8fc3...`, Stage `[5/5]`):**
   ```bash
   python3 -B -I -O verify_mlkem_family.py --run-all
   ```

3. **UBSan replay on shipped certificates (instruments shipped `C10C` & `512` without forcing `C10C` regeneration; add `--anc /path/to/anc` for V8 parity):**
   ```bash
   python3 -B -I -O verify_mlkem_family.py --run-all --cxx clang++ --ubsan --anc /path/to/anc
   ```

4. **Full ML-KEM-512 regeneration (full `3,328`-mode spectral audit + full `83,392`-orbit straddle-guarded `C10D` scan):**
   ```bash
   python3 -B -I -O verify_mlkem_family.py --run-all --full-spectral-512 --regenerate-512 --threads 12
   ```

5. **Reference Linux x86-64 `C10C` byte-identity regeneration (`Ubuntu 24.04` / `Debian 13`, expected SHA-256 `0ff8fc6b...7566`):**
   ```bash
   python3 -B -I -O verify_mlkem_family.py --run-all --regenerate-c10c --anc /path/to/anc
   ```

## Methodology Note

Drafts, verification code, and adversarial cross-checks were developed with an AI-agnostic, multi-provider workflow; no single model forms a judgment or receives authorship credit. Every result labelled `COMPUTED` rests solely on the standalone, offline, deterministic replay scripts and planted-fault checks accompanying this note.

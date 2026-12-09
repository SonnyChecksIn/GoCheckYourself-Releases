# ML-KEM Family Verification Package (`gcy-mlkem-family-v1.2.6`, version 1.2.6)

Prepared by Sonny (`Go Check Yourself`, `https://gocheckyourself.org`) on 9 December 2026 under **CC BY 4.0** (`LICENSE-CC-BY-4.0.txt`) for all original material (including `gcy-mlkem512-dt-proof-v1.2.zip`; V8 companion artifacts remain under their verbatim MIT License in `THIRD-PARTY-NOTICES.md`). Unites all three NIST FIPS 203 ML-KEM parameter sets (**ML-KEM-512**, **ML-KEM-768** + complete **C10C**, and **ML-KEM-1024**) along the dependency-aware `ROM/CBD` route (`arXiv:2609.09983v1`), with earlier fixed-message bounds credited to A. Qayyum and S. V. Bezzateev (`Zenodo 21458662`, 2026) and priority credits to Damien Stehlé (`IACR ePrint 2026/3104`). Release note: verification hardening; findings ledger added (mathematics, claims, bounds, and all four inner archives unchanged).

## Headline Family Summary (Declared `ROM/CBD` Experiment)

<!-- GCY-SUMMARY:readme_headline:START -->
- [CLAIM:MLKEM-768-FIXED] (CITED): ML-KEM-768 ($k=3$, fixed-message $\mathrm{ROM}/\mathrm{CBD}$): replays Duriez--Tommasini (arXiv:2609.09983v1) certifying $P_* \le 2^{-164.81}$ ($-\log_2 P_* = 164.8107\dots$, $2^{-164.82}$ rejected; canonical fraction SHA-256 \texttt{46bcd82e\ldots 51ea47}; earlier QB26 bound $2^{-127.4}$).
- [CLAIM:MLKEM-768-C10C] (COMPUTED, CONDITIONAL): ML-KEM-768 C10C ($2{,}667$ orbits, $341{,}376$ triples): independent C++17/GMP checker verifies $2{,}666$ ordinary orbits ($\det(B)^2 = 3329^{58}$) and $10$ short codewords in $T = \{0,16,35\}$ (full energy $95{,}302{,}612$), closing $u_3 < 2^{-65}$ conditional on $3$ cited Sec. 5.5 reductions; shipped certificate \texttt{0ff8fc6b\ldots 7566} standard on Linux x86-64 and macOS ARM64.
- [CLAIM:MLKEM-1024-FIXED] (COMPUTED, CONDITIONAL): ML-KEM-1024 ($k=4$, fixed-message $\mathrm{ROM}/\mathrm{CBD}$): pure-integer spectral certification gives $P_{*,1024} \le 2^{-174.96}$ ($-\log_2 P_* \approx 174.9612$, $2^{-174.97}$ rejected; SHA-256 \texttt{eb98dd70\ldots cf06048}), matching Stehlé (IACR ePrint 2026/3104) at two decimal places across models while Stehlé holds priority for "the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values" (earlier QB26 bound $2^{-157.2}$).
- [CLAIM:MLKEM-512-FIXED] (PROVED, CONDITIONAL): ML-KEM-512 ($k=2$, fixed-message, declared $\mathrm{ROM}/\mathrm{CBD}$ experiment): $P_{\mathrm{portable}} \le P_{\mathrm{pinned}} \le 2^{-138.941}$ (chosen certified cutoff at displayed precision; $-\log_2 P_{\mathrm{pinned}} = 138.941741613631898901872 \pm 3.90\mathrm{e}{-23}$, exact fraction SHA-256 \texttt{cc455dc6\ldots ab4232}, $2^{-138.95}$ rejected; $83{,}392$ quadruple orbits, C10D table SHA-256 \texttt{13ef8fc3\ldots 7d8}; earlier QB26 bound $2^{-80.6}$).
- [CLAIM:MLKEM-512-ADAPTIVE] (PROVED, CONDITIONAL): ML-KEM-512 adaptive K-PKE experiment (declared $\mathrm{ROM}/\mathrm{CBD}$ experiment): generate $K=(pk,sk)$ with uniform matrix and independent key noise; a key-aware selector chooses $m \in \{0,1\}^{256}$; draw a fresh independent encryption tape $R=(r,e_1,e_2)$ independent of $K$ and $m$; then the expectation of the maximum satisfies $\delta_{\mathrm{CBD}} = \mathbb{E}_K[\max_{m \in \{0,1\}^{256}} \Pr_R[\operatorname{Dec}(sk,\operatorname{Enc}(pk,m;R)) \ne m \mid K]] \le 2^{-138.0355}$ (chosen certified cutoff at displayed precision; $2^{-138.036}$ rejected; $7.84$ percent additional $T_4$ headroom, $c_{\max} = 1.078391$; Hofheinz--Hövelmanns--Kiltz Sec. 2.1, Bindel et al. Def. 1). Two-model comparison: Stehlé (IACR ePrint 2026/3104, Lean 4.36.0) proves $\le 2^{-138.93}$ fixed and $\le 2^{-137.93}$ adaptive in $(\mathrm{Q})\mathrm{ROM}$, while our declared $\mathrm{ROM}/\mathrm{CBD}$ experiment yields cutoffs $0.01174$ bits (fixed) and $0.10553$ bits (adaptive) smaller.
- [CLAIM:MLKEM-FAMILY-SCOPE] (OPEN): Explicit OPEN boundaries: bounds apply strictly to the declared $\mathrm{ROM}/\mathrm{CBD}$ experiment and finite certificates; deterministic SHAKE instantiation, full IND-CCA reductions, and Lean 4 formalization of these certificate chains remain OPEN.
- [CLAIM:MLKEM-FAMILY-CREDIT-LICENSE] (CITED): Credits and CC BY 4.0 license (prior release review): Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. Original material across root and 512 v1.2 is licensed CC BY 4.0 with 4 verbatim V8 MIT blocks preserved.
<!-- GCY-SUMMARY:readme_headline:END -->

## Contents

- `README.md` — overview, claim ledger headline, and Quick Start commands
- `FINDINGS-CLOSURE.md` — findings closure ledger (`14` finding IDs across prior review rounds and verification hardening)
- `RELEASE-CHECKLIST.md` — cross-platform verification matrix, `T_4`/cutoff margins, Burnside orbit counts, straddle guards, and `OPEN` boundaries
- `CHANGES-v1.2.6.md` — file-by-file SHA-256 changelog against prior `v1.2.5` (`919413d1...03d02`), `v1.2.3` (`98189f31...82bf6`), and live Zenodo `v1.2.4` (`24900452`, `5378651a...d9ec`)
- `THIRD-PARTY-NOTICES.md` — attributions, `CC BY 4.0` scope across root & `512` `v1.2`, and verbatim V8 MIT License notice
- `CITATION.cff` — citation metadata (`Sonny` only, `CC BY 4.0`)
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license
- `SOURCES-AND-HASHES-PUBLIC.json` — machine-readable provenance pins and SHA-256 digests
- `claims.json` & `scripts/gcy_claims.py` — claim-to-evidence ledger (`gcy-claims-v2.1`) and library-only offline stdlib claim verifier
- `mlkem-family-public.pdf` / `mlkem-family-public.tex` — unified family arXiv-style report (public edition)
- `gcy-mlkem768-dt-replay.zip` — ML-KEM-768 replay (Python 3.11+ stdlib, 8 planted controls + E2E tamper)
- `gcy-mlkem768-c10c-cert.zip` — C10C lattice certificate (`C10CCERT v1`, C++17/GMP + Python 3, 11 planted controls)
- `gcy-mlkem1024-dt-replay.zip` — ML-KEM-1024 v1.1 replay (Python 3.11+ stdlib, 11 planted controls + E2E tamper)
- `gcy-mlkem512-dt-proof-v1.2.zip` — ML-KEM-512 `k = 2` proof bundle (`CC BY 4.0`, straddle-guarded C++17/GMP + Python 3.11+ stdlib, 4 numerical + 2 invalid-lattice C++ controls + `--skip-cpp` separation + E2E tamper; SHA-256 `a48ac1da04f6bf69af7fc858a18194c2e583eb47c78aec40ed3af3b8068d7446`)
- `verify_mlkem_family.py` — trust-root offline verifier (endpoint tree snapshot unchanged) checking Stage-0 hardcoded pins, `claims.json` parity, `FINDINGS-CLOSURE.md` computed counts/anchors, all four inner bundles, arithmetic/interval consistency (`<= 2^-138.0355` passes while `<= 2^-138.036` is rejected), `--skip-cpp` separation, `6` production-path controls, and `6` startup/shadow hardening controls
- `SHA256SUMS.txt` — deterministic 1-to-1 SHA-256 manifest for every file in this package

## Quick Start (Linux / WSL / macOS; clean interpreter with `-B -O -I -S`)

**Trust root & invocation boundary:** Obtain the archive SHA-256 digest from a trusted channel (the Zenodo record or sidecar on `gocheckyourself.org`) and verify the zip before unpacking, because `verify_mlkem_family.py` resides inside the archive and cannot authenticate itself. Run solely with `python3 -B -O -I -S verify_mlkem_family.py` on a clean interpreter: startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given together with `-I`. Running without `-I` or `-S` exits with status `3` (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify_mlkem_family.py on a clean interpreter`) naming the supported retry command. The verifier checks that the unpacked package tree (paths, directories, and file hashes) is identical before and after the run (an endpoint snapshot; it does not monitor transient writes during the run).

1. **Manifest, pinned inner archive integrity, static `claims.json` ledger parity, & startup hardening controls (`--no-exec`):**
   ```bash
   sha256sum -c SHA256SUMS.txt
   python3 -B -O -I -S verify_mlkem_family.py --no-exec
   ```

2. **Default shipped-certificate replay (all 4 bundles, `3`-orbit `512` spot check, pinned `C10D` `13ef8fc3...`, Stage `[5/5]`):**
   ```bash
   python3 -B -O -I -S verify_mlkem_family.py --run-all
   ```

3. **UBSan replay on shipped certificates (instruments shipped `C10C` & `512` without forcing `C10C` regeneration; add `--anc /path/to/anc` for V8 parity):**
   ```bash
   python3 -B -O -I -S verify_mlkem_family.py --run-all --cxx clang++ --ubsan --anc /path/to/anc
   ```

4. **Full ML-KEM-512 regeneration (full `3,328`-mode spectral audit + full `83,392`-orbit straddle-guarded `C10D` scan):**
   ```bash
   python3 -B -O -I -S verify_mlkem_family.py --run-all --full-spectral-512 --regenerate-512 --threads 12
   ```

5. **Reference Linux x86-64 `C10C` byte-identity regeneration (`Ubuntu 24.04` / `Debian 13`, expected SHA-256 `0ff8fc6b...7566`):**
   ```bash
   python3 -B -O -I -S verify_mlkem_family.py --run-all --regenerate-c10c --anc /path/to/anc
   ```

6. **Pre-import Stage-0 trust-root check only (`--stage0-only`):**
   ```bash
   python3 -B -O -I -S verify_mlkem_family.py --stage0-only
   ```

## Methodology Note

Drafts, verification code, and adversarial cross-checks were developed with an AI-agnostic, multi-provider workflow; no single model forms a judgment or receives authorship credit. Every result labelled COMPUTED rests solely on the standalone, offline, deterministic replay scripts and planted-fault checks accompanying this note.

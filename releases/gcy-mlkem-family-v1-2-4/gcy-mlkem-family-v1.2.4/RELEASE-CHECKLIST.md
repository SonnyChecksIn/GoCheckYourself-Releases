# Release Checklist (`gcy-mlkem-family-v1.2.4`, version 1.2.4)

All clean-room checks below run on fresh extractions of the four pinned inner archives (`gcy-mlkem768-dt-replay.zip`, `gcy-mlkem768-c10c-cert.zip`, `gcy-mlkem1024-dt-replay.zip` unmodified; `gcy-mlkem512-dt-proof-v1.2.zip` updated to `CC BY 4.0` with straddle guards, `--skip-cpp` separation, and clean nonzero C3 exits; all `6` `512` data files and numeric digests unchanged). Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. (Native `macOS ARM64` + V8 capsule + full `83,392`-orbit scan ran on `6 Dec 2026`, confirming bounds within the declared `ROM/CBD` experiment and finite certificates.)

## Toolchains Tested (`COMPUTED`)

- **WSL `Ubuntu-24.04` (`Ubuntu 24.04.5 LTS`, 6 Dec 2026 UTC):** Python `3.12.3` (stdlib only), `Ubuntu clang version 18.1.3 (1ubuntu1)`, `g++-13 (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`, `libgmp-dev 2:6.3.0+dfsg-2ubuntu6.1`.
- **WSL `Debian` (`Debian GNU/Linux 13 (trixie)`, 6 Dec 2026 UTC):** Python `3.13.5` (stdlib only), `g++ (Debian 14.2.0-19) 14.2.0`.
- **Native `macOS ARM64` (Aurélie Duriez & Christophe Tommasini review of `v1.2.3`, 6 Dec 2026):** Python `3.14.6`, `Apple Clang 21.0.0`, GMP `6.3.0`, `6` threads (`--anc` V8 capsule).

## Verification Matrix

| Check | Scope & Expected Result | Status (6 Dec 2026 UTC) |
|---|---|---|
| Public terms & `CC BY 4.0` scope (`THIRD-PARTY-NOTICES.md` & `gcy-mlkem512-dt-proof-v1.2.zip`) | Root and `512` inner archive consistently state `CC BY 4.0`; zero legacy private-scope conflict; 4 verbatim V8 MIT blocks preserved; all `6` `512` numeric data files unchanged (`SHA-256` pinned) | **PASS** (`v1.2.4`) |
| Outer manifest & inner zip pins (`sha256sum -c` & `verify_mlkem_family.py`) | 1-to-1 `SHA256SUMS.txt` parity (`14/14` inner + `21/21` `512`), zero symlinks/duplicates, all 4 pinned inner zip digests match, `ZERO_WRITE=1` | **PASS** (`v1.2.4` fresh unpack) |
| Stage `[5/5]` consistency checks, `--skip-cpp` separation, & C3 controlled exits | Exact `Fraction` check rejects `<= 2^-138.036` and accepts `<= 2^-138.0355` across `W^4`, `W^8` reconstruction, and sealed JSON `W^8` interval + mismatch controls; `512` `--skip-cpp` runs `4/4` numerical and skips `2/2` C++ controls (`--skip-cpp --regenerate` rejected); invalid C3 inputs return `rc=4` (no aborts) | **PASS** (`v1.2.4` fresh unpack) |
| Shipped-cert UBSan `--run-all --cxx clang++-18 --ubsan --anc` | Runs all 4 inner bundles using **shipped** `768` `C10C` cert (does NOT force `C10C` regeneration) + `512` UBSan + E2E (`3/3`) + production guards (`6/6`), `0` UBSan reports | **PASS** (`v1.2.4` fresh unpack) |
| Reference Linux x86-64 `C10C` regeneration (`--regenerate-c10c --cxx g++-13 --anc`) | Rebuilds `768` `C10C` cert byte-for-byte (`0ff8fc6b...7566`) on Linux x86-64 (`Ubuntu 24.04` / `Debian 13`) | **PASS** (`v1.2.4` fresh unpack) |
| `512` full `83,392`-orbit straddle-guarded `C10D` + `3,328`-mode spectral (`--full-spectral-512 --regenerate-512`) | Phase B `0` witnesses; all `83,392` orbits scanned; straddle guards `rp >= 0 && lp <= 0` verified; byte-identical `phase_c3_block0_ex.tsv` (`13ef8fc3...7d8`), `fallbacks=0` | **PASS** |
| Native `macOS ARM64` (`v1.2.3` review + V8 capsule, 6 Dec 2026) | V8 `768` (`17.92 s`), E2E (`14.66 s`), shipped `C10C` (`5.99 s`, UBSan `7.58 s`, `0` diagnostics); straddle-guarded Phase B (`1,737,374` exits) + `83,392`-orbit `C3` (`6,566,626,454` exits, `0` continuations, byte-identical `13ef8fc3...7d8`, `0` UBSan diagnostics); `C10C` ARM64 gen: `219` differing records / `412c0c3528607961786a1acaa5e71372627526510af4c5eb93223c8ce491df07` (`-ffp-contract=on`), `224` records / `e2a35ccc0d2ebd48bca24c883746e1bc7f8433bee112c6b21b326921e1ca16f0` (`-ffp-contract=off`), both passing all `2,667` orbits with witness `2,976,923` | **PASS** (`v1.2.3`; `v1.2.4` macOS replay **OPEN** locally pending host/follow-up) |

## Margins, Cutoff Evidence, & Burnside Orbit Counts (`COMPUTED`)

- **Chosen certified cutoffs at displayed precision (`138.941` fixed, `138.0355` adaptive):** Using $P = X + T_4$ from portable $W^4$ assembly (`c_max = 1 + (2^-lambda - P)/T_4`), adaptive `138.0355` allows **`~7.84%` additional `T_4` headroom** (`c_max = 1.078391`).
  - Fixed `138.941`: `0.000741614` bits | `+1.126699 T_4` | `2.126699x`
  - Fixed `138.94`: `0.001741614` bits | `+2.646870 T_4` | `3.646870x`
  - Fixed `138.93` (Stehlé cutoff): `0.011741614` bits | `+17.906673 T_4` | `18.906673x`
  - Adaptive `138.0355`: `0.000027539` bits | `+0.078391 T_4` | `1.078391x`
  - Adaptive `138.035`: `0.000527539` bits | `+1.501932 T_4` | `2.501932x`
  - Adaptive `138.03`: `0.005527539` bits | `+15.764504 T_4` | `16.764504x`
  - Adaptive `137.93` (Stehlé cutoff): `0.105527539` bits | `+311.646576 T_4` | `312.646576x`
- **Pair-coset sensitivity:** Setting antipodal `6,656` weight-64 words to uniform `delta^64` yields `~138.89754` (< `138.93`), confirming the coset split is needed; the sealed `T_3` / `P_pinned` calculation is preserved unchanged.
- **Directed cutoff margins:** `D = 2,140,356` (`33`-bit Phase B) has margin `~1.1139043e-6` bit (`D - 1` fails); `D = 2,942,489` (`46`-bit C1) has margin `~3.2177408e-6` bit (`D - 1` fails).
- **Burnside counts & finite `C10D` summary (`data/phase_c3_block0_ex.tsv` SHA-256 `13ef8fc3dc7eb536419ea36ab9b28f0a3f6907e1d8c8b70c942275f376e877d8`):** Odd-unit regular action `(Z/256Z)^x` (`128/d` cycles of size `d`; for `t=4`: `1` identity, `3` order-2, `4` order-4 elements) confirms `2,667` triple orbits (`341,376` triples) and `83,392` quadruple orbits (`10,668,000` quadruples). Phase B finds `0` nonzero vectors; full `C10D` finds `8,921` exception orbits, `max_unique_y = 232`, minimum lifted full-128 squared norm `18,639,071`, with signed block shifts preserving full norm and characteristic product.

## Specific `OPEN` Boundaries

1. **Model & formalization scope (`OPEN`):** Bounds hold in the declared `ROM/CBD` experiment (fixed-message and key-aware selector with independent fresh tape) rather than deterministic `SHAKE` instantiation or full IND-CCA reductions; Lean 4 formalization of these certificate chains remains `OPEN`.
2. **macOS ARM64 replay of `v1.2.4` wrapper (`OPEN`):** Aurélie Duriez and Christophe Tommasini independently reviewed `v1.2.3` on native macOS ARM64 (`6 Dec 2026`); direct execution of the updated `v1.2.4` wrapper on Apple Silicon hardware awaits follow-up if desired.

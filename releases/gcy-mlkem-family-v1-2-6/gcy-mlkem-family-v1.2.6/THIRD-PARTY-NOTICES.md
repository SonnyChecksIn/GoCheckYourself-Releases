# Third-Party Notices (`gcy-mlkem-family-v1.2.6`)

## 1. Duriez–Tommasini V8 Companion Archive (`arXiv:2609.09983v1`)

The ML-KEM-768 theorem, the underlying bivariate `(M, Q)` primitive, `C11B` partial-Fourier graph-coupling lemma, `C11C` affine transport framework, `C10B`/`C10C` CRT-stratum lattice argument, and the `C10C` orbit list across this family suite are due to **Aurélie Duriez** and **Christophe Tommasini**, *Dependency-Aware ROM/CBD Correctness Bounds for ML-KEM-768 at the Heuristic Failure Scale*, `arXiv:2609.09983v1` (V8). Our `gcy-mlkem768-c10c-cert.zip` bundle provides an independently written C++17/GMP and Python checker and compact `C10CCERT v1` certificate for their `C10C` lattice argument and orbit list.

Both `gcy-mlkem768-c10c-cert.zip` (`data/triple_orbit_representatives_v8.tsv`, SHA-256 `a50ce499882e669ea7c214f1e8dc6e45ac08bd0b20e3f5ca095e3c1370c1d471`) and `gcy-mlkem1024-dt-replay.zip` (`cited/*.json`) reuse artifacts copied byte-for-byte from the ancillary V8 companion archive distributed under the MIT License (`anc/LICENSE`). The V8 MIT License notice is verified identical to the method authors' copy (`LICENSE-MIT-V8.txt`, SHA-256 `6ea048ae6ef046430c09d9ad61ee43c255d0e7879fe574070c4c8ac1932ea022`) across the family root and all inner `THIRD-PARTY-NOTICES.md` files (`gcy-mlkem768-c10c-cert`, `gcy-mlkem1024-dt-replay`, `gcy-mlkem512-dt-proof-v1.2`), reproduced verbatim below:

```text
MIT License

Copyright (c) 2026 Aurélie Duriez and Christophe Tommasini

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the ML-KEM family package. Both `gcy-mlkem1024-dt-replay.zip` and `gcy-mlkem512-dt-proof-v1.2.zip` incorporate and adapt those verification designs (carried forward from prior release `v1.2.3`).

**Review scope boundary:** The independent prior `v1.2.3` review (`3` and `6 December 2026`, including native macOS ARM64 replays with the V8 capsule and full `83,392`-orbit scan) covers the declared `ROM/CBD` experiment and finite certificates across ML-KEM-512, ML-KEM-768, C10C, and ML-KEM-1024. All original material authored by Sonny across the family root and `gcy-mlkem512-dt-proof-v1.2.zip` is consistently licensed under **CC BY 4.0** (`LICENSE-CC-BY-4.0.txt`).

## 2. Prior Bounds & Priority Citations (`Zenodo 21458662`, `IACR ePrint 2026/3104`)

- **A. Qayyum and S. V. Bezzateev**, *Reproducibility artifact for dependency-preserving certified correctness bounds for ML-KEM*, version 1.0.0, Zenodo `21458662` (`2026`, cited in Stehlé Table 1), proved earlier fixed-message bounds of `2^-80.6` (ML-KEM-512), `2^-127.4` (ML-KEM-768), and `2^-157.2` (ML-KEM-1024).
- **Damien Stehlé**, *ML-KEM's failure probability is tiny, provably*, IACR ePrint `2026/3104` (received 28 November 2026, approved 1 December 2026), proved fixed-message (`2^-138.93`, `2^-164.86`, `2^-174.96`) and $\delta$-correctness (`2^-137.93`, `2^-163.86`, `2^-173.96`) bounds formally verified in Lean `4.36.0` + Mathlib, holding priority for `"the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"`.

## 3. System Libraries Linked at Build Time

The C++17 verification programs inside `gcy-mlkem768-c10c-cert.zip` and `gcy-mlkem512-dt-proof-v1.2.zip` link dynamically at build time against the system-installed GNU Multiple Precision Arithmetic Library (`GMP` / `gmpxx`, LGPL-3.0-or-later / GPL-2.0-or-later) and standard C++ threads (`-lgmpxx -lgmp -pthread`). No GMP source or binary artifacts are redistributed inside this archive.

## 4. License for Outer Package and Original Material

All original code, certificates, documentation, and manuscripts authored by Sonny in `gcy-mlkem-family-v1.2.6` are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-CC-BY-4.0.txt`).

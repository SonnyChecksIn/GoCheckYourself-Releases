# GCY Certified Zero-Float Audit: NIST FIPS 203 ML-KEM-512 & Falcon / Draft FIPS 206 FN-DSA-512 (v2)

Standalone zero-floating-point verification bundle (`gcy-nist-mlkem512-fndsa512-audit-v2`) covering:
1. Exact $(\mathbb{Z}/256\mathbb{Z})^\times$ Burnside orbit counts `(65, 2667, 83392)`, stabilizer decomposition `{1, 127}`, `{1, 129}`, `{1, 255}`, and `CBD_3` C10C norm floor `D_min = 2,140,356` (`log2(p_sq) = -65.396042`, `[COMPUTED]`).
2. Exact `1024`-product i.i.d.-model `ML-KEM-512` (`n=256, k=2, q=3329, eta1=3, eta2=2, du=10, dv=4`) union bound covering BOTH decoded message bits: bit 0 (`[833, 2496]`, `log2(p_0) = -147.13583701`, `log2(256 p_0) = -139.13583701`), bit 1 (`[832, 2496]`, `log2(p_1) = -146.94271632`, `log2(256 p_1) = -138.94271632`), uniform-bit average `log2(p_avg) = -147.03604766` and `log2(256 p_avg) = -139.03604766` (vs FIPS 203 published `2^-138.8`, `[CITED]`), plus exact `du=10` moments (`mean = 2/3329`, `E[X^2] = 3076/3329`, `Var = 10240000/11082241`) and pure-stdlib rational Chernoff (`< 2^-133` at worst-case threshold `832`).
3. Explicit `N=512, q=12289` (`dim=1024`) `FN-DSA-512` NTRU trapdoor witness satisfying `fG - gF = q mod (X^512 + 1)` AND Falcon Eq. (3.28) (`||b_0||^2 = 16,346 <= 16822.4121` and pure-integer orthogonal projection `||b_1^*||^2 <= 15,953.7891 <= 16822.4121`), plus exact integer Bareiss `det(BB^T) = 12289^32` on `N=16`.
4. Exact-rational Core-SVP optimization (`[COMPUTED]` under GSA + BDGL16 `0.292b`, Laarhoven 2016 `0.265b`, Chailloux–Loyer 2021 `0.257b`, heuristic floor `0.250b`) verified with zero floats across all four decimal columns (`ML-KEM-512` Key `b=406, m=486, d=999`, CT `b=414, m=479, d=992`; `FN-DSA-512` Key `b=483, m=508, d=1021`, SIS `b=415, d=1024`).
5. Zero-Mathlib Lean `4.34.1` theorems (`[PROVED]` in `lean/VerifyAll.lean`: involutions, `D_min` inequalities, Burnside totals, `N=16` NTRU identity, and Core-SVP decimal products) + `leanchecker` + `PlantedFault.lean` + `13/13` Python negative controls (`try/except/else` + baseline pass verification).

## One-Command Replay
```bash
bash scripts/verify_all.sh
```
Or direct pure-Python replay:
```bash
python3 -B -O -I scripts/verify_bundle.py --exact-stdlib --self-test --skip-lean
```
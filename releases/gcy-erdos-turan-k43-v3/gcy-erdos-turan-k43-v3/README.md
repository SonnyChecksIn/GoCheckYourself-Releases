# gcy-erdos-turan-k43-v3

Independent exact zero-float pure-integer re-certification of Razborov's (2010) $N=6$ flag-algebra threshold for Turán's $K_4^{(3)}$ hypergraph density problem:

$$\pi(K_4^{(3)}) \le \frac{842498608709}{1500000000000} = 0.561665739139\overline{3} < 0.561666.$$

Note on literature record: this independently re-certifies Razborov's classic $N=6$ threshold (`CITED`), below which R. Baber's 2011 PhD thesis proved $0.5615$ and Jeong–Park–Im–Lee–Yang (`arXiv:2609.27495`, Oct 2026) proved $\le 14993367693127837/2688000000000000 < 0.557789$ (`N=7`). Turán's conjecture $5/9$ remains `OPEN`.

## Verification Roles

- `[COMPUTED]` (pure-stdlib Python): Re-enumerates all `23` `N=5` and `964` `N=6` canonical models and `6` flag blocks, certifies integer $P_t M_t P_t^T$ strict Gershgorin dominance, checks worst-case model `737`, and rejects `11/11` negative controls.
- `[PROVED]` (Lean 4.34.1): `TuranK43Spec.lean` / `VerifyAll.lean` prove the Gershgorin quadratic helper lemma and check the rational bound `< 0.561666`, averaging denominators `{20, 180, 720}`, and a `2x2` sample matrix.
- `[CITED]`: Razborov's flag-algebra reduction theorem (2007, 2010), Baber (2011 thesis, $0.5615$), Baber–Talbot (2011, `DensityBounder`), Jeong–Park–Im–Lee–Yang (`arXiv:2609.27495`, $0.557789$).

## Quick Verification

In Linux / WSL from inside the unpacked bundle directory:

```bash
bash scripts/verify_all.sh
```

Or run the standalone pure-stdlib Python verifier directly (zero dependencies, zero floats):

```bash
python3 -B -O -I scripts/verify_bundle.py --check-manifest --self-test
```

## Contents

- `data/k43_cert.json`: Exact integer `964`-model $N=6$ flag-algebra certificate (`M_int`, `P_int`, exact flag counts).
- `scripts/verify_bundle.py`: Independent first-principles Python verifier + `11/11` negative controls.
- `scripts/verify_all.sh`: Zero-write read-only verification harness (checks `SHA256SUMS.txt`, runs verifier, runs Lean `4.34.1` when present).
- `lean/`: Zero-Mathlib Lean `4.34.1` soundness & rational bound proofs + `PlantedFault.lean`.
- `preprint/erdos-turan-k43.tex`, `preprint/erdos-turan-k43.pdf`: Preprint writeup.
- `REPORT.md`: Detailed technical audit report.

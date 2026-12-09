# gcy-zk-poseidon2-bounty-audit-v3

Exact finite-field algebraic & GRS subspace-trail audit of six upstream-pinned Poseidon2 ZK configurations (`Plonky3@0d803737b681` BabyBear/KoalaBear/Goldilocks, `HorizenLabs/poseidon2@055bde3f4782` BN254 `t=3`, and `AztecProtocol/aztec-packages@10ed5e21d887` Barretenberg BN254 `t=4`), plus a constructive colliding-diagonal counterexample (`BabyBear_t16_WEAK_COLLISION`).

## Verification Roles

- `[COMPUTED]` (pure-stdlib Python `scripts/verify_bundle.py`, zero floats): Checks Bézout S-box bijectivity, Cayley–Hamilton identities, exact Rabin irreducibility and product equality of `chi_factors_Fp`, square-freeness, GRS coprimality, full Krylov rank, pure-integer round-degree exponent brackets, full external MDS (`t=3` circulant, `t=4` HorizenLabs `M4`) or `4x4` block `MDSMat4 = circ(2,3,1,1)` (`Plonky3` `t=8, 12, 16`), weak colliding-diagonal eigenvector witness, and `12/12` negative controls.
- `[PROVED]` (Lean 4.34.1 `VerifyAll.lean`): Proves `mod_inv_implies_coprime` and checks all four S-box Bézout witnesses and all four scaled round-degree inequalities ($7^{21}\ge 2^{58}$, $3^{28}\ge 2^{44}$, $7^{30}\ge 2^{84}$, $5^{64}\ge 2^{148}$); `PlantedFault.lean` rejects BabyBear `d=3`.

## Quick Replay

```bash
bash scripts/verify_all.sh
```

Pure-stdlib standalone verification (zero `flint` or third-party packages, zero floats):

```bash
python3 -B -O -I scripts/verify_bundle.py --check-manifest --self-test
```

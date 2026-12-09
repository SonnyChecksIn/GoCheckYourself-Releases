# gcy-quantum-info-sdp-cert-v2

Exact zero-float integer congruence–Gershgorin re-certification of seven known Navascués–Pironio–Acín (NPA) hierarchy quantum Bell inequality bounds (`CHSH`, `Tilted-CHSH`, and `I_{3322}` levels `1+AB`, `2`, `2+AAB`, `3`). These are exact rational certificates confirming known bounds, not new bounds.

## Scope & Verification Roles

- `[COMPUTED]` (pure-stdlib Python, zero floats): Reconstructs all word equivalence classes, checks affine sum-of-squares identities and integer $P M P^T$ strict Gershgorin diagonal dominance for all 7 dual certificates, and rejects `10/10` planted faults.
- `[PROVED]` (Lean 4.34.1): `QuantumNpaSpec.lean` / `VerifyAll.lean` prove the integer Gershgorin helper inequality and check the rational bound comparisons and level ordering (`CHSH`, `Tilted-CHSH`, `I3322`), while `PlantedFault.lean` is rejected.
- `[CITED]`: Tsirelson (1980), Collins–Gisin (2004), NPA (2007/2008), Pál–Vértesi (*Phys. Rev. A* 82, 022116, 2010, for $I_{3322} \approx 0.2508753845$), Pironio–Navascués–Acín (2010), Acín–Massar–Pironio (2012).

## Quick Replay

```bash
bash scripts/verify_all.sh
```

Pure-stdlib standalone verification (zero external packages, zero floats):

```bash
python3 -B -O -I scripts/verify_bundle.py --check-manifest --self-test
```

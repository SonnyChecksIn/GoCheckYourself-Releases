# gcy-p89-ns-dss-liouville-418-v1.1.12

**An Explicit Liouville Threshold 209/50 for Type I Backward Discretely Self-Similar Navier–Stokes Profiles, Rotated or Reflected**

- **Version:** `1.1.12` (`release_state: DRAFT`, `publication_authorized: false`)
- **Version Note:** `v1.1.12: verification hardening.`

Every smooth, divergence-free, not identically zero Alpöge–Buckmaster profile (self-similar Navier–Stokes, periodic in self-similar time up to any isometry R in O(3), with stipulated uniform Type I velocity and derivative decay $|\nabla^j W(s,y)| \le C(1+|y|)^{-1-j}$ for $j=0,1,2$; `[AB]` Remark 1.2 regularity implication `CITED` without independent authentication here) satisfies sup (1+|y|)|W| > 209/50 = 4.18. Equivalently: a Type I backward discretely self-similar solution, rotated or reflected, with these derivative-decay hypotheses and envelope constant at most 4.18 is identically zero.
Setting: Bradshaw–Tsai Open Problem 5.1. Builds on `gcy-ns-type1-418-v1` (Theorem A, DOI `10.5281/zenodo.24593291`).

- **GCY contribution — Appendix A boundary-flux & limit-interchange repair (smooth DSS profiles `PROVED` / `CONDITIONAL`; general $H^2_\sigma$ origin `OPEN`):** Independently of the discretely self-similar extension, Appendix A in `MANUSCRIPT.md` repairs Theorem A's boundary-flux argument (`Section 3.4 Step 4`) **for smooth DSS profiles** via a uniform-in-$\ell$ channel-local bound and integrable majorant justifying the channel-sum / radial-limit interchange ($\rho \to 0^+$, $R_n \to \infty$); extending the $\rho \to 0^+$ uniform-flux origin step to general finite-energy $H^2_\sigma$ solutions remains `OPEN`.

Evidence: `PROVED` (paper proof, written here; unrefereed), conditional on Theorem A (`CONDITIONAL`); bookkeeping `COMPUTED` by the verifier.
`OPEN`: the Navier–Stokes Millennium problem; profiles with C_W > 4.18; the Alpöge–Buckmaster certificate (unreleased); extending Appendix A's $\rho \to 0^+$ origin step to general finite-energy $H^2_\sigma$ solutions.
Inherited Theorem A matrix-SOS boundary (`CONDITIONAL` / not locally re-certified here): Theorem A's Section 3.2 sphere/strain identities, the nine matrix-SOS blocks ($I_k - F_k' = Z_k^{\top} M_k Z_k \ge 0$), exact certificate/256-bit interval checks, and the Int-to-real lift of its Lean lemmas are inherited from `gcy-ns-type1-418-v1` (historical companion re-derivation reported in `MANUSCRIPT.md` Section 7; not formally machine-proved and not locally replayed here without `--theorem-a`).

## Verified Claim Ledger
<!-- GCY-SUMMARY:readme_summary:START -->
- [CLAIM:THMP-MAIN] (PROVED, CONDITIONAL): Every smooth, divergence-free, not identically zero backward discretely self-similar Navier-Stokes profile W (periodic in self-similar time S > 0 up to any isometry R in O(3), with stipulated Type I velocity and derivative decay |nabla^j W(s,y)| <= C(1 + |y|)^(-1-j) for j = 0, 1, 2; j = 1, 2 via [AB] Remark 1.2, CITED) satisfies sup_{s,y} (1 + |y|)|W(s,y)| > 209/50 = 4.18 (equivalently, under these j = 0, 1, 2 derivative-decay hypotheses, envelope constant at most 4.18 forces W === 0), conditional on Theorem A (gcy-ns-type1-418-v1).
- [CLAIM:THMP-CONDITIONAL-A] (CONDITIONAL): Theorem P inherits Theorem A of gcy-ns-type1-418-v1 (DOI 10.5281/zenodo.24593291); two inherited items (Section 3.2 sphere/strain identities and matrix reduction; Int-to-real lift of Lean lemmas) are not formally machine-proved.
- [CLAIM:THMP-THRESHOLD-INHERITED] (CITED): The threshold 209/50 = 4.18 is inherited directly from Theorem A (not raised by this work).
- [CLAIM:OPEN-WALL] (OPEN): Profiles with C_W > 4.18, the Navier-Stokes Millennium problem, and whether the unreleased Alpoge-Buckmaster certificate yields a profile remain OPEN.
- [CLAIM:BOOKKEEPING-COMPUTED] (COMPUTED): Bookkeeping, exact time-normalization arithmetic, recorded boundary power counting, and claim-to-evidence parity are COMPUTED by scripts/verify_bundle.py.
- [CLAIM:DECAY-CONSEQUENCES] (PROVED): Under the stated Type I velocity and derivative decay hypotheses |nabla^j W(s,y)| <= C(1 + |y|)^(-1-j) (j = 0, 1, 2; cited from [AB] Remark 1.2), Omega, grad Omega, Delta W lie in L^2(R^3) and W lies in L^6(R^3), not necessarily L^2(R^3).
- [CLAIM:EVOLUTION-FUNCTIONAL] (PROVED, CONDITIONAL): E_mod is C^1 with W^{1,infinity}_loc multiplier Omega_mod_tilde and satisfies Theorem A's Step 1 identity in self-similar time s.
- [CLAIM:PERIODICITY-FORCES-ZERO] (PROVED, CONDITIONAL): Abstract periodic exponential-decay lemma and O(3)-invariance of E_mod are PROVED; PDE application forcing E_mod === 0 and W === 0 for every S > 0 and R in O(3) is CONDITIONAL on Theorem A and Section 1-4 hypotheses.
- [CLAIM:APPENDIX-A-UNIFORM-FLUX] (PROVED, CONDITIONAL): Channel-local flux domination L|F_k(R)| <= C Phi_k(R) with sum_k Phi_k(R) = Phi(R) and absolute channel summability hold uniformly in l; rho -> 0+ origin repair PROVED for smooth DSS profiles (general H^2_sigma origin extension OPEN).
<!-- GCY-SUMMARY:readme_summary:END -->

## Verify
**Threat Model (`B13-R13`):** Trust root: obtain the archive SHA-256 digest from a trusted channel (Zenodo record or `.sha256` sidecar), because the root verifier cannot authenticate itself, plus a clean (`Python 3.12+`) interpreter invoked with `python3 -B -O -I -S scripts/verify_bundle.py`. Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are excluded when `-S` is given; omitting `-I` or `-S` exits `3` with `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_bundle.py on a clean interpreter`. In scope: a clean interpreter invoked with `-B -O -I -S` (the verifier retains defense-in-depth `-I -S -B` / `PYTHON*`-scrubbing re-exec and prints `INTERPRETER:` before Stage 0). Out of scope: plain `python3` or `-I` without `-S`, hostile `site-packages` or `.pth` files when `-S` is omitted, and a modified interpreter. Verification succeeds on exit `0` and the exact terminal receipt line `ALL_STAGES_PASSED`.

Check the archive SHA-256 against a trusted channel (Zenodo record or `.sha256` sidecar) before running (`EXPECTED_PINNED_DIGESTS` and `claims.json` verify internal bundle consistency once the outer archive digest is authenticated). Authentication is by content pins. The path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated. Sole authenticated verification entrypoint: `python3 -B -O -I -S scripts/verify_bundle.py`. Verification succeeds on exit status 0 paired with the exact final stdout receipt line `ALL_STAGES_PASSED`. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

    python3 -B -O -I -S scripts/verify_bundle.py
    python3 -B -O -I -S scripts/verify_bundle.py --theorem-a PATH/gcy-ns-type1-418-v1 --run-theorem-a

The second form authenticates the complete inherited Theorem A manifest (`SHA256SUMS.txt` and the 10 sealed file digests, failing closed before any execution) and replays Theorem A's **non-Lean** verification stages (`--exact-stdlib --skip-lean`); Lean is not invoked by this replay.

## Files
- `MANUSCRIPT.md`: statement, proof, Appendix A (uniform-in-l boundary bound for smooth DSS profiles; general $H^2_\sigma$ origin `OPEN`), review record.
- `FINDINGS-CLOSURE.md`: Batch 12B Q3, Stage 1A, & Batch 13 closure ledger (`P89-01`, `P89-R12-01`..`08`, `P89-R16-01`..`04`, `P89-R17-01`..`04`, `P89-R17-B12-5`, `B13-R1`..`B13-R13`, `P89-R18-01`..`03`).
- `claims.json`: structured claim-to-evidence manifest (`gcy-claims-v2.5`).
- `REVIEW-ALLOWLIST.md`: reviewed quantifier-word allowlist sign-off.
- `data/theorem_a_inputs.json`: the Theorem A constants used, with recorded source archive and certificate hashes.
- `data/theorem_a_flux_extract.json`: provenance-supported recorded extract of Theorem A's Section 3.4 operative flux formulas, weights, Chebyshev coefficients, and historical receipt references (`verify_bundle.py` stage 3 validates arithmetic over hardcoded `FLUX_TERMS` power counts).
- `scripts/gcy_claims.py`: pure-stdlib claim-to-evidence verification module (`v2.5`).
- `scripts/gcy_receipts.py`: pure-stdlib strict JSON, inventory, identifier, R2 mechanism disablement, and toolchain verification module (`v1.2`).
- `scripts/verify_bundle.py`: pure-stdlib, zero-assert, endpoint-snapshot verifier (sole authenticated entrypoint) with planted negative test controls and R2 mechanism disablement tests.
- `CITATION.cff`, `LICENSE-CC-BY-4.0.txt`, `SHA256SUMS.txt`.

Author: Sonny (https://gocheckyourself.org). License: CC-BY-4.0.

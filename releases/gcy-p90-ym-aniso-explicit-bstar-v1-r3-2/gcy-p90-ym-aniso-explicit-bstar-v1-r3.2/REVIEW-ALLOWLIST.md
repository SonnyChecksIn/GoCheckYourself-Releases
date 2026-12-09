# Reviewer Sign-Off Allowlist — gcy-p90-ym-aniso-explicit-bstar-v1-r3.2

This file documents all quantifier-word entries in `claims.json` (`non_claim_allowlist`) for `gcy-p90-ym-aniso-explicit-bstar-v1-r3.2` under `gcy-claims-v2.5`.

## Signed-Off Quantifier Entries

### Entry 1 (`README.md`)
- **File:** `README.md`
- **Reason:** Upstream Shen citation and explicit GCY contribution summary in README opening

```text
H. Shen (`arXiv:2611.39042v1`, CC0) established exponential decay of plaquette correlations in anisotropic lattice Yang–Mills models when the cross couplings are small; his theorems, exponential decay rates `m`, and chain structure are `CITED` here. Independently of Shen's original single-component lattice-animal estimate, GCY proved the exact box-link formula (`Prod(e_A + e_S + 1) - |V(A) - V(S)|`), the multilinear box-extent operator bound, the type-tree supersolution framework, the general-`n` extent lemma, and the staggered-3D hat-box and parity-sublattice bounds, certifying explicit robust coupling thresholds 5 to 10 orders of magnitude larger on the lattice (and giving an explicit rational threshold for Theorem 3' where Shen's text gives no numerical value):
```

### Entry 2 (`README.md`)
- **File:** `README.md`
- **Reason:** Title and version metadata

```text
**Explicit Coupling Constants in Shen's Anisotropic Lattice Yang–Mills Decay Theorems** (GCY Standard, version `1.1.12`)
```

### Entry 3 (`README.md`)
- **File:** `README.md`
- **Reason:** File inventory description of MANUSCRIPT.md

```text
- `verify.py`: sole authenticated root trust-root verifier (invoked with `-I -S` on a clean interpreter: `python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --quick`; exits `3` with `INCOMPATIBLE_ENVIRONMENT` if `-I` or `-S` is missing), retaining `B13-R12` `_trusted_start()` (`-I -S -B`, `PYTHON*`-free env, `GCY_TRUSTED_START` preset-guard exit `1`, `INTERPRETER:` line, `--stage0-only`) as defense in depth, strict canonical `SHA256SUMS.txt` grammar (`B13-R10.3`), hardcoded per-file SHA-256 pins, exact directory inventory (`PINNED_DIRS`), `st_nlink == 1` regular-file check, symlinked directory/file and non-regular object guards, and fail-closed Stage 0 integrity and recursive AST audit before any module import, delegating internally to `scripts/verify_bundle.py`.
- `MANUSCRIPT.md`: statements in Shen's notation, upstream correspondence, full proofs of the new ingredients (including explicit tail sufficiency `H_s <= 251^3` and signed-matrix vs positive-operator clarification), data, supersolution inventory, `OPEN` items, references.
- `claims.json`, `REVIEW-ALLOWLIST.md`: canonical `gcy-claims-v2.5` manifest and quantifier-allowlist sign-off binding every headline claim, status tag, directional bound, `approved_text_digests`, and data pointer.
- `FINDINGS-CLOSURE.md`: itemized closure ledger mapping every prior-round finding (`P90-01`..`P90-08`, `P90-R3`, `P90-R12-01`..`P90-R12-07`, `P90-R14-01`..`P90-R14-06`, `P90-R15-01`..`P90-R15-05`, `P90-R16-01`..`P90-R16-03`, `P90-R17-01`..`P90-R17-02`, `P90-R17-B12-5`, and `B13-R13` verification hardening in `r3.2`) and Batch 13 verifier controls (`B13-R1`..`B13-R13`).
- `data/`: exact rational certificates and supersolutions (Stage 2: `n = 3, 4`; Stage 3: `n = 3–6`; Stage 3B: Theorem 3′). All `5` large supersolution vectors (`stage3_super_n{3,4,5,6}.json`, `s3b_super_U3.json`) ship inside the archive and are summarized by SHA-256 and length in text-only referee kits.
- `scripts/verify_bundle.py`, `scripts/gcy_claims.py`, `scripts/gcy_receipts.py`: subordinate internal bundle verifier, standalone claim-verification library (`gcy-claims-v2.5`), and canonical receipt/kill-test library (`gcy-receipts-v1.2`), all refusing direct execution with exit 2 before any import or I/O (`B13-R10.1`). Wraps `verify_ym_aniso.py` (Stage 1), `verify_ym_aniso_stage2.py`, `verify_ym_aniso_stage3.py`, and `verify_s3b.py`, and adds strict manifest-grammar/symlink/fsshape guards, closed JSON schema checks, canonical claim/row parity, figure, planted-fault + R2 kill-test (`PB1`–`PB30`), and endpoint tree snapshot stages.
- `scripts/make_figure.py`, `figures/fig1-bounds.svg`: Figure 1, rebuilt and compared byte for byte by the verifier.
```

### Entry 4 (`README.md`)
- **File:** `README.md`
- **Reason:** Factual version note

```text
- **Version Note (`1.1.12`):** Verification hardening; mathematical results and certificate payloads unchanged. Prior full-replay records (without `--quick`): `63` of `63` checks in `786 s` on prior revision `r2.7` (archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) and historical `r2.5` record `62` of `62` checks in `820 s` (archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`).
```

### Entry 5 (`README.md`)
- **File:** `README.md`
- **Reason:** Author and license footer

```text
Author: Sonny (https://gocheckyourself.org). License: CC-BY-4.0.
```

### Entry 6 (`README.md`)
- **File:** `README.md`
- **Reason:** License filename version 4.0

```text
`CITATION.cff`, `LICENSE-CC-BY-4.0.txt`, `SHA256SUMS.txt`.
```

### Entry 7 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Background summary of Shen's cited setup (checked by parity_all)

```text
* Gauge group SU(N), N ≥ 2; Λ ⊂ Zⁿ is a box. A plaquette is P = (x, i, j), i < j; its vertex
set V(P) is the four points x + a e_i + b e_j, a, b ∈ {0, 1}. The *paired* orientations are (2a − 1, 2a),
1 ≤ a ≤ ⌊n/2⌋ (n = 3: only 12), with arbitrary couplings < ∞ in these orientations (per Shen's Section 2 / Theorem 2 orientation convention). All other orientations are *cross* orientations; T is the set of cross plaquettes.
The cross coupling is t = N²β. p and p′ are the two paired plaquettes of the correlation, separated by graph/box distance d(p, p′). R ⊂ T is a random marked
set (with P(S ⊆ R) ≤ q^{|S|} for q = 1 − e^{−4t}, from Shen's Bernoulli marking / Peierls bound). Two plaquettes of R ∪ {p, p′} are adjacent if they share a vertex; components are taken in this graph. For a
set A of plaquettes, B(A) is the smallest closed coordinate box containing V(A), and e(A) ∈ Z≥0ⁿ is its extent
vector, e_j(A) = max_j − min_j over V(A).

Shen's chain argument (proof of Theorem 1 / Lemma `count-A-chain`): if p and p′ are connected in the relevant sense, there is a simple path A_1, …, A_k of
components in the box-intersection graph with A_1 ∋ p and A_k ∋ p′; consecutive boxes meet; distinct components
are vertex-disjoint. With N = Σ|A_i|, a fixed sequence has probability ≤ q^{N−2}, q = 1 − e^{−4t} (since p, p′ are unmarked, at least N − 2 plaquettes lie in R), and
d(p, p′) ≤ 2N. Lemma `count-A-chain`: #chains of total size N from p is ≤ D_n^N, with
D_3 = 2(16·C(3,2))²(3³·C(3,2))² = 2·48²·81² = 30,233,088 (`CITED` for n = 3; `D_n = 2(16·C(n,2))²(3ⁿ·C(n,2))²` for `n = 4, 5, 6` is a `CONJECTURED` reconstruction matching Shen's quoted `b*(4) ≈ 2.87e−11`). Its proof uses only (a) compositions of N,
(b) a per-component rooted count, (c) an anchor count for the next component. Shen remarks that the bound is rough
and ignores disjointness and the requirement to reach p′. Proof of decay: q* = (2D_n)^{−1}, D_n q* = ½, the sum
over N ≥ max(2, ⌈d(p, p′)/2⌉) is geometric with ratio ½, b* = −¼ log(1 − q*), m = (log 2)/2.

Paired orientations for n ≥ 4 (checked against Shen's TeX source of arXiv:2611.39042v1 on 3 Dec 2026): Shen
takes, after permuting coordinates, the ⌊n/2⌋ pairs (2a − 1, 2a), 1 ≤ a ≤ ⌊n/2⌋, with arbitrary couplings in these
orientations; T is the set of plaquettes of all other orientations; for odd n the last direction is unpaired, and
its edges occur only in marked factors and observables. So n = 5 has paired orientations 12, 34 (direction 5
unpaired) and n = 6 has 12, 34, 56. This is the reading used by the verifier.

**1.2 Theorem 3 (staggered 3D; Shen arXiv:2611.39042v1, Theorem 3)
```

### Entry 8 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verification procedure summary

```text
## 9. Verification

**Threat model (`B13-R13`):** **In scope:** a clean Python 3 interpreter (`Python 3.9+`) invoked with `-B -O -I -S` (`python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --quick`), together with the archive SHA-256 digest obtained from a trusted channel (Zenodo record or sidecar on `gocheckyourself.org`), because the root verifier `verify.py` cannot authenticate itself. Startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (together with `-I`); plain `python3` or `-I` without `-S` is not protected and exits `3` (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`), which means wrong interpreter or flags and names the supported retry command. **Out of scope:** invocations omitting `-I` or `-S`, and a modified interpreter. Authentication is by content pins. The path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated. Run the sole supported commands `python3 -B -O -I -S verify.py` for full replay or `python3 -B -O -I -S verify.py --quick` for the fast structural/semantic/control gate (pure standard library, zero AST `assert`s across all `.py` files, about 13–30 minutes on one core for the full supersolution and certificate replay; subordinate scripts under `scripts/` refuse direct execution with exit 2 before any import or I/O per `B13-R10.1`). The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
At entry, trust root `verify.py` verifies `sys.flags.isolated == 1` and `sys.flags.no_site == 1` before any non-`sys`/`os` import (exiting `3` with `INCOMPATIBLE_ENVIRONMENT` if either flag is absent), retains `B13-R12` `_trusted_start()` (re-execing under `-I -S -B` preserving `-O` with a `PYTHON*`-free environment and `GCY_TRUSTED_START` preset-guard exit `1`, printing `INTERPRETER:` before Stage 0 and in the receipt preamble) as defense in depth, strips package directories and `''` from `sys.path` before any non-`sys`/`os` import (`B13-R11`), checks strict canonical `SHA256SUMS.txt` grammar (`B13-R10.3`: LF only, lowercase 64-hex, two ASCII spaces, sorted, no duplicates, no `*` or `./`), hardcoded per-file SHA-256 pins for every payload file, exact directory inventory (`PINNED_DIRS`), exact file inventory, single-link regular files (`st_nlink == 1`), absence of empty directories/bytecode artifacts, absence of symlinked directories/files or non-regular filesystem objects (`os.path.islink` and `os.lstat` downward across both directory and file entries), and recursive AST zero-assert before loading `scripts/verify_bundle.py` via `importlib.util.spec_from_file_location` (failing closed on any Stage 0 error, with zero `sys.path.insert`).
Stages: 0 integrity, strict manifest grammar, symlink/non-regular/fsshape/hardlink guards, pinned digests, closed JSON schemas, and recursive AST audit; 1 Stage 1 checks; 2 link formula, extents, rooted counts and the two Stage 2 certificates;
3 the four general-n certificates; 4 the Theorem 3′ certificate (including exact rational re-check of `C₃`) and every reading in Section 7.1; 5 canonical `claims.json` (`scripts/gcy_claims.py`, `gcy-claims-v2.5`) statement/status/directional-bound checks, exact labeled `(model, quantity)` bindings across `MANUSCRIPT.md`, `README.md`, and `CITATION.cff`, plus secondary numeric pool parity on fractions, scientific-notation numbers, decimals with `>= 2` fractional digits or integer part `>= 10`, and five-digit or larger integers (short section/lemma numbers and smaller integers are checked only where bound in `claims.json`); 6 figure rebuilt byte for byte;
7 bundle-level planted faults (`PB1`–`PB30`, including swapped model-quantity controls, real prohibited-bytecode manifest fixture `PB20`, isolated directory-symlink fixture `PB25`, B13-R9 filesystem-shape/hardlink fixture `PB26`, B13-R10.3 strict manifest-grammar fixture `PB27`, B13-R12 cache-independent `-I -S -B` external-sentinel shadow fixture `PB28`, B13-R13 environment-independent `-I -S -B` + `PYTHONPATH` (`sitecustomize.py`, `usercustomize.py`, `ast.py`, `json.py`, `hashlib.py`) sentinel control `PB29`, B13-R13 entry-flag exit-3 and preset-guard refusal control `PB30`, and R2 non-vacuity kill tests via `scripts/gcy_receipts.py`); 8 endpoint tree snapshot invariance check. Each wrapped stage verifier has its own planted faults (a 1–1
link allowed, an off-by-one in the link range, a dropped child slot, a lowered supersolution, ρ lowered by 5%, a
too-strong extent lemma, a wrong Δ_B, a wrong hat-box enlargement, a wrong markable class, tampered `C₃`). Each must be caught. In a full run (`python3 -B -O -I -S verify.py`), `verify.py` (delegating internally to `scripts/verify_bundle.py`) executes all wrapper checks across Stages 0–8 in pure Python 3 stdlib exact arithmetic, returning exit code 0 AND `VERIFY_BUNDLE: ALL 67 WRAPPER CHECKS PASS, ALL PLANTED FAULTS CAUGHT` only when all checks pass, all planted faults are caught, `figures/fig1-bounds.svg` matches byte for byte, and the endpoint tree snapshot (directories and file hashes) is identical before and after the run. The quick receipt (`--quick`: `VERIFY_BUNDLE: QUICK GATE PASSED (57 checks; structural/control receipt ONLY -- Stages 1-4 combinatorial replay skipped; ...)`) is strictly a structural/semantic/control gate and is kept separate from the full mathematical replay; prior full-replay records (without `--quick`) are `63` of `63` checks in `786 s` on prior revision `r2.7` (archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) and, historically, `62` of `62` checks in `820 s` on `r2.5` (archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`).

---


```

### Entry 9 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Bibliography reference list

```text
## 11. References

1. H. Shen, *Anisotropic lattice Yang–Mills: mass gap at semi-strong couplings*, arXiv:2611.39042 (v1,
   28 Nov 2026), CC0. The theorems and chain arguments used here are his.
2. H. Shen, R. Zhu, X. Zhu, *A stochastic analysis approach to lattice Yang–Mills at strong coupling*,
   Comm. Math. Phys. 400 (2023) 805–851, doi:10.1007/s00220-022-04609-1.
3. S. Chatterjee, *Rigorous solution of strongly coupled SO(N) lattice gauge theory in the large N limit*,
   Comm. Math. Phys. 366 (2019), doi:10.1007/s00220-019-03353-3.
4. K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Physics 110 (1978) 440–471,
   doi:10.1016/0003-4916(78)90039-8.
5. D. A. Klarner, *Cell growth problems*, Canad. J. Math. 19 (1967) 851–863, doi:10.4153/CJM-1967-080-4.
6. D. H. Redelmeier, *Counting polyominoes: yet another attack*, Discrete Math. 36 (1981) 191–203
   (enumeration method used by the verifier).
7. J. Glimm, A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer (1987); E. Seiler,
   *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in
   Phys. 159, Springer (1982) (constructive cluster-expansion foundations).
8. T. Balaban, *Propagators and renormalization transformations for lattice gauge theories I–II*, Comm. Math. Phys.
   95 (1984) 17–40 and 96 (1984) 223–250; P. Federbush, *A phase cell approach to Yang–Mills theory*, Comm. Math.
   Phys. 107 (1986) 319–329 (weak-coupling multiscale renormalization-group program, contrasted with the semi-strong
   lattice regime treated here).

```

### Entry 10 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Shapes with |S| ≤ U are enumerated exactly with their
extents and Dl(S). For U < u ≤ L₂ the number of shapes is ≤ Σ_{o cross} min(t_{(0,o)}(u), Y_o γ^u)/u
(Lemmas 4.3, 4.4), and each monomial is bounded by its maximum from Section 3. For u > L₂: sh(u) ≤ Y_c γ^u/(L₂ + 1)
with Y_c = Σ_o Y_o, the monomial is ≤ ((2u + n)/n)^{2n}, and with θ = (γ/ρ)·((2L₂ + 4 + n)/(2L₂ + 2 + n))^{2n} < 1,

  Σ_{u > L₂} sh(u) ρ^{−u} m_IJ ≤ Y_c (γ/ρ)^{L₂+1} ((2L₂ + 2 + n)/n)^{2n} / ((L₂ + 1)(1 − θ)),

because the ratio of consecutive terms of the single-monomial bound is non-increasing in u. P_J uses exact
extents up to size SP (maximised over the paired orientation of p′) and then e_j ≤ s (Lemma 3.1) with counts
τ(s) ≤ Y_p γ^s, Y_p = max_o Y_o; its tail ratio is
(γ/ρ)((s + 2)/(s + 1))^{|J|}, non-increasing. In C, the term Σ_{s > L₂} Y_p γ^s ρ^{−s} hb(s) with
hb(s) = 1 + Σ_J h_J (s + 1)^{|J|} is bounded with the ratio bound hb(s + 1)/hb(s) ≤ ((s + 2)/(s + 1))^n ≤
((L₂ + 3)/(L₂ + 2))^n for s ≥ L₂ + 1, which holds term by term. The n = 3, 4 code of Stage 2 (Theorem 1′ and the 4D cross-check) uses the group-wise
AM–GM bounds ((u + 2)/2)⁴(u + 1)² (n = 3) and ((u + 2)/2)⁸ (n = 4) in place of ((2u + n)/n)^{2n}; both are valid by
Lemma 3.1. (An earlier version used hb(L₂ + 2)/hb(L₂ + 1),
which would require an unproved monotonicity in s; the term-by-term bound ((L₂ + 3)/(L₂ + 2))^n avoids that assumption.) All entries are upper bounds, so checking
(★) on them is sufficient.

---


```

### Entry 11 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Background summary of Shen's cited setup (checked by parity_all)

```text
* At the plaquette with minimal vertex (i, j, k): β_12 = β_A; β_13 = β_B if i is
even and β_b if i is odd; β_23 = β_C if j + k is even and β_c if j + k is odd. Theorem 3: there are absolute
constants δ, C, m > 0 such that for N ≥ 2, any β_A, β_B, β_C < ∞ and N² max{β_b, β_c} ≤ δ,
|Cov(W_p, W_p′)| ≤ C N² e^{−m d(p, p′)}. In the proof, only the b- and c-plaquettes are marked
(the *markable* set M), with P(S ⊆ R) ≤ q^{|S|}, q = 1 − exp(−4N² max{β_b, β_c}). For each s ∈ R ∪ {p, p′},
B_s is the closed coordinate box of s enlarged by one lattice unit on each side. Plaquettes whose boxes B_s meet
are joined; this gives components J. B(J) is the hull of the B_s, and \hat B(J) is B(J) enlarged by one further
unit. Components whose \hat B(J) meet are connected; the covariance of w_p = N^{−1}W_p is at most 2P(p ↔ p′).
Shen then writes: the B_s have bounded intersection degree; a component of l plaquettes has enlarged box of
side lengths at most 3l + 2 ≤ 5l; a simple chain with n plaquettes spans distance at most 15n; consecutive
components of sizes l, l′ have anchors within 5(l + l′) in ℓ∞; "the same count now gives at most D^n chains from p
for an absolute constant D"; all but at most two plaquettes of a chain are marked; choose δ with
1 − e^{−4δ} ≤ (2D)^{−1}. D is not given.

What is replaced below: the count (a)–(c) in all three proofs, by one joint count. Everything else is Shen's.

**1.3 Upstream Correspondence (`arXiv:2611.39042v1` `CITED` vs GCY Bounds):**

| Upstream target in Shen (`arXiv:2611.39042v1`, `CITED`) | Upstream parameters / assumptions | GCY replacement & status |
|---|---|---|
| Theorem 1 (`n = 3`) & Lemma `count-A-chain` | Paired `12`; cross `13, 23`; $q = 1 - e^{-4t}$; $m = (\log 2)/2$; $D_3 = 30{,}233{,}088$ (`CITED`) | Theorem 1′: robust chains replace (a)–(c) with exact link count (Lem. 2.1), operator inequality (Lem. 5.1), depth-3 supersolution (`ρ = 52`, `b*(3) ≥ 1/416` headline; general-`n` 3D certificate gives `25/10382` at `ρ = 5191/100`); Shen's `m`, `q`, chain structure unchanged |
| Theorem 2 (`n ≥ 4`) | Paired `(2a−1, 2a)` ($1 \le a \le \lfloor n/2 \rfloor$); cross `T`; $m = (\log 2)/2$; `D_4`–`D_6` (`CONJECTURED` recon.) | Theorem 2′ (`n = 4, 5, 6`): paired convention checked against CC0 TeX source; general-`n` extent lemma (Lem. 3.1) + type-tree supersolutions (`ρ = 3557/20, 50509/100, 25578/25`) |
| Theorem 3 (staggered 3D) | `β_A, β_B, β_C < ∞`; markable `b, c`; $B_s$ (+1), $\hat B(J)$ (+2), $15n$ $\ell_1$-distance, $m = (\log 2)/15$, unspecified $D$ | Theorem 3′: parity sublattice `L` (index 4, §7.2), hat-box link formula with `Dl = 48` (§7.3), `B`-extent lemma (§7.4), exact staggered `C_3` with global tail sufficiency `H_s ≤ 251^3` (§7.5); explicit `δ ≥ 1/11440` (`ρ = 1430`) vs conservative readings of §7.1 |

---


```

### Entry 12 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
* The B-meet graph on M is
invariant under L (not under all of Z³), so types are taken up to L-translation, at depth 2 (children avoid
N[parent], Lemma 4.1). COMPUTED: 2992 types (verified) and markable degree 250 (verified); the rebuilt tree has at most 203 child slots (not explicitly asserted by verify_s3b.py). A shape S₀
with lex-minimal element P_r has all other elements lex-larger, so its BFS tree from P_r uses only lex-larger root
slots; the root slots of P_r are restricted accordingly, and no division by u is needed. Sets through p or p′ use
12 roots (3 orientations × 4 L-cosets). Exact series to u = 16, and t(u) ≤ Y·403^u beyond (Lemma 4.3, checked in
integer arithmetic with upward rounding).

Lemma 5.1 then holds verbatim with Lemma 7.3 in place of Lemma 2.1, i.e. with the multilinear bound
K(e, f) = ((e_x + f_x + 10)/2)(((e_y + f_y + 9)(e_z + f_z + 9) + 1)/2) − Dl expanded in e: as in Lemma 5.1, the underlying hat-box count operator on nonempty `J` is positive (non-negative pointwise on extents of nonempty sets), while the expanded monomial coefficient matrix carries `−Dl` only in the `I = ∅` row (`M_{I K} ≥ 0` for `I ≠ ∅`). Shapes are exact for u ≤ 3
(4, 480 and 82356 of them over the 4 representatives); for 3 < u ≤ 80 the tree counts and the worst-case extents
of 7.4 are used; beyond, a geometric tail with the bound (3u + 8)⁶ on the monomials. The coefficientwise
inequalities hold in exact rationals at ρ = 1430.

**Staggered analogue of Lemma 5.2 (initial-component bound `C₃`, PROVED + COMPUTED)
```

### Entry 13 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
* Let `A` be a `B`-connected set of size `s` with `A ∋ p, p′` and `A ∖ {p, p′} ⊂ M`. Unlike ordinary Lemma 5.2 (`e_j ≤ s`), Section 7.4 gives `e_j(A) ≤ 3s − 2`. Take a BFS tree of `A` from `p` in the `B`-meet graph on `M ∪ {p, p′}` and cut the subtree hanging at `p′`, splitting `A = A_1 ∪ A_2` into `B`-connected sets `A_1 ∋ p` (`A_1 ∖ {p} ⊂ M`, size `s_1 ≥ 1`) and `A_2 ∋ p′` (`A_2 ∖ {p′} ⊂ M`, size `s_2 ≥ 1`, `s_1 + s_2 = s`). Since `s_1, s_2 ≥ 1`, `s_1 + s_2 ≤ 2 s_1 s_2`, so `e_j(A) ≤ 3s − 2 < 6 s_1 s_2`, and for every `J ⊂ {1, 2, 3}`, `Π_{j∈J} e_j(A) ≤ 216 s_1³ s_2³ ≤ 216 s_1⁴ s_2³` (keeping an extra `s_1` factor as a harmless upper bound). Setting `H_s := Σ_J h_J`, `A_4 := Σ_{u≥1} T_a(u) u⁴ ρ^{−u}`, and `A_3 := Σ_{u≥1} T_a(u) u³ ρ^{−u}`, the both-root contribution obeys `K_{1,\mathrm{stag}} ≤ 216 H_s A_4 A_3`. The single-root contribution (`p′ ∉ A_1`) obeys `C_{1,\mathrm{stag}} ≤ Σ_{u≥1} T_a(u) ρ^{−u} Σ_J h_J max_{f ∈ fp(u)} Π_{j∈J} f_j`. **Tail proof (`H_s ≤ 251^3`):** for every integer `u ≥ L₂ + 1 = 81`, `(3u + 8)/(3u − 2) > 1` and `3u + 8 ≥ 3(81) + 8 = 251`, so `(3u + 8)⁶ / (3u − 2)³ = ((3u + 8)/(3u − 2))³ (3u + 8)³ > 251³ = 15,813,251`; because `s3b_cert_U3.json` satisfies `H_s ≈ 1551.340287 ≤ 251^3` (`COMPUTED` in exact rationals, checked in `verify_s3b.py` Stage C4 and `verify_bundle.py`), `H_s (3u − 2)³ ≤ 251³ (3u − 2)³ < (3u + 8)⁶` holds uniformly for every `u ≥ 81`, and `u⁴ < (3u + 8)⁴ ≤ (3u + 8)⁶` holds for every `u ≥ 1`. Likewise `(3(u + 1) + 8)/(3u + 8)` decreases with `u`, so `θ = (γ/ρ)((3L₂ + 14)/(3L₂ + 11))⁶ < 1` bounds every ratio for `u ≥ L₂ + 1`. Hence every tail is bounded by `Y_a (γ/ρ)^{L₂+1} (3L₂ + 11)⁶ / (1 − θ)` with `γ = 403 < ρ = 1430` (`θ < 1`), so `C₃ := C_{1,\mathrm{stag}} + K_{1,\mathrm{stag}}` is finite and equals `C ≈ 9.010666` (`COMPUTED` in exact rationals from `data/s3b_cert_U3.json` and re-verified by `scripts/verify_s3b.py`).

```

### Entry 14 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Section 6 chain substitution derivation before Theorem 1' (checked by parity_all)

```text
## 6. Slotting into Shen's proof: Theorems 1′ and 2′ (PROVED given the CITED structure and the COMPUTED certificates)

Shen's proof (CITED) bounds the correlation for distinct plaquettes `p ≠ p′` (`d(p, p′) ≥ 1`) by a constant times Σ_{N ≥ N₀} #chains(N)·q^{N−2},
with `N₀ = max(2, ⌈d(p, p′)/2⌉)` (any chain connecting distinct `p, p′` has size `N = Σ|A_i| ≥ 2`, ensuring `N − 2 ≥ 0`; coincident `p = p′` is handled separately by the trivial bound `|Cov(W_p, W_p)| ≤ 2N²`, absorbed into the prefactor), and then uses #chains(N) ≤ D_n^N and D_n q* = ½. Replace D_n by ρ, with the prefactor C_init of
Corollary 5.3, and put q* = 1/(2ρ). For q ≤ q*:

  Σ_{N≥N₀} C_init ρ^N q^{N−2} = C_init ρ² Σ_{N≥N₀} (ρq)^{N−2} ≤ C_init ρ² Σ_{N≥N₀} 2^{−(N−2)} = 8 C_init ρ² · 2^{−N₀}.

So the decay rate is m = (log 2)/2 in d(p, p′), as in Shen; in the decay bound itself, only the prefactors change alongside the enlarged coupling thresholds. Since
q = 1 − e^{−4t} ≤ q* iff t ≤ −¼ log(1 − q*), and −¼ log(1 − q*) > q*/4 = 1/(8ρ) for all q* ∈ (0, 1), the exact admissible threshold `−¼ log(1 − 1/(2ρ))` strictly exceeds the rational lower bound `1/(8ρ)` (used for rational convenience) on every certified model.

```

### Entry 15 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 G_0 = 1 ≤ h_∅ ≤ h(e(A)), since row I = ∅ of (★) gives h_∅ ≥ 1 and all terms of h are ≥ 0. Assume
G_m(A′) ≤ h(e(A′)) for all A′. A continuation of A of length ≤ m + 1 is empty, or starts with B_1 ⊂ T, or with
B_1 ∋ p′. If B_1 ⊂ T, then B_1 = S + τ for a unique shape S, the number of admissible τ is
≤ Π_j (e_j(A) + e_j(S) + 1) − Dl(S) by Lemma 2.1 and Corollary 2.2, and e(B_1) = e(S). The sets B_1 ∋ p′ number
at most the connected sets through p′, with no position constraint used. Hence

  G_{m+1}(A) ≤ 1 + Σ_S ρ^{−|S|} [Π_j (e_j(A) + e_j(S) + 1) − Dl(S)] h(e(S)) + Σ_{B∋p′} ρ^{−|B|} h(e(B)).

Expand Π_j (e_j(A) + e_j(S) + 1) = Σ_I Π_{j∈I} e_j(A) · Π_{j∉I} (e_j(S) + 1) and h(e(S)) = Σ_J h_J Π_{j∈J} e_j(S).
The right side becomes Σ_I Π_{j∈I} e_j(A) · (left side of (★) for I), which is ≤ Σ_I h_I Π_{j∈I} e_j(A) = h(e(A))
because e_j(A) ≥ 0. (Positivity of the count operator vs signed monomial coefficient matrix: for every nonempty finite set `A`, Lemma 2.1 and Corollary 2.2 guarantee that the full translate-count bracket `∏_j (e_j(A) + e_j(S) + 1) − Dl(S) ≥ 0` is pointwise non-negative, so the underlying multilinear continuation operator on `h ≥ 0` is a **positive operator** and replacing the translate counts by upper bounds is monotone. When that polynomial in `e(A)` is expanded into the basis `{∏_{j ∈ I} e_j(A)}_{I ⊂ {1..n}}`, only the constant row `I = ∅` carries the subtraction `−Dl(S)` and can therefore have negative matrix entries `M_{∅ J}` for small shapes `S`, while `M_{I J} ≥ 0` for all `I ≠ ∅`. Because `∏_{j ∈ ∅} e_j(A) = 1 ≥ 0` and `(★)` bounds each fixed row `I` from above with `h_J > 0`, the signed entries in row `∅` of the coefficient matrix `M` preserve the pointwise operator inequality.) Let m → ∞. ∎

**Lemma 5.2 (the k = 1 case and the initial component)
```

### Entry 16 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 Order A as P_1, …, P_u so that each P_k (k ≥ 2) shares a vertex w with some earlier P_i (possible since A
is connected). If j is not a direction of P_k, every vertex of P_k has j-th coordinate w_j, which lies in the
current range, so e_j does not change. If j is a direction of P_k, the j-th coordinates of P_k are two consecutive
integers, one of them w_j, so the range grows by at most 1. P_1 has e_j = 1 in its two directions and 0 otherwise.
By induction e_j(A) ≤ c_j(A). Each plaquette has exactly two directions, so Σ_j c_j = 2u. A cross plaquette never
has both directions in one group (that would make it a paired orientation), so it adds at most 1 to Σ_{j∈g} c_j.
The last claim follows from e_j ≤ c_j ≤ u. ∎
For sets containing p (a paired plaquette) a group sum can reach u + 1, so the group cap is applied only to
T-sets; sets through p or p′ are bounded by e_j ≤ u alone (exact extents are used up to size SP).

For n = 3 the groups are {1, 2} and {3}, and Lemma 3.1 gives Σ_{1,2} e_j ≤ u and e_3 ≤ u on T-sets.

**Maxima (used by the certificate)
```

### Entry 17 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* A robust chain from p is a sequence A_1, …, A_k (k ≥ 1) of vertex-connected sets with `A_1 ∋ p`,
`A_1 ⊆ T ∪ {p, p′}` (if `p′ ∈ A_1`, require `k = 1`), `A_i ∖ {p′} ⊂ T` for `i ≥ 2`, and consecutive sets vertex-disjoint with meeting boxes. Its size is N = Σ_i |A_i|.
Every Shen chain is a robust chain: in Shen's chain, every component `A_i` of `R ∪ {p, p′}` lies in `T ∪ {p, p′}` (since `R ⊂ T`), components are pairwise disjoint (so `p′ ∈ A_1` forces `k = 1` since `A_k ∋ p′`), and for `i ≥ 2` `A_i` is disjoint from `A_1 ∋ p` so `A_i ∖ {p′} ⊂ T`. Robust chains need not end at p′ (when `k ≥ 2`) and need not be pairwise disjoint; we drop both facts, as
Shen's count does.

Let h(e) = Σ_{J⊂{1..n}} h_J Π_{j∈J} e_j with h_J > 0, and ρ > γ. For a set A, let G(A) be the sum of ρ^{−Σ|B_i|}
over all continuations (B_1, …, B_m), m ≥ 0, such that (A, B_1, …, B_m) satisfies the link conditions and
B_i ∖ {p′} ⊂ T; the empty continuation contributes 1. Let G_m be the same sum over continuations of length ≤ m,
so G_m ↑ G.

**Lemma 5.1 (operator inequality)
```

### Entry 18 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
 \hat B(J) has side lengths e_c + 4, and \hat B(S₀ + t) = \hat B(S₀) + t has side lengths f_c + 4. As in
Lemma 2.1, the t ∈ Z³ for which they meet form a box Q with m_c = e_c + f_c + 9 consecutive integers in coordinate c.
Among m_x consecutive integers at most ⌈m_x/2⌉ ≤ (m_x + 1)/2 are even. In the m_y × m_z rectangle, the points with
t_y + t_z even are one colour class of a chessboard colouring, so there are at most ⌈m_y m_z/2⌉ ≤ (m_y m_z + 1)/2.
So |L ∩ Q| is at most the product. Distinct components are distinct B-components, so no s ∈ J and s′ ∈ S₀ + t
have meeting boxes. Fix one s ∈ J. The set F = {t ∈ L : B_s ∩ B_{P_r + t} ≠ ∅} consists of forbidden t, and
F ⊂ Q because B_s ⊂ \hat B(J) and B_{P_r+t} ⊂ \hat B(S₀ + t). |F| depends only on the orientation of s, the
L-coset of its minimal vertex, and r; its minimum over all these cases is Dl = 48 (COMPUTED by brute force, G2). ∎

**7.4 Extents (PROVED; verifier G5 on every shape with u ≤ 3)
```

### Entry 19 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
* Let L = {t ∈ Z³ : t_x even, t_y + t_z even}. The map
t ↦ (t_x mod 2, (t_y + t_z) mod 2) is a surjective homomorphism onto (Z/2)² with kernel L, so L has index 4.
Translation by t ∈ L preserves the parity of i and of j + k, so it maps b-plaquettes to b-plaquettes and
c-plaquettes to c-plaquettes. The b-plaquettes (orientation 13, i odd) fall into 2 L-orbits (by the parity of
j + k), and the c-plaquettes (orientation 23, j + k odd) into 2 L-orbits (by the parity of i). Fix representatives
P_0, …, P_3. Order plaquettes lexicographically by (minimal vertex, orientation index); translations preserve this
order. Every finite non-empty S ⊂ M can be written uniquely as S = S₀ + t with t ∈ L and the lex-minimal element of
S₀ equal to some P_r: take the lex-minimal P of S, write P = P_r + t with the unique r and t ∈ L, and S₀ = S − t.

**7.3 Hat-box link count (PROVED; verifier G2, G3)
```

### Entry 20 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
 In coordinate c let s occupy [a, a + f_s] ⊂ [lo, hi] (the current hull) and s′ occupy [b, b + f′]. The
enlarged intervals meet iff b ≤ a + f_s + 2 and a ≤ b + f′ + 2. Growth above: b + f′ − hi ≤ f′ + 2; growth below:
lo − b ≤ a − b ≤ f′ + 2. Growth on both sides needs b < lo and b + f′ > hi, so the total growth is then
f′ − (hi − lo) ≤ f′. ∎
Markable plaquettes have f′_z = 1 and f′_x + f′_y = 1. Hence a B-connected markable set of size u has f_c ≤ 3u − 2
and f_x + f_y ≤ 5u − 4. A B-connected set of size u that contains p, p′ or both (any orientation) and otherwise
markable plaquettes has f_c ≤ 3u − 2 and f_x + f_y ≤ 5u − 2 (start ≤ 2, the second of p, p′ adds ≤ 6, each
markable plaquette adds ≤ 5).

**7.5 Rooted counts and certificate (PROVED given the certificate check; COMPUTED)
```

### Entry 21 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 Let Φ be the map y ↦ (x₀ Π_{c∈slots(τ)} (1 + y_c))_τ on non-negative vectors; it is monotone, so
Φᵏ(0) ≤ y for all k by induction. Let Ψ be the same map on power series in x (x₀ replaced by x). Ψᵏ(0) has
non-negative coefficients and agrees with t_τ in all degrees ≤ k (induction on k: a node's subtrees of size ≤ k
only use children's subtrees of size ≤ k − 1). Evaluating at x₀: Σ_{u≤k} t_τ(u) x₀^u ≤ Ψᵏ(0)(x₀) = Φᵏ(0)_τ ≤ y_τ.
Let k → ∞, apply the same bound at the root, and keep the single term of degree u. ∎

COMPUTED: rational supersolutions at x₀ = 1/γ with γ = 59/2 (n = 3), 81 (n = 4), 739/4 (n = 5), 595/2 (n = 6),
checked exactly by the verifier in integer arithmetic.

**Lemma 4.4 (shapes)
```

### Entry 22 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* The *type* of a non-root node v is (par(par(v)), par(v), v) up to translation (depth 3; a pair at
depth 1), or (par(v), v) up to translation (depth 2, which uses only N[par(v)] and is weaker but valid). Its slot
list is the ordered set `(N(v) ∩ T) ∖ (N[par(v)] ∪ N[par(par(v))])` (depth 3) or `(N(v) ∩ T) ∖ N[par(v)]` (depth 2),
restricted to cross plaquettes `T` (or markable plaquettes `M` in the staggered model of Section 7.5), translated
along with the type. The root r has slot list N(r) ∩ T (or N(r) ∩ M in Section 7.5). Since H restricted to T is translation invariant, the
slot list depends only on the type, and the child placed in a slot has the shifted type.

**Lemma 4.2 (injection)
```

### Entry 23 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* For I, J ⊂ {1..n} the monomial m_IJ(e) = Π_{j∉I}(e_j + 1)·Π_{j∈J} e_j is
non-decreasing in every e_j ≥ 0. So, over T-sets of size u, m_IJ(e(A)) ≤ max{m_IJ(c) : c ∈ Z≥0ⁿ, Σ_j c_j ≤ 2u,
Σ_{j∈g} c_j ≤ u for all g}. Because m_IJ(c) factors across the coordinate groups {2a − 1, 2a} and {n}, the maximum over integer group budgets summing to at most 2u is computed exactly by a max-plus convolution DP over the groups (cross-checked against brute force on a profile sample for u ≤ 4 or 5 in Stage 3 G2). For the far tail: m_IJ(e) ≤ Π_j (e_j + 1)² ≤
((Σ_j(e_j + 1))/n)^{2n} ≤ ((2u + n)/n)^{2n} by AM–GM.

---


```

### Entry 24 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 B(S + τ) = B(S) + τ. Write the j-th side of B(A) as [α_j, α_j + e_j(A)] and of B(S) as
[σ_j, σ_j + e_j(S)]. The integer intervals [α, α + e] and [τ + σ, τ + σ + f] meet iff α − σ − f ≤ τ ≤ α − σ + e,
which holds for exactly e + f + 1 integers τ. Boxes meet iff every side meets, so the set 𝒯 of τ with meeting boxes
has Π_j (e_j(A) + e_j(S) + 1) elements. V(S + τ) ∩ V(A) ≠ ∅ iff τ = a − b for some a ∈ V(A), b ∈ V(S), i.e.
iff τ ∈ V(A) − V(S). Every such τ lies in 𝒯, since the shared vertex lies in both boxes. So the admissible τ are
𝒯 minus a subset of 𝒯 of size |V(A) − V(S)|. ∎

**Corollary 2.2
```

### Entry 25 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate proof derivation steps (numeric parity checked by verify_bundle.py parity_all)

```text
 By the certificate and the staggered analogue of Lemma 5.2 above, the number of robust chains from p with n plaquettes is ≤ C₃ ρ^n, with C₃ finite and verified in exact rationals (`C₃ ≈ 9.010666`). For distinct plaquettes `p ≠ p′`, any connecting chain has `n ≥ n₀ = max(2, ⌈d/15⌉)` (so `n − 2 ≥ 0`; coincident `p = p′` is handled separately by `|Cov(W_p, W_p)| ≤ 2N²`). With q* = 1/(2ρ) = 1/2860 and q ≤ q*, P(p ↔ p′) ≤ Σ_{n≥n₀} C₃ ρ^n q^{n−2} ≤
8 C₃ ρ² 2^{−n₀}, and |Cov(W_p, W_p′)| ≤ 2N² P(p ↔ p′) (Shen). Finally `−¼ log(1 − q*) > q*/4 = 1/11440`, so `1 − e^{−4δ} ≤ 4δ ≤ q*`. ∎
```

### Entry 26 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 V(P) = x + Π_j I_j with I_j = {0, 1} in P's two directions and {0} otherwise, so e_j(P) = |I_j| − 1.
Likewise V(P′) = x′ + Π_j I′_j. Then V(P) − V(P′) = (x − x′) + Π_j (I_j − I′_j), and I_j − I′_j is an integer
interval with |I_j| + |I′_j| − 1 = e_j(P) + e_j(P′) + 1 points. So |V(P) − V(P′)| equals the product, and the
count is 0. ∎

In Shen's chain, consecutive components are vertex-disjoint and their boxes meet, so Lemma 2.1 counts the
positions of A_{i+1} of a given shape, given A_i. It replaces both the anchor count (c) and the composition count (a).

---


```

### Entry 27 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Let K1 bound Σ_{A ∋ p, p′} ρ^{−|A|} h(e(A)) over connected
A with A ∖ {p, p′} ⊂ T. Then

  #{A ∋ p, p′ : |A| = s} ≤ Σ_{s₁+s₂=s} a_p(s₁) a_{p′}(s₂),   and   e_j(A) ≤ s ≤ (s₁ + 2)(s₂ + 2),

so K1 ≤ Σ_J h_J F_J(1) F_J(0), with F_J(α) = Σ_s s^α (s + 2)^{|J|} τ(s) ρ^{−s}, where
τ(s) = max over paired orientations o of min(t_{(0,o)}(s), Y_o γ^s) bounds the rooted counts at p and at p′ (p and p′
may have different paired orientations when n ≥ 4). The extra factor s₁^α with α = 1 is a harmless overcount kept
from the certificate code.
*Proof
```

### Entry 28 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Background summary of Shen's cited setup (checked by parity_all)

```text
## 1. Shen's setting and what is cited (CITED, arXiv:2611.39042v1)

Read from Shen's CC0 TeX source (arXiv:2611.39042v1, 28 Nov 2026; Theorems 1–3 and chain-counting lemmas). Statements quoted or paraphrased directly from Shen's text are distinguished below from reconstructions (`D_4`–`D_6` in `n >= 4`, and the reading choices of Section 7.1).

**1.1 Theorems 1 and 2 (cross couplings small; Shen arXiv:2611.39042v1, Theorems 1–2 and Lemma `count-A-chain`)
```

### Entry 29 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Section 7 coordinate setup before Section 7.1

```text
## 7. Theorem 3′: explicit δ for the staggered 3D model (PROVED given the CITED structure; COMPUTED certificate)

Coordinates (x, y, z) = directions (1, 2, 3); a plaquette is identified by its minimal vertex and orientation.
For a set J of plaquettes, e(J) is the extent vector of its plaquette hull (the smallest box containing all
vertices). Then B(J) is the hull enlarged by 1 and \hat B(J) the hull enlarged by 2 on each side (reading (f)
below).

```

### Entry 30 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 Take the BFS tree of A from p and cut off the subtree hanging at p′ (p′ and its descendants). The rest is a
connected set containing p, of size s₁, contained in {p} ∪ T. The cut subtree is connected (through tree edges),
contains p′, has size s₂ = s − s₁, and is contained in {p′} ∪ T. The pair determines A. The extent bound is
Lemma 3.1. Then Π_{j∈J} e_j(A) ≤ (s₁ + 2)^{|J|}(s₂ + 2)^{|J|} and the double sum factors. ∎

**Corollary 5.3
```

### Entry 31 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 By Lemma 4.1 the BFS tree of S places every child of v in a distinct slot of v. BFS is determined by S,
and S is the image of the tree, so S ↦ subtree is injective. ∎

With t_τ(x) = Σ_u t_τ(u) x^u, t_τ = x Π_{c∈slots(τ)} (1 + t_c), and t_r = x Π_{c∈slots(r)} (1 + t_c). The number of
types is finite (COMPUTED: 776 for n = 3 and 8832 for n = 4 at depth 3; 1024 for n = 5 and 2400 for n = 6 at depth 2).

**Lemma 4.3 (supersolution)
```

### Entry 32 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Suppose, for every I ⊂ {1..n},

  [I = ∅] + Σ_J (M_IJ + [I = ∅]·P_J) h_J ≤ h_I,                    (★)

where (S over connected T-shapes up to translation, all sizes)

  M_IJ ≥ Σ_S ρ^{−|S|} ( Π_{j∉I} (e_j(S) + 1) − [I = ∅]·Dl(S) ) Π_{j∈J} e_j(S),
  P_J ≥ Σ_{B ∋ p′, B∖{p′} ⊂ T, B connected} ρ^{−|B|} Π_{j∈J} e_j(B).

Then G(A) ≤ h(e(A)) for every finite plaquette set A that contains at least one plaquette.

*Proof
```

### Entry 33 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* If A contains a plaquette P, then |V(A) − V(S)| ≥ |V(P) − V(S)| ≥ Dl(S), where
Dl(S) := min over all orientations o (paired or cross) of |V(P_o) − V(S)| and P_o is the plaquette of orientation
o at the origin (|V(P) − V(S)| is translation invariant in P). So the count is ≤ Π_j (e_j(A) + e_j(S) + 1) − Dl(S),
a quantity that depends on A only through e(A). ∎

**Corollary 2.3 (no 1–1 link)
```

### Entry 34 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
* Let J be a finite plaquette set with extents e, and S₀ ⊂ M a
B-connected set with extents f whose lex-minimal element is P_r. The number of t ∈ L such that S₀ + t is a valid
successor of J (\hat B(S₀ + t) ∩ \hat B(J) ≠ ∅, and B_s ∩ B_{s′} = ∅ for all s ∈ J, s′ ∈ S₀ + t) is at most

  ((e_x + f_x + 10)/2) · (((e_y + f_y + 9)(e_z + f_z + 9) + 1)/2) − Dl,   Dl = 48.

*Proof
```

### Entry 35 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
## 4. Rooted counts via type trees and supersolutions (PROVED; verifier L4–L6, C1)

Let H be the graph on T ∪ {p, p′} (vertex-sharing adjacency). Its restriction to T is invariant under all
translations of Zⁿ. For a vertex r let a_r(u) be the number of connected u-sets S ∋ r of H with S ∖ {r} ⊂ T.

**Lemma 4.1 (BFS avoids the two previous neighbourhoods)
```

### Entry 36 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 Sum over A_1: chains with k = 1 and p′ ∈ A_1 contribute at most K1 (since 1 ≤ h_∅ ≤ h(e(A_1))); chains with p′ ∉ A_1 (including k = 1, i.e. the empty continuation m = 0) contribute ρ^{−|A_1|} G(A_1) ≤ ρ^{−|A_1|} h(e(A_1)) by Lemma 5.1. ∎

**Lemma 5.4 (tails; how the certificate bounds M, P, C)
```

### Entry 37 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Let A be a vertex-connected set of u plaquettes and c_j(A) = #{P ∈ A : j is a direction of P}.
Then e_j(A) ≤ c_j(A) for every j, and Σ_j c_j(A) = 2u. If A ⊂ T, then Σ_{j∈g} c_j(A) ≤ u for every group g.
If A = {p} ∪ A′ with A′ ⊂ T (or A = {p, p′} ∪ A′), then e_j(A) ≤ u for every j.

*Proof
```

### Entry 38 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Theorem 2' intro referencing Section 1.1 and Section 0 (table below is anchored)

```text
* With ρ and C_init from `data/stage3_cert_n{4,5,6}.json`, Shen's higher-dimensional
statement holds for every cross coupling t ≤ b*(n) (paired orientations as in Shen's higher-dimensional
theorem, Section 1.1; ratios in Section 0 are against `CONJECTURED` reconstructions of `D_4`–`D_6`):
```

### Entry 39 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Let A and S be **nonempty** finite sets of plaquettes in Zⁿ. The number of translates S + τ (τ ∈ Zⁿ) with
B(S + τ) ∩ B(A) ≠ ∅ and V(S + τ) ∩ V(A) = ∅ is exactly

  Π_{j=1}^{n} (e_j(A) + e_j(S) + 1) − |V(A) − V(S)|,   V(A) − V(S) = {a − b : a ∈ V(A), b ∈ V(S)}.

*Proof
```

### Entry 40 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 Map a pair (shape, chosen plaquette P of orientation o in it) to the translate that puts P at the origin.
The image is a connected set containing the root (0, o), and the pair is recovered from it. Each shape gives u
pairs. ∎

**Lemma 4.5 (sets through p, p′)
```

### Entry 41 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
 par(v) and par(par(v)) are dequeued before v. When a vertex is dequeued, all its neighbours in S are
discovered. So every element of S ∩ (N[par(v)] ∪ N[par(par(v))]) is already discovered when v is dequeued, and
cannot be discovered from v. ∎

**Type tree
```

### Entry 42 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Σ over robust chains from p of ρ^{−N} ≤ C_init := Σ_{A∋p, p′∉A, A∖{p}⊂T} ρ^{−|A|} h(e(A)) + K1 (≤ Σ_{A∋p, p′∉A, A∖{p}⊂T} ρ^{−|A|}(1 + h(e(A))) + K1).
Hence #robust chains of size N ≤ C_init ρ^N, and the same for Shen chains.
*Proof
```

### Entry 43 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Run BFS (FIFO queue,
fixed neighbour order) on a connected set S from r. If w is discovered from v, then w ∉ N[par(v)] ∪ N[par(par(v))]
(N[x] = N(x) ∪ {x}; terms with an undefined parent are omitted).
*Proof
```

### Entry 44 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Let t_r(u) be the number of u-node subtrees, containing the root, of the infinite tree
in which a node of type τ has one child slot per element of its slot list. Then a_r(u) ≤ t_r(u).
*Proof
```

### Entry 45 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Document status and license metadata

```text
**Status:** version 1.1.12 (preprint, unrefereed; offline-verified via sole authenticated entrypoint `verify.py` on a clean interpreter with `-I -S` — full mathematical replay `python3 -B -O -I -S verify.py` vs `--quick` structural/control gate `python3 -B -O -I -S verify.py --quick`, each mode explicitly labeled on its receipt). GCY Standard bundle `gcy-p90-ym-aniso-explicit-bstar-v1-r3.2`. License CC-BY-4.0.
```

### Entry 46 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* The number of connected u-sets A ∋ p with A ∖ {p} ⊂ T is a_p(u) ≤ t_p(u),
by Lemma 4.2 with root p. Sets containing p′ (and not p) are counted the same way from p′.

---


```

### Entry 47 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
* If a plaquette s′ with extent f′ has B_{s′}
meeting B_s for some s in a set, then adding s′ grows the hull extent by at most f′_c + 2 in each coordinate c.
*Proof
```

### Entry 48 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
## 3. Box extents in general dimension (PROVED; verifier G1, L3)

The coordinate *groups* are {2a − 1, 2a} for 1 ≤ a ≤ ⌊n/2⌋, plus {n} when n is odd.

**Lemma 3.1
```

### Entry 49 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* If y_τ ≥ 0 satisfy y_τ ≥ x₀ Π_{c∈slots(τ)} (1 + y_c) for every type τ, then
t_r(u) ≤ Y_r x₀^{−u} for all u, with Y_r = x₀ Π_{c∈slots(r)} (1 + y_c).
*Proof
```

### Entry 50 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* Let sh(u) be the number of connected T-sets of size u up to translation. Then
u·sh(u) ≤ Σ_{o cross} a_{(0,o)}(u) ≤ Σ_{o cross} t_{(0,o)}(u).
*Proof
```

### Entry 51 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Evidence label legend

```text
computation, re-checked by `verify.py` (full replay Stages 0–8 via `scripts/verify_bundle.py`, including `C₃` in Section 7.5; `verify.py --quick` runs only structural/semantic/control Stages 0, 0b, 4b, 5–8 and skips combinatorial Stages 1–4). CITED = taken from another work, not re-proved here.
```

### Entry 52 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
## 5. The box-extent multilinear operator bound (PROVED given the certificate check)

**Robust chains
```

### Entry 53 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Evidence label legend

```text
PROVED = full proof given here (paper proof, unrefereed). COMPUTED = exact integer or rational
```

### Entry 54 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
## 2. The link formula (PROVED; brute-force checked, verifier L1, L2)

**Lemma 2.1
```

### Entry 55 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Intermediate combinatorics and operator-bound lemma derivations (checked by parity_all and Stage 1-4 verifiers)

```text
* If A = {P} and S = {P′} are single plaquettes, the count is 0.
*Proof
```

### Entry 56 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Factual version note

```text
**Version Note (`1.1.12`):** Verification hardening; mathematical results and certificate payloads unchanged. Prior full-replay records (without `--quick`): `63` of `63` checks in `786 s` on prior revision `r2.7` (archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) and historical `r2.5` record `62` of `62` checks in `820 s` (archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`).
```

### Entry 57 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Evidence label legend

```text
CONJECTURED = believed, not proved. OPEN = not done.
```

### Entry 58 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Staggered 3D proof steps 7.2-7.5 and Lemma 5.2 analogue (checked by parity_all and verify_s3b.py)

```text
**7.2 Parity sublattice (PROVED)
```

### Entry 59 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Theorem 2' intro referencing Section 1.1 and Section 0 (table below is anchored)

```text
**Theorem 2′ (n = 4, 5, 6)
```

### Entry 60 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Section 6 higher-order rational log bound remark (checked by Stage 5 parity_all)

```text
**Remark (Higher-order rational log bound, `COMPUTED`):** Since $-\log(1 - q^*) = \sum_{k \ge 1} (q^*)^k / k \ge q^* + \tfrac{1}{2}(q^*)^2$ for all $q^* \in (0, 1)$, one can raise the linear rational lower bound $q^*/4 = 1/(8\rho)$ without changing $\rho$ or any supersolution vector to the exact rational quadratic bound $(q^* + \tfrac{1}{2}(q^*)^2)/4 = 1/(8\rho) + 1/(32\rho^2)$. Across the seven certified models (`Stage 2`, `Stage 3`, `Stage 3B`), this gives a modest relative increase of `0.02%`–`0.48%` (`0.481%` for Theorem 1′ `n = 3`, `0.482%` for the `n = 3` cross-check, `0.141%` / `0.132%` for `n = 4`, `0.049%` for `n = 5`, `0.024%` for `n = 6`, and `0.017%` for Theorem 3′). We retain the simpler $1/(8\rho)$ fractions as the headline values.
```

### Entry 61 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Section 8 supersolution vector inventory and kit summary policy

```text
**Supersolution Vector Inventory (`COMPUTED`, shipped in full inside the `.zip`):** All five supersolution vector files are included verbatim in `data/` inside the sealed `.zip` and verified from scratch in integer arithmetic (when omitted from text-only referee kits due to size, each is summarized there by SHA-256, depth, `γ`, and entry count):
- `data/stage3_super_n3.json`: `n = 3`, depth `3`, `γ = 59/2`, `D = 2^40`, `776` entries.
- `data/stage3_super_n4.json`: `n = 4`, depth `3`, `γ = 81`, `D = 2^40`, `8,832` entries.
- `data/stage3_super_n5.json`: `n = 5`, depth `2`, `γ = 739/4`, `D = 2^40`, `1,024` entries.
- `data/stage3_super_n6.json`: `n = 6`, depth `2`, `γ = 595/2`, `D = 2^40`, `2,400` entries.
- `data/s3b_super_U3.json`: Theorem 3′ (`K = 64`), `γ = 403`, `2,992` entries (`len(y)`).
```

### Entry 62 (`README.md`)
- **File:** `README.md`
- **Reason:** Verification command, trust-root Stage 0 summary, runtime estimate, and --quick exit code documentation

```text
## Verify

**Threat model (`B13-R13`):** **In scope:** a clean Python 3 interpreter (`Python 3.9+`) invoked with `-B -O -I -S` (`python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --quick`), together with the archive SHA-256 digest obtained from a trusted channel (Zenodo record or sidecar on `gocheckyourself.org`), because the root verifier `verify.py` cannot authenticate itself. Startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (together with `-I`); plain `python3` or `-I` without `-S` is not protected and exits `3` (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`), which means wrong interpreter or flags and names the supported retry command. **Out of scope:** invocations omitting `-I` or `-S`, and a modified interpreter. As defense in depth after startup, `verify.py` retains `_trusted_start()` (`-I -S -B`, preserving `-O`, `PYTHON*`-free environment, `GCY_TRUSTED_START` preset-guard refusal with exit `1`) and strips package directories and `''` from `sys.path` before any non-`sys`/`os` import. Success requires exit `0` AND the exact final mode receipt line on stdout (preceded by `INTERPRETER:`). Authentication is by content pins; the path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated.

    python3 -B -O -I -S verify.py
    python3 -B -O -I -S verify.py --quick

Root `verify.py` is the sole authenticated verification entrypoint; every subordinate script under `scripts/` (including `scripts/gcy_claims.py` and `scripts/gcy_receipts.py`) refuses direct execution with exit 2 before any import or I/O (`B13-R10.1`). Startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (with `-I`); running without `-I` or `-S` exits `3` (`INCOMPATIBLE_ENVIRONMENT`) naming the clean retry command `python3 -B -O -I -S verify.py`. Obtain the archive SHA-256 digest from a trusted channel (Zenodo record or sidecar) before unpacking, because the root verifier cannot authenticate itself. Invoked via the sole supported commands `python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --quick`, `verify.py` enforces the entry `-I -S` check (exit `3` on missing flag), retains `B13-R12` `_trusted_start()` (`-I -S -B` + `PYTHON*`-free re-exec and preset-guard refusal) as defense in depth, and enforces `B13-R11` authenticated bootstrap (stripping package paths and `''` from `sys.path` before any non-`sys`/`os` import and loading authenticated helpers exclusively via `importlib.util.spec_from_file_location`), printing `INTERPRETER:` before Stage 0 and in the receipt preamble. Pure Python 3 standard library, about 13–30 minutes on one core for the full supersolution and certificate replay. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run. Run it from the unpacked bundle root (`-O` is safe and supported). `verify.py` verifies strict canonical `SHA256SUMS.txt` grammar (`B13-R10.3`: LF only, lowercase 64-hex, two ASCII spaces, sorted, no duplicates, no `*` or `./`), hardcoded per-file SHA-256 pins, exact directory inventory (`PINNED_DIRS`), exact file inventory, single-link regular files (`st_nlink == 1`), absence of empty ordinary directories, `__pycache__`, symlinked directories/files, or non-regular filesystem objects, and recursive AST zero-assert across every `.py` file before loading `scripts/verify_bundle.py`. Success requires exit `0` AND the exact final mode receipt line on stdout: full replay (`python3 -B -O -I -S verify.py`, Stages `0`–`8`) ends with `VERIFY_BUNDLE: ALL 67 WRAPPER CHECKS PASS, ALL PLANTED FAULTS CAUGHT`; optional `--quick` (`python3 -B -O -I -S verify.py --quick`, `B13-R10.2`) runs Stage `0` byte-pins/manifest-grammar/symlink/inventory/AST guards, Stage `0b` closed JSON schemas/scope/timestamps, Stage `4b` exact rational `C_3`/R0, Stage `5` canonical `claims.json`/exact `(model, quantity)` bindings/hygiene, Stage `6` SVG rebuild, Stage `7` planted controls `PB1`–`PB30` + R2 kill tests, and Stage `8` endpoint tree snapshot check while skipping the long Stages `1`–`4` combinatorial replay, ending with `VERIFY_BUNDLE: QUICK GATE PASSED (57 checks; structural/control receipt ONLY -- Stages 1-4 combinatorial replay skipped; ...)`; internal Stage-0 check (`python3 -B -O -I -S verify.py --stage0-only`) runs only Stage `0` pre-import checks and ends with `VERIFY_BUNDLE: STAGE 0 ONLY PASSED (...)` (notice each receipt explicitly states its verification mode). Prior full-replay records (without `--quick`) are `63` of `63` checks in `786 s` on prior revision `r2.7` (archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) and, historically, `62` of `62` checks in `820 s` on `r2.5` (archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`).
```

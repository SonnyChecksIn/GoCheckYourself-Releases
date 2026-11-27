# Certified Conditional Upper Bound Λ < 19/125 = 0.152 for the de Bruijn–Newman Constant via Self-Contained 256-Bit Arb Multi-Anchor Rough-Mollified Collision Exclusion and Standalone Zero-Mathlib Lean 4

- **Author:** Sonny
- **Standard:** `GCY-2` (Go Check Yourself)
- **Version:** `2.0.0` (Release Candidate 3; upgrades Concept DOI `10.5281/zenodo.24573019`, live v1 `gcy-dbn-0170-v1` = `10.5281/zenodo.24573020`)
- **License:** `CC-BY-4.0` (see `LICENSE-CC-BY-4.0.txt`)

## Summary and Evidence Boundary

This self-contained archive certifies the conditional upper bound
$$\Lambda < \frac{19}{125} = 0.152 \qquad (\Lambda \le 19/125)$$
for the de Bruijn–Newman constant $\Lambda$, anchored **directly** on peer-reviewed Platt and Trudgian (2021, *Bull. London Math. Soc.* **53**(3), 792–797: $\Lambda \le 1/5 = 0.20$ and finite RH to $H = 3{,}000{,}175{,}332{,}800$) and Polymath15 (2019, Theorems 1.3 and 1.5, Proposition 3.1, Theorem 3.2, and Proposition 6.6).

- **Scope Boundary:** The Riemann hypothesis ($\Lambda = 0$) remains strictly **`OPEN`**. Theorem 2.1 relies exclusively on published peer-reviewed external theorems — with **zero** unproved conjectures, **zero** inherited `I1`–`I7` premises, **zero** held `.tab` weight files, and **zero** reliance on unrefereed 2026 preprints — and is explicitly labeled **`CONDITIONAL`** on (i) those cited peer-reviewed theorems (Platt–Trudgian 2021, Polymath15 2019, Pólya 1927, Lax 1944, de Bruijn 1950, Csordas–Norfolk–Varga 1986, Csordas–Smith–Varga 1994, and Ki–Kim–Lee 2009) and (ii) independent specialist review of the written proofs in `MANUSCRIPT.md` and the 256-bit Arb verifier.
- **Exact Improvements:** `6/125 = 0.0480` below peer-reviewed Platt–Trudgian (`1/5 = 0.20`), `9/500 = 0.0180` below `gcy-dbn-0170-v1` (`17/100 = 0.170`), and `4/625 = 0.0064` below the unmollified single-anchor 4-torus baseline (`99/625 = 0.1584`).
- **Lean 4.34.1 Kernel Scope:** `lean/RiemannDBNV2.lean` is 100% standalone (zero Mathlib), compiles with `-DwarningAsError=true` (`0` errors, `0` warnings), and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`49` constants, `23/23` target declarations with canonical kernel `(levels, Expr)` statement-type SHA-256 pinning, `13` local non-theorem declarations [`2` user definitions `certifiedMargins18`, `checkPositiveGate`, `1` helper `listAll_sound._f`, and `10` compiler-generated `match_` helpers; `10` distinct canonical hashes, yielding `23 + 10 = 33` distinct pinned SHA-256 hashes in total], exact `==` per-target axiom sets [`8` empty, `15` `propext`], `0 Classical.choice`, `0 Quot.sound`, `0 sorry`, `0 native_decide`). Its quantified algebraic, Cauchy–Schwarz, mollifier-division, Fourier tail-truncation, diagonal-Hessian, 4-anchor partition, Lax-drift, and discrete band-composition lemmas are proved **over $\mathbb{Z}$ with cleared denominators** (the real/complex analytic derivations are proved in `MANUSCRIPT.md` Section 2). All `6/6` planted Lean controls in `lean/RiemannDBNV2_planted_fail.lean` are refuted individually (`exit != 0` with `decide` falsity diagnostic verified).
- **256-Bit Arb & Parity Scope:** The **published zip SHA-256** is the root cryptographic integrity anchor (since anyone modifying an extracted local copy can also edit `scripts/verify_bundle.py`). Once checked against the published digest, `scripts/verify_bundle.py` contains `0` Python `assert` statements, writes `0` files inside the unpacked directory, checks `SHA256SUMS.txt` and guards against accidental drift across certificates/Lean/`MANUSCRIPT.md`/`README.md`, independently recomputes all `4` anchors, **re-evaluates ALL `43,040/43,040` half-torus dyadic leaves live in 256-bit Arb by default** (`0` holes, `0` overlaps), verifies all `41` continuation leaves + infinite branch (`H = 4,000,000`), all `313` stationary separator boxes + `4` direct `691,008`-term checks (`|H_t/B_t| >= 0.509914 > 1/2`), all `277` finite-sum half-line Proposition H intervals (`g >= 13.4459 > 12`, `|u'| >= 2.2779e-5 > 0`), enforces certificate-to-Lean exact list parity (`18/18` margins) and headline values & counts parity in `MANUSCRIPT.md` and `README.md`, verifies exact semantic Lean version `== 4.34.1` (printing binary path and SHA-256), and rejects `15/15` planted Python/Arb negative controls.

## Offline Verification

Prerequisites: Python 3 (`python-flint >= 0.6`, `numpy`) and standalone zero-Mathlib Lean `4.34.1` (pass `--lean /path/to/lean` or set `LEAN_BIN` if `lean` is not on `PATH`; the verifier automatically prepends Lean's parent directory to `PATH` so `Lean.findSysroot` works cleanly on machines where `lean` is not on `PATH`). From inside the unzipped `gcy-dbn-v2/` folder:

```bash
# Default full verification (ALL 43,040/43,040 torus leaves live in 256-bit Arb + 4 anchors
# + 41 cont leaves & inf branch + 313 separator boxes & 4 direct 691,008-term checks
# + 277 half-line intervals + 15 Python controls + live Lean 4.34.1 with 33 distinct pins;
# archived fresh-unzip wall times: 209.60 s [208.22 s internal] under -O -I,
# 201.94 s [200.28 s internal] under -I):
python -O -I scripts/verify_bundle.py

# Explicit Lean binary path (clean-machine safe even when lean is not on PATH;
# archived full 43,040/43,040-leaf stripped-PATH wall time: 167.08 s [166.05 s internal]):
python -O -I scripts/verify_bundle.py --lean /path/to/lean

# Full 43,040/43,040-leaf Python + 256-bit Arb verification only (distinct PYTHON_STAGES_PASSED banner;
# archived fresh-unzip wall time: 178.91 s [178.00 s internal]):
python -O -I scripts/verify_bundle.py --skip-lean

# Quick non-certifying smoke test (400 strategic leaves; emits distinct SAMPLE_LEAVES_CHECKS_PASSED banner):
python -O -I scripts/verify_bundle.py --sample-leaves
```

## Archive Contents (11 Files)

- `MANUSCRIPT.md` — Full manuscript, Claim Taxonomy, Formal-to-Informal Bridge & Non-Goals, proof of Theorem 2.1 (including Polymath15 Theorem 1.5 uniform-in-$t$ finite collision proof refining Ki–Kim–Lee 2009, local Hermite interior proof for arbitrary multiplicity, single-valued fixed-$N_*$ transfer, infinite-branch supersolution proof, and complete exterior-simplicity / Lax / fixed-$N$ Cauchy derivative proof in Section 2.9), 256-bit Arb certificate ledger, saturation map, prediction scorecard, and references.
- `README.md` — Overview, integrity boundary, and offline verification instructions.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `SHA256SUMS.txt` — Exact SHA-256 digests of the 10 sealed payload files.
- `certs/geom_19_125.json` — Exact 4-anchor rational mollifier, multi-point profile weights, 43,040 half-torus dyadic leaves, and 41 continuation leaves.
- `certs/cert_19_125_256.json` — Complete 256-bit Arb certificate record covering all 43,040/43,040 torus leaves, 41 continuation leaves, infinite branch, and 277 half-line intervals.
- `certs/separator_0_to_0p20_256.json` — 4-patch 256-bit Arb stationary separator on `[0, 1/5] x [0, 1]` (`313` boxes + `4` direct `691,008`-term cross-checks + planted real-zero control).
- `lean/RiemannDBNV2.lean` — Standalone zero-Mathlib Lean 4.34.1 formalization (`49` constants, `23/23` targets, `trustLevel = 0`, over $\mathbb{Z}$ with cleared denominators).
- `lean/RiemannDBNV2_planted_fail.lean` — `6` planted false Lean controls individually refuted (`exit != 0`).
- `lean/CheckReplay.lean` — Standalone `trustLevel = 0` anti-spoofing Lean kernel-replay & canonical `Expr` statement-type verifier.
- `scripts/verify_bundle.py` — Zero-`assert`, zero-write offline verifier (`python -I` and `python -O -I` safe, full `43,040/43,040` leaves live by default).

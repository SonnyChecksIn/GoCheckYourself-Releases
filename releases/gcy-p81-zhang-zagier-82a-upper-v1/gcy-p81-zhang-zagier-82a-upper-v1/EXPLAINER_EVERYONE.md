# Plain-English Guide: Tightening the Ceiling on the Zhang-Zagier Height Constant

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p81-zhang-zagier-82a-upper-v1`
- **Companion Deposits:** `gcy-p77-zhang-zagier-82a-v1` (`10.5281/zenodo.24638084`) and `gcy-p79-zhang-zagier-limit-v1` (`10.5281/zenodo.24640795`)

---

## What Question Is This About?

In number theory, every algebraic number (a root of a polynomial with whole-number coefficients) has a "size" called its **Weil height**, written $h(\alpha)$. Very simple numbers like $0$, $1$, or roots of unity have height $0$, while complicated algebraic numbers have larger height.

Back in the early 1990s, Shou-Wu Zhang and Don Zagier asked a deceptively simple question: can an algebraic number $\alpha$ and its partner $1 - \alpha$ **both** have tiny height at the same time? Excluding the trivial exceptions $0$, $1$, and the primitive sixth roots of unity, they showed the combined height $h(\alpha) + h(1 - \alpha)$ cannot get arbitrarily close to zero. Instead, there is a hidden floor — called the **essential minimum** $C_{82a}$ — below which only finitely many algebraic numbers can ever sit, and above which infinitely many cluster.

Nobody knows the exact value of $C_{82a}$. Mathematicians pin it down by proving a **floor** (a number $C_{82a}$ must be at least as big as) and a **ceiling** (a number $C_{82a}$ cannot exceed).

---

## What This Deposit Establishes

### 1. A Tighter Certified Ceiling Below `0.2518731` (`PROVED` + `COMPUTED`)

Using a construction pioneered by Christophe Doche in 2001, you can certify an upper bound on $C_{82a}$ by exhibiting a carefully engineered rational function built from whole-number polynomials: a **denominator** whose roots already have unusually low Zhang-Zagier height, paired with **coprime numerators** that absorb any excess along the unit circle.

In this deposit, we construct **5 brand-new irreducible monic polynomials of degree `112`** from scratch (without borrowing any polynomial from open PR `#330` on `teorth/optimizationproblems`, and without borrowing any denominator from the merged `[Pin26]` record). Our best individual degree-`112` polynomial reaches a Zhang-Zagier height of `0.2518473002`. Pairing these 5 denominators with `19` coprime numerators and checking every step in **384-bit interval arithmetic** (FLINT/Arb, splitting $[0, \pi]$ into `3,302` gap-free panels with `0` singular panels) certifies:

$$C_{82a} \;\le\; 0.251873024384 \;<\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731.$$

How does that compare with earlier ceilings?
- **Merged `[Pin26]` record:** `0.2534449` (lower by `0.0015718` from our headline rational `0.2518731`, or `0.0015719` from our 384-bit Arb bound `0.251873024384`; `0.0015717` against the calibrated replay `0.25344470`)
- **Our prior `gcy-p77` deposit:** `0.253383` (lower by `0.0015099` from `0.2518731`, or `0.0015100` from our Arb bound; `0.0015098` against the calibrated replay `0.25338279`)
- **Open PR `#330` (as of 20 Nov 2026):** `0.2519694759*` (lower by `0.00009638` from `0.2518731`, or `0.00009645` from our Arb bound, built completely independently of PR `#330`)

Combined with our certified lower bound `0.24983225` from `gcy-p77` (`10.5281/zenodo.24638084`), we now know with rigorous certification that $C_{82a}$ lives inside a bracket of width **`0.00204085`**:

$$0.24983225 \;\le\; C_{82a} \;\le\; 0.2518731.$$

### 2. Deep Multi-Lattice Search for a Sixth Lower-Bound Polynomial (`COMPUTED`)

Right in the middle of that bracket sits the clean landmark `1/4 = 0.25`. In our companion deposit `gcy-p79` (`10.5281/zenodo.24640795`), we proved that the five classical auxiliary polynomials ($Q_1, \dots, Q_5$) hit a hard theoretical ceiling at `0.2498349137 < 1/4`: crossing `0.25` from below requires finding a **sixth** auxiliary polynomial whose weighted log-integral against the five-polynomial equilibrium measure is strictly negative.

Here we searched **`125,911` factored integer polynomials** up to degree `56` across four distinct lattice families (including direct $z$-plane lattices, unimodular $Q_5$-preconditioned lattices, exact integral Chinese Remainder Theorem lattices, and Dirichlet-unit-matched lattices). To prove the search actually works, we hid $Q_4$ and $Q_5$ and ran blind tests: the search rediscovered them **`4` out of `4` times**. Yet against the full five-polynomial measure, it found **`0` sixth violating polynomials**. Every lattice converged to the same closest non-active polynomial: a degree-`16` polynomial (`P1_0_d16`) whose integral is still strictly positive (`+0.06980322`).

---

## What Remains Strictly `OPEN`

- **Is $C_{82a}$ above or below `1/4 = 0.25`?** Still **`OPEN`**. Our certified floor stays at `0.24983225`, and finding zero violators across `125,911` candidates is strong computational evidence, not a proof that a higher-degree sixth polynomial does not exist.
- **What is the exact value of $C_{82a}$?** Still **`OPEN`** inside `[0.24983225, 0.2518731]`.
- **Full formalization of the analytic proof inside Lean:** Our standalone Lean `4.34.1` core (`lean/ZhangZagierLLLCertified.lean`) formally checks all algebraic symmetries, exact integral Bézout identities, certificate structure, degree slack, and rational comparisons, while the analytic root isolation and `3,302`-panel integration are checked by 384-bit FLINT/Arb. Merging both into a single Lean/Mathlib proof and completing independent external peer review remain **`OPEN`**.

---

## How Anyone Can Check Everything Offline

You do not need to trust any claim in this text. Unzip the archive and run:

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
```

That zero-install command checks file integrity, exact polynomial coprimality (`95/95` pairs), exact unit resultants, exact degree slack, verbatim Lean-to-JSON parity, and `9` planted negative controls using nothing beyond standard Python 3. With `python-flint` and Lean `4.34.1` installed, running `python -B -O -I scripts/verify_bundle.py` replays the entire 384-bit Arb proof, all `13` Python/Arb negative controls, the zero-Mathlib Lean kernel proof (`trustLevel = 0`, `0 Classical.choice`), and all `8` planted Lean negative controls without writing a single byte to the folder.

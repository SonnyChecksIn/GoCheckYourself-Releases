# Plain-English Guide: Non-Abelian Conic-Bundle Geometry Unlocks Degree 110 Without Kang (2016)

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p83-hodge-fermat-110-conic-bundle-v1`
- **Companion Deposits:** `gcy-p82-hodge-fermat-70-140-uniruled-v1` (`10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`), `gcy-p80-hodge-even-fermat-v1` (`10.5281/zenodo.24641541`), `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24626067`)

---

## What Question Is This About?

In algebraic geometry, the **Hodge Conjecture** asks whether every balanced topological shape inside a smooth complex space cut out by polynomial equations can actually be built out of smaller polynomial sub-shapes (called **algebraic cycles**). In full generality, it is one of the seven Clay Millennium Prize Problems and remains **`OPEN`**.

Because the full problem is out of reach, mathematicians test concrete families where every piece can be measured explicitly. One classic benchmark is the family of **Fermat fourfolds** $X_m^4$:
$$x_0^m + x_1^m + x_2^m + x_3^m + x_4^m + x_5^m = 0$$
in five-dimensional projective space.

In `gcy-p80` (`10.5281/zenodo.24641541`), we closed **`70` out of `74`** even degrees $4 \le m \le 150$ without relying on Su-Jeong Kang's 2016 paper, and in `gcy-p82` (`10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`), twisted-cubic uniruledness closed `m = 70` and `m = 140`, bringing the tally to **`72` out of `74`**. Only **`2` even degrees** up to `150` stayed open: **`m = 110`** and **`m = 114`**. On all `5` stubborn pieces at `110` and `114`, the maximal **abelian** symmetry quotients had $h^{4,0} = 1 > 0$, blocking uniruledness there.

This deposit asks: **can non-abelian symmetries — mixing coordinate permutations from $S_6$ with phase scalings — break through `m = 110` and `m = 114`?**

---

## What This Deposit Establishes

### 1. Closing Degree `110` (`72 / 74` $\to$ **`73 / 74`**) via an Intermediate Non-Abelian Conic Bundle (`PROVED` + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL`)

Initially, natural order-`5` permutation twists on `W_110_2 = [1, 31, 55, 71, 81, 91]` hit a wall: the twisted quotient $Z_{110,2}$ dropped $h^{4,0}$ from `1` to `0` (`[0, 1, 9, 1, 0]`), yet `5` isolated fixed points over $P_2$ carried Reid–Tai singularity age `11/5 > 1`, keeping plurigenus $P_5 \ge 1$ (`KILLED` for uniruledness).

The decisive step came from stepping to an **intermediate** subgroup $G'' = H_W \rtimes S_{\{0,1,3,4,5\}}$ (`13,200,000` symmetries) that drops part of the diagonal quotient while permuting five of the six coordinates:

- Its quotient $Z'' = X_{110}^4 / G''$ has $h^{4,0} = 0$ (`[0, 27, 156, 27, 0]`) while cleanly preserving all `8` permutation blocks (`40` dimensions) of `W_110_2` with zero mixing into unwanted pieces.
- Writing $Z''$ in symmetric coordinates produces an explicit degree-`12` weighted hypersurface $q^2 = u \cdot \Phi_{11}(e_1, e_2, e_3, e_4, u^5)$, where Newton's `37`-term power-sum polynomial $\Phi_{11} = -p_{11}$ has **exact degree `2`** in $e_4$. That exhibits $Z''$ as a **conic bundle** (every fiber over a 3D base is a quadratic curve) with an explicit degree-`2` rational parametrization $\Psi : Y \times \mathbb{P}^1 \dashrightarrow Z''$ sealed in Lean `4.34.1`.
- Therefore any smooth resolution $\widetilde{Z''}$ is **uniruled** (swept out by rational curves), and **Conte–Murre (1978)** proves the rational Hodge Conjecture on every smooth uniruled fourfold. Pulling cycles back closes:
  1. **`W_110_2`**, and via the Lefschetz `(1,1)` link `[24, 55, 62, 79]`, **`W_110_1`** as well — closing **`m = 110`** completely (all `5` proper divisors `{5, 10, 11, 22, 55}` already close);
  2. the **`m = 220` (`W_110` gap class)** (`5 / 8` Bucket-4 gap classes from `gcy-p80` are now closed); and
  3. **every even dimension** of $X_{110}^{2r}$ and $X_{55}^{2r}$ (pairing `Z_idx = 1` in $H_{110}$ with the length-$\le 6$ reduction of Miranda–Movasati–Rufino–Villaflor `arXiv:2609.27301` without Kang 2016; `55` was previously settled in all dimensions with Kang and is newly Kang-free here).

That advances the Kang-free verified tally for even Fermat fourfolds up to `150` from **`72 / 74` to `73 / 74`**.

### 2. Why Degree `114` Stays `OPEN` Across Every Subgroup of $\operatorname{Aut}(X_{114k}^4)$ (`PROVED` + `COMPUTED`)

Could a clever non-abelian subgroup of $\operatorname{Aut}(X_{114k}^4) = G_{114k} \rtimes S_6$ do the same thing for `m = 114`? We **proved** the answer is **no**:

- For every subgroup $G \subset \operatorname{Aut}(X_{114k}^4)$ ($k \ge 1$) whose invariant cohomology sees `W_114_1`, `W_114_2`, or `W_114_3`, the surviving $(4,0)$-forms necessarily contain an explicit form whose **`6` coordinate exponents are all pairwise distinct** (`k[3, 21, 6, 9, 30, 45]`, `k[9, 3, 45, 40, 15, 2]`, or `k[9, 3, 45, 36, 6, 15]`).
- Our standalone Lean `4.34.1` theorem proves unconditionally that any form with `6` distinct exponents is fixed only by the identity permutation, so averaging over $G$ leaves a strictly positive survivor (`h^{4,0} >= 1`).
- Likewise, an exhaustive check over all `45` curve-times-threefold (`2+4`) and `60` surface-product (`3+3`) factor quotients on `m = 114` confirms `0` unblocked quotients.

---

## What Remains Strictly `OPEN`

- **Degree `m = 114` without Kang (2016):** Remains the lone `1 / 74` open even degree in `[4, 150]` (`3 / 8` Bucket-4 gap classes remaining).
- **General Clay Hodge Conjecture:** Closing `73 / 74` even-degree Fermat fourfolds up to `150` is a finite-family result; the general Hodge Conjecture for arbitrary smooth projective complex varieties remains strictly **`OPEN`**.
- **Lean mechanization of geometric steps and peer review:** Lean `4.34.1` checks the algebraic identities, conic-bundle parametrization, permutation-obstruction laws, and finite group/Hodge arithmetic (`104` constants, `63` SHA-256 kernel pins, `0 Classical.choice`, `trustLevel = 0`), while the geometric deductions via Conte–Murre (1978), Deligne (1974), and Reid–Tai (1980/1982) live in `MANUSCRIPT.md` (`PAPER PROOF (UNREFEREED)`).

---

## How Anyone Can Check Everything Offline

Unzip the archive and run from inside the unpacked `gcy-p83-hodge-fermat-110-conic-bundle-v1/` folder (writes `0` bytes inside the folder and uses pure Python 3 standard library only):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
```

With Lean `4.34.1` installed, run the complete verification including standalone Lean kernel replay (`63 / 63` `B3+` pins and `10 / 10` planted Lean false controls refuted):

```bash
python -B -O -I scripts/verify_bundle.py
```

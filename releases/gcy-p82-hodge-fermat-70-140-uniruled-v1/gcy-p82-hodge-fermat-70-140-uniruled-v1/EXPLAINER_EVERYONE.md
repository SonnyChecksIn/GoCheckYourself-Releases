# Plain-English Guide: Uniruled Geometry Closes Two More Fermat Fourfolds Without Kang (2016)

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p82-hodge-fermat-70-140-uniruled-v1`
- **Companion Deposits:** `gcy-p80-hodge-even-fermat-v1` (`10.5281/zenodo.24641541`) and `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24626067`)

---

## What Question Is This About?

In algebraic geometry, the **Hodge Conjecture** asks whether every topological hole of a special balanced shape inside a smooth geometric space defined by polynomial equations can actually be built out of smaller polynomial shapes (called **algebraic cycles**) sitting inside that space. In general, the Hodge Conjecture is one of the seven Clay Millennium Prize Problems and remains **`OPEN`**.

Because the full problem is out of reach today, mathematicians study structured testing grounds where every piece can be measured explicitly. One classic testing ground is the family of **Fermat fourfolds** $X_m^4$, defined by the simple equation
$$x_0^m + x_1^m + x_2^m + x_3^m + x_4^m + x_5^m = 0$$
in five-dimensional projective space.

In our earlier deposit `gcy-p80` (`10.5281/zenodo.24641541`), we pushed the verified count of closed **even-degree** Fermat fourfolds up to degree `150` from earlier baselines to **`70` out of `74`** without leaning on Su-Jeong Kang's 2016 refined motivic dimension paper. Only **`4` even degrees** up to `150` remained open under those stricter tools: **`70`, `110`, `114`, and `140`**.

---

## What This Deposit Establishes

### 1. Closing Degrees `70` and `140` (`70 / 74` $\to$ **`72 / 74`**) via Uniruledness (`PROVED` + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL`)

Every standard diagonal tool failed on the stubborn character `W_70 = [1, 20, 24, 42, 61, 62]` at degree `70`. Searching across all small non-diagonal Delsarte matrices, higher-prime distributions, K3 surface products, and explicit linear/scroll surfaces produced zero hits.

Instead of splitting $X_{70}^4$ directly, we stepped sideways to its **twisted cyclic quotient fourfold** $Y_{W_{70}} = X_{70}^4 / H_{W_{70}}$, which captures `W_70` cleanly. Counting holomorphic 4-forms on $Y_{W_{70}}$ revealed that **`h^{4,0} = 0`** (`Hodge = [0, 4, 40, 4, 0]`), removing the primary geometric obstruction to being covered by rational curves.

We then built an explicit covering family of degree-`3` **twisted cubic curves** in $\mathbb{P}^4$ engineered to thread through just two singular strata of $Y_{W_{70}}$:
- a surface plane where we wrote down the minimal Hirzebruch–Jung smooth toric resolution chart ($\frac{1}{35}(1, 3)$, discrepancy `-31/35`); and
- a line where we constructed an explicit smooth 3-dimensional unimodular toric resolution cone (determinant `140`, discrepancy `-31/35`).

All five polynomial algebra checks for a concrete twisted cubic are sealed by exact integer Bézout identities in Lean `4.34.1`, and each lifted curve component has exact canonical intersection **`K . C = -2 < 0`**. Combining these exact certificates with **Miyaoka–Mori (1986)** shows that the smooth toroidal resolution $\widetilde{Y_{W_{70}}}$ is **uniruled** (swept out by rational curves), and **Conte–Murre (1978)** establishes the rational Hodge Conjecture on every smooth projective uniruled fourfold. Pushing those cycles down to $Y_{W_{70}}$ and pulling back to $X_{70}^4$ closes:
1. **`m = 70`** completely without Kang (2016);
2. **`m = 140`** completely without Kang (2016), because all `92` primitive orbits at `140` already close directly and its sole remaining piece `2 * W_70` pulls back from `m = 70`;
3. **`m = 210` (`W_70` gap class)** via a direct two-pair link `[46, 72, 116, 186]` to `3 * W_70` (`2 / 8` Bucket-4 gap classes from `gcy-p80` removed); and
4. **All even dimensions of $X_{70}^{2r}$ and $X_{35}^{2r}$**, by combining our Kang-free closure of $X_{70}^4$ with our earlier Lean-certified reduction in `gcy-p74` (`10.5281/zenodo.24626067`).

That advances the Kang-free verified tally for even Fermat fourfolds up to `150` from **`70 / 74` to `72 / 74`**.

### 2. Why Degrees `110` and `114` Remain `OPEN` (`PROVED` + `COMPUTED` + `KILLED`)

Why did the exact same uniruledness trick not close the final `2 / 74` degrees (`m = 110` and `m = 114`)? We certified exact structural barriers across all four mechanisms tested:

- **Birational obstruction (`h^{4,0} = 1 >= 1`):** Every maximal twisted quotient capturing the stubborn orbits at `m = 110` and `m = 114` has **`h^{4,0} = 1`** (`W_110_2` has primitive Hodge diamond `[1, 6, 41, 6, 1]` with ample $K_Y = \psi^* \mathcal{O}(5/11)$ and $h^{4,0} = 1$). Because $h^{4,0}$ is a birational invariant, **no** twisted diagonal quotient capturing them can ever be uniruled or rational.
- **Exact index-2 mod-2 parity wall:** Even after adding `11`-distributions (`m = 110`) and `19`-distributions (`m = 114`), all four stubborn orbits sit inside an exact **index-2** torsion coset certified by `6`-term mod-2 parity functionals annihilating all `6,806` live Hodge `(1,1)` quadruples and all prime $p$-distributions, and all `11` tested level-lifts up to degree `456` fail to close.
- **Surface, threefold, and abelian dimension barriers:** All `60` surface-product splits of `W_110` and `W_114` (including `m = 220`) have $p_g \ge 2$ (`0` K3-type hits), while `W_70` itself has `3` K3-type splits whose transcendental rank `24 > 23` exceeds the hyperkähler ceiling; all `105` curve-times-threefold splits have pure level-1 intermediate Jacobians; and all `7 * 105` Shioda–Katsura abelian trees require simple CM factors of dimension `12` to `20` (`d_min >= 40` on `110` and `114`, far above `dim <= 4` theorems).
- **Explicit projective surfaces:** Zero hits occur across twisted linear planes, monomial/toric/scroll surfaces, curve products, or Aoki `5+1` complete intersections.

---

## What Remains Strictly `OPEN`

- **Degrees `m = 110` and `m = 114` without Kang (2016):** Remain strictly **`OPEN`** (`2 / 74` in `[4, 150]`, leaving `6 / 8` Bucket-4 gap classes from `gcy-p80`).
- **General Clay Hodge Conjecture:** Closing `72 / 74` even-degree Fermat fourfolds up to `150` is a finite-family result; the general Hodge Conjecture for arbitrary smooth projective complex varieties remains strictly **`OPEN`**.
- **Lean mechanization of geometric base theorems and peer review:** Lean `4.34.1` formally checks the arithmetic, toric, Bézout, Hodge-diamond, and parity core (`115` constants, `87` SHA-256 kernel pins, `0 Classical.choice`, `trustLevel = 0`), while the geometric steps via Miyaoka–Mori (1986) and Conte–Murre (1978) are proved in `MANUSCRIPT.md` and remain unmechanized in Lean.

---

## How Anyone Can Check Everything Offline

Unzip the archive and run from inside the unpacked `gcy-p82-hodge-fermat-70-140-uniruled-v1/` folder (writes `0` bytes inside the folder and uses pure Python 3 standard library only):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
```

With Lean `4.34.1` installed, run the complete verification including standalone Lean kernel replay (`87 / 87` `B3+` pins and `12 / 12` planted Lean false controls refuted):

```bash
python -B -O -I scripts/verify_bundle.py
```

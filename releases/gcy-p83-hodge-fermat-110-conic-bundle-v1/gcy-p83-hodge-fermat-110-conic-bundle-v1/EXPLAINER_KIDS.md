# For Young Explorers: Folding Shapes Five Ways to Unlock Degree 110

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p83-hodge-fermat-110-conic-bundle-v1`

---

## What Is a Fermat Fourfold?

Imagine drawing a balanced high-dimensional shape from one tidy equation:
$$x_0^m + x_1^m + x_2^m + x_3^m + x_4^m + x_5^m = 0.$$
Mathematicians call this family **Fermat fourfolds**, where the number $m$ is called the **degree**.

Inside each shape sit special balanced "puzzle pieces" (called **Hodge classes**). The famous **Hodge Conjecture** asks whether every balanced puzzle piece can be built out of simpler polynomial shapes sitting inside it.

Out of all `74` even degrees $m$ from `4` up to `150`, earlier work without a 2016 shortcut by Su-Jeong Kang had unlocked **`72` out of `74`**, leaving only **`2` stubborn numbers**: **`110`** and **`114`**.

---

## How Folding With `S_5` Unlocked Degree `110`

Before now, we tried folding $X_{110}^4$ using only scaling symmetries (multiplying each coordinate by a root of unity). Every time, a stubborn top blocking score equal to **`1`** refused to go away (`h^{4,0} = 1`). Even when we added an extra `5`-step twist to make that score `0`, `5` sharp fixed corners still gave a blocking score of `11/5 > 1`.

So we tried a different kind of fold: **leaving out some scaling symmetries, while shuffling `5` of the `6` coordinates in every possible way (`120` shuffles of $S_5$)**.

That fold turned $X_{110}^4$ into a shape $Z''$ whose top blocking score dropped to **`0`**, and when we wrote its equation in symmetric coordinates, something clean appeared:
- For every choice of base coordinates, the remaining equation had degree **`2`** — meaning every slice was a **conic** (a circle, ellipse, or parabola).
- Because you can sweep out conics with straight lines from a point, the whole folded shape $Z''$ is swept out by loops like spheres (**uniruled**).
- By **Conte and Murre (1978)**, every uniruled fourfold builds its balanced puzzle pieces out of algebraic shapes. Pulling them back unlocked **`m = 110`**, its cousin **`m = 220`**, and (combining with an existing `6`-piece reduction rule) **every even dimension** for degrees `110` and `55` without Kang's 2016 paper.

That pushed our verified count from **`72 / 74` up to `73 / 74`**.

---

## Why `114` Is Protected by Six Distinct Numbers

Only **`1` even number** up to `150` stays **`OPEN`**: **`114`**. Why could no symmetry fold unlock `114`?

We proved in Lean `4.34.1` that **every** symmetry subgroup trying to keep `114`'s stubborn pieces automatically keeps a special `6`-number pattern whose **`6` numbers are all completely different** (`[3, 21, 6, 9, 30, 45]`, `[9, 3, 45, 40, 15, 2]`, or `[9, 3, 45, 36, 6, 15]`). Because all `6` numbers are different, **no shuffle** other than doing nothing at all can match them up — so averaging over any group can never cancel that blocking score to `0`.

So `m = 114` (without Kang 2016) and the full general Hodge Conjecture remain genuine **`OPEN`** mysteries.

---

## Check Every Number Yourself

Every certificate, equation, and proof step is packed offline in this folder so anyone can replay it with zero trust needed. We even packed **`22` trick wrong answers** (`12` in Python and `10` in Lean `4.34.1`) to verify that our checkers catch mistakes at once. Ask a parent or teacher to run the command in `README.md` to watch the computer check every step from scratch without changing a single byte in the folder.

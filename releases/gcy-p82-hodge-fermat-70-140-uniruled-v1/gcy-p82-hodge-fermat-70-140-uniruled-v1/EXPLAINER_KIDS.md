# For Young Explorers: Finding Hidden Loops to Unlock Two Giant Polynomial Shapes

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p82-hodge-fermat-70-140-uniruled-v1`

---

## What Is a Fermat Fourfold?

Imagine drawing a smooth shape in a high-dimensional geometry world using one super clean symmetric equation:
$$x_0^m + x_1^m + x_2^m + x_3^m + x_4^m + x_5^m = 0.$$
Mathematicians call this family **Fermat fourfolds**, where the number $m$ is called the **degree**.

Inside each of these shapes live special balanced "puzzle pieces" (called **Hodge classes**). A famous puzzle called the **Hodge Conjecture** asks whether every balanced puzzle piece can actually be built out of simple polynomial building blocks inside the shape.

Earlier, we checked all `74` even numbers $m$ from `4` up to `150` using strict step-by-step tools (without borrowing one heavy shortcut from a 2016 paper by Su-Jeong Kang). We already closed **`70` out of `74`** of them, leaving just **`4` stubborn numbers**: **`70`, `110`, `114`, and `140`**.

---

## How Twisted Curves Unlocked `70` and `140`

Initially, we tried splitting the stubborn puzzle piece at `m = 70` into triangles, squares, and flat sheets, and every single flat method bounced off.

So we tried folding the whole `m = 70` shape by symmetry into a smaller companion shape (a **quotient fourfold**) that still keeps the stubborn piece inside it. Counting special symmetries showed a huge clue: its top blocking score dropped to **`0`** (`h^{4,0} = 0`).

Then we designed a special **twisted cubic curve** — a smooth 3D-style curving loop inside projective space — carefully aimed so it only touches the singular corners of the folded shape in **two exact spots**. At both spots we built clean coordinate maps (one like a staircase resolution with fraction `1/35(1, 3)` and one 3D grid of determinant `140`), and checked five exact polynomial algebra equations inside Lean `4.34.1` so nothing could go wrong.

When we lifted that loop up into the folded shape, its geometric score came out strictly negative: **`-2 < 0`**. By famous theorems of **Miyaoka and Mori (1986)** and **Conte and Murre (1978)**, a negative score on a family of curves covering the shape means the whole folded shape is swept out by loops like spheres (**uniruled**) — and every uniruled fourfold automatically builds all its balanced puzzle pieces out of algebraic cycles.

Pulling those building blocks back unlocked:
- **`m = 70`** completely,
- **`m = 140`** completely (because its stubborn piece is just double the `m = 70` piece),
- the bonus **`m = 210`** cousin (`2` steps removed from `gcy-p80`'s `8` leftover gap pieces), and
- **every even dimension** for degrees `70` and `35`.

That moved our verified count from **`70 / 74` up to `72 / 74`**.

---

## Why `110` and `114` Are Still `OPEN`

Only **`2` even numbers** up to `150` remain locked: **`110`** and **`114`**. Why did the curve trick stop working there?

When you fold `m = 110` or `m = 114` the exact same way, all five stubborn pieces keep a top blocking score of **`1`** instead of `0`. Because that score of `1` never changes when you resolve corners, **no** curve trick in those folded shapes can ever sweep them out with spheres. We also proved an exact even-odd parity lock (splitting `6,806` building blocks from the stubborn pieces) and checked `11` bigger multiples up to `456`, all with `0` hits.

So `m = 110`, `m = 114`, and the full general Hodge Conjecture for all shapes remain genuinely **`OPEN`** mysteries.

---

## Check Every Number Yourself

Every certificate, equation, and proof step is packed offline in this folder so anyone can replay it with zero trust needed. We even packed **`26` trick wrong answers** (`14` in Python and `12` in Lean `4.34.1`) to prove our checkers immediately catch mistakes. Ask a parent or teacher to help run the command in `README.md` to watch the computer verify every calculation from scratch without changing a single byte in the folder.

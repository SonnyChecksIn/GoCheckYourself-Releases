# For Young Explorers: Squeezing a Mystery Number Inside a Tiny Box

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p81-zhang-zagier-82a-upper-v1`

---

## The Tug-of-War Game Between a Number and Its Twin

Imagine picking a special kind of number called an **algebraic number** — any number that is a solution to a polynomial equation made with whole numbers, like $x^2 - x - 1 = 0$.

Every algebraic number comes with a "complexity score" called its **height**. Very plain numbers like $0$ and $1$ have a height of $0$. More complicated numbers have bigger heights.

Now play a game: pick a number $\alpha$, and look at its twin $1 - \alpha$. Add their two heights together:
$$\text{score} = \text{height}(\alpha) + \text{height}(1 - \alpha).$$
Try to make that combined score as small as you possibly can (skipping trivial choices like $0$ and $1$). You might guess you could get the score all the way down to $0.0001$ or $0.000001$. Surprise: you cannot. Mathematicians proved there is an invisible wall — a mystery number called $C_{82a}$ — where endless clouds of numbers can pile up right above it, yet almost none can sneak below it.

Nobody on Earth knows the exact digits of $C_{82a}$ yet. So mathematicians trap it inside a shrinking box:
- a **floor** that $C_{82a}$ is definitely at or above, and
- a **ceiling** that $C_{82a}$ is definitely at or below.

---

## How We Pushed the Ceiling Down

To push the ceiling lower, you have to build giant whole-number polynomials whose solutions all score really low — and then prove that you can spin off an infinite family of new solutions staying right near that score.

In this project, we built **5 brand-new polynomials of degree `112`** completely from scratch (each one is a polynomial with `113` carefully balanced whole-number terms, some with 24 digits). Our champion degree-`112` polynomial gets a score of `0.2518473002`.

Then we paired those 5 polynomials with `19` helper polynomials that share zero common factors (`95` pairs checked one by one) and measured the tiny leftover error across `3,302` slices of a half-circle using 384-bit ultra-high-precision interval math. Every single slice checked out cleanly with `0` trouble spots, proving:

$$C_{82a} \;\le\; 0.2518731.$$

Together with our earlier floor of `0.24983225`, the mystery number $C_{82a}$ is now squeezed inside a box only **`0.00204085`** wide:

$$0.24983225 \;\le\; C_{82a} \;\le\; 0.2518731.$$

---

## Did We Pass the `0.25` Doorway From Below?

Right inside that tiny box sits the super neat fraction **`1/4 = 0.25`**. Mathematicians would love to know whether $C_{82a}$ is strictly bigger than `0.25` or not.

Earlier, we proved that the 5 classic "helper keys" known so far can never push the floor past `0.24983492`. To climb past `0.25`, you would need a **6th key** — a new whole-number polynomial with a special negative score.

So we built a huge multi-angle treasure hunt and tested **`125,911` polynomials** up to degree `56`. To make sure our treasure detector really worked, we hid the 4th and 5th known keys and tested if it could find them blindfolded — it nailed **`4` out of `4`** blind tests. Then we turned it loose to look for a 6th key. Result: **`0` sixth keys found**. The closest polynomial of all (`P1_0_d16`, degree `16`) still had a positive score (`+0.06980322`).

That means the `0.25` doorway is still **`OPEN`** — a genuine unsolved mystery waiting for future mathematicians (maybe even you one day).

---

## You Can Check Our Math Yourself

Every number, every polynomial, and every computer proof in this bundle is packed so anyone can test it offline. We even included **`21` deliberate "trick" wrong claims** (`13` in Python and `8` in Lean `4.34.1`) to prove our checkers catch mistakes instead of rubber-stamping them. Ask a parent or teacher to help run the verifier command in `README.md` if you want to watch the computer re-check every polynomial and every proof live.

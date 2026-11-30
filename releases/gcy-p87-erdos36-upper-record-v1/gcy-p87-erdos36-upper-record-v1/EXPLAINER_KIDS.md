# For Young Explorers: Beating a Tiny-Margin Brick Wall on Erdős's Sliding-Blocks Puzzle

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p87-erdos36-upper-record-v1` (The GCY Standard)

---

## The Sliding-Blocks Game

Imagine drawing a row of `75,264` bars whose average height is `1/2`, then flipping a copy upside down and sliding it left and right across the original row. At every sliding position, you measure how much the two shapes overlap — and your job is to keep the **worst** overlap peak as tiny as possible. Finding the absolute lowest possible peak for smooth shapes is **Erdős Problem `#36`**, and the exact answer is still strictly **`OPEN`**!

Earlier computer searches got stuck just `0.00000000000000759` above the previous `0.3808556354299993` record — smaller than the width of an atom compared to a football field!

---

## The Hidden Seesaw Trap — And How Staggering Broke It

Why did splitting each bar into two halves `(a - d, a + d)` barely move? Think of a playground seesaw:
- If you push one end up by `+d` and the other end down by `-d`, every **even** slide pairs opposite tilts together so their linear push **cancels out completely**!
- Even when **odd** slides try to nudge those tiny tilts, giant coarse adjustments `10,000` times stronger drown them out.

So we taught the optimizer to tune small groups of bars (`16`, `8`, `4`, `2`) while keeping each group's total paint fixed, and then **stagger** the group borders halfway across so paint can cross old fences. That unlocked three new exact-integer records:

1. **`75,264` flat bars (`Step(75,264)`):** `<= 0.3808556354252174` — **`630` times larger improvement** past the old gap!
2. **`37,632` flat bars (`Step(37,632)`):** `<= 0.3808556354273215` — beats the old `75,264`-bar record on **half** as many bars!
3. **`18,816` slanted bars (`DG-1(18,816)`):** `<= 0.3808556354288054` — tilted rooftops (with jumps allowed between neighbors) beat the old `75,264`-bar record using just **one-quarter** of the bars, checked across every in-between slide by splitting curved cubic polynomials into exact integer sub-intervals (`1,288` splits, `max_depth = 36`).

---

## Why You Can Trust the Numbers (Zero Floating-Point Guessing!)

Tiny floating-point rounding errors can lie at the 15th decimal place! So our checker turns every height into giant exact whole numbers (`10^22` or `10^20`), computes every single overlap using **exact modular arithmetic with six prime numbers** (plus direct hand-checked multiplications on the highest peaks), and checks **`17` planted wrong Python tests** and **`12` planted wrong Lean `4.34.1` theorems** designed to sound the alarm if anything were ever faked.

Ask a parent or teacher to run the commands in `README.md` inside the unpacked folder — it writes zero files and checks every digit offline.

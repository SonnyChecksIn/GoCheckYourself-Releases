---
owner_reviewed: no
seat: Claude (lead), gcy-horizon, 2026-12-07 18:20Z
status: PROVED (one CITED classical input, §4). v0.1: outside check (ChatGPT kit, 18:38Z) CORRECT WITH FIXES; the s<d fix is applied in §1. Private. An arithmetic statement about multiplicity lattices, NOT a Hodge statement (Blocker 3 and Theorem C stand).
---
# Lemma P2: B_d² ⊂ Q·S̃_d for every d ≥ 3

## 0. Result
For every d ≥ 3:

> **Q·S̃_d = { v ∈ Q^{d−1} : Σ_a v_a·B₁(ta/d) = 0 for every unit t mod d }**, where B₁(x) = {x} − ½.
>
> Consequently rank S̃_d = d − 1 − φ(d)/2.

**Corollary P2.** Every surface generator b ∈ B_d² lies in Q·S̃_d.

- Proof: b = (a, b, c, e) satisfies Σ (t·xᵢ mod d) = 2d for every unit t. So Σ B₁(t·xᵢ/d) = 2 − 4·½ = 0.
- More generally, any tuple satisfying the weight condition Σ⟨t·xᵢ/d⟩ = n/2 for all units t (n = tuple length) lies in Q·S̃_d.

**With Lemma P1** (T(S̃_d) killed by 2): T(L_d) is a quotient of T(S̃_d), so it is elementary 2-torsion for every d ≥ 3 (and trivial at d = 2). In this joint v5 pack, Lemma P1 is proved in `UNIFIED-THEOREM-SIDE-REVIEW.md` (Theorem E Part 1, exact integral presentation + Tate H⁰(C₂, U_d°; σ), with freeness pinned to Kubert 1979 [K1] Theorem 1.8 / Theorem 4.14).

## 1. What S̃_d contains
Read off from the generator definition, as rebuilt in `handcheck_lib.S_tilde`. Take s = d (q = 1) and write points as x = a/d ∈ (1/d)Z/Z, x ≠ 0. S̃_d contains:
- (pairs) e_x + e_{−x} for x ≠ ½;
- (half) e_{1/2} when d is even;
- (distribution) Σ_{py=x} e_y + e_{−x} + [p=2]·e_{1/2}, for every prime p | d and every nonzero x ∈ (1/(d/p))Z/Z.
  - In the code: x = i/δ with δ = d/p and i ≢ 0 mod δ, so every such x occurs.
  - No entry is ever 0 mod d.

**Generators with s < d (fix from the outside check, 18:38Z).** They are the *same* relations. Take a generator at level s with q = d/s:
- Its pair, half and distribution vectors live on the points i/s ⊂ (1/d)Z/Z.
- A distribution relation at level s, Σ_{py=x} e_y + e_{−x} (+ e_{1/2}), uses the full set of p-th roots of x in Q/Z.
- That set lies in (1/s)Z/Z, so it is the same vector as the s = d relation for the same x.
- So S̃_d is exactly the span of the s = d generators.
This matters in both directions:
- the upper bound (§2) uses only these relations;
- the lower bound (§3) needs every generator killed by every f_t, and that now follows from §3's check of the s = d relations.

So Ann(S̃_d) ⊗ C ⊆ V_d, where V_d is the set of functions f on the nonzero points of (1/d)Z/Z such that:
- (i) f(−x) = −f(x);
- (ii) f(½) = 0;
- (iii) Σ_{py=x} f(y) = f(x) for every p | d and every x ≠ 0 with px-preimages in level d.

Equality holds in fact, and is all we use. Since (i) and (ii) hold, relation (iii) is the generator relation rewritten. Ann(S̃_d) ⊗ C and V_d are defined by the same rational linear equations, so their C-dimension is their Q-dimension.

## 2. Upper bound: dim V_d ≤ φ(d)/2
G = (Z/d)^× acts on V_d by (u·f)(x) = f(ux). The action preserves (i)–(iii), because multiplication by u commutes with negation and with multiplication by p. So V_d = ⊕_χ V_{d,χ}, where V_{d,χ} = {f : f(ux) = χ(u)f(x)}.

Fix χ, with conductor f_χ and primitive χ₀. The points of order m form one G-orbit, with stabilizer ker(G → (Z/m)^×). Hence for f ∈ V_{d,χ}:
- f vanishes on points of order m unless f_χ | m;
- otherwise f is determined by c_m := f(1/m).

**Even χ.** By (i), c_m = χ(−1)c_m = −c_m, so c_m = 0. So V_{d,χ} = 0.

**Odd χ** (f_χ ≥ 3). Apply (iii) at x = 1/m, for f_χ | m and m | d/p. The p-th roots are y = (1+km)/(pm), k = 0..p−1.
- **p | m.** All p roots have order pm and are u/(pm) with u ≡ 1 (mod m). Since f_χ | m, χ(u) = 1. So **c_m = p·c_{pm}**.
- **p ∤ m.** Exactly one root has order m. It is w/m with w ≡ p⁻¹ (mod m), so its value is χ̄₀(p)·c_m. The other p−1 roots have order pm and value c_{pm}. So **(1 − χ̄₀(p))·c_m = (p−1)·c_{pm}**.

**Counting solutions.** Index the unknowns c_m by exponent vectors (v_p(m))_p, with v_p(f_χ) ≤ v_p(m) ≤ v_p(d). The p-relations link the coordinates j and j+1 in direction p, and their coefficients depend only on j and p. So the system is ⋂_p ker(A_p ⊗ I), where A_p is a bidiagonal matrix of size L_p × (L_p+1) and L_p = v_p(d) − v_p(f_χ).
- The super-diagonal entry of A_p is −p or −(p−1), never 0. So A_p has full row rank and dim ker A_p = 1.
- Hence ⋂_p ker(A_p ⊗ I) = ⊗_p ker A_p, which has dimension 1.
- We used only some of the relations, so **dim V_{d,χ} ≤ 1** for odd χ.

Summing over χ: dim V_d ≤ #{odd χ mod d} = φ(d)/2.

(Note: c_m need not be determined by c_d. At d = 14 with χ the quadratic character mod 7, χ(2) = 1 forces c₁₄ = 0 and leaves c₇ free. The kernel vector lives entirely at m = 7. Planted control C2 checks this case.)

## 3. Lower bound: the Bernoulli twists fill V_d
For each unit t, put f_t(x) = B₁(tx). Then f_t ∈ V_d:
- (i) B₁(−y) = −B₁(y) for y ∉ Z.
- (ii) B₁(½) = 0.
- (iii) The multiplication formula Σ_{k<p} B₁(z + k/p) = B₁(pz), together with y ↦ ty being a bijection from p-th roots of x to p-th roots of tx (gcd(t, p) = 1).

For odd χ, put g_χ = Σ_t χ̄(t) f_t ∈ V_{d,χ}. Evaluate at x = 1/f_χ, which is a nonzero point of level d:

  g_χ(1/f_χ) = (φ(d)/φ(f_χ)) · Σ_{u ∈ (Z/f_χ)^×} χ̄₀(u) B₁(u/f_χ) = (φ(d)/φ(f_χ)) · B_{1,χ̄₀} ≠ 0.

So span{f_t} meets every odd isotypic part, and dim span{f_t} ≥ φ(d)/2.

## 4. Conclusion
- §2 and §3 give: Ann(S̃_d) ⊗ C = V_d = span_C{f_t}, of dimension φ(d)/2.
- Taking the orthogonal complement gives Q·S̃_d = {v : ⟨v, f_t⟩ = 0 ∀t}. ∎
- **CITED input:** B_{1,ψ} ≠ 0 for every odd primitive Dirichlet character ψ. This is classical: B_{1,ψ} = −L(0,ψ), and by the functional equation L(0,ψ) ≠ 0 is equivalent to L(1,ψ̄) ≠ 0 (e.g. Washington, *Introduction to Cyclotomic Fields*, Ch. 4). No other outside fact is used.
- **Relation to the literature:** this is the odd part of the classical rank computation for the universal ordinary distribution (Kubert; Sinnott), and it matches Shioda–Aoki's weight condition for Fermat varieties. No priority is claimed. The proof is written out so the GCY verifier does not depend on a citation for P2.

## 5. Checks (COMPUTED, exact; `p2_dims.py`, `p2_controls.py`)
- For d = 3..130 (`p2_dims_3_60.out`, `p2_dims_61_130.out`):
  - dim Ann(S̃_d) = φ(d)/2 = rank of the twist functionals;
  - every twist kills every generator of S̃_d and B_d²;
  - rank L_d = rank S̃_d.
  - Result: 0 mismatches on 3..130.
- **Planted controls (5/5 caught):**
  - C1 (×3): a sum-2d tuple that fails the weight condition leaves Q·S̃_d, at d = 35, 55, 110.
  - C2: the d = 14 Euler-factor function lies in Ann(S̃) and in the twist span.
  - C3: one perturbed generator is detected by a twist functional.

## 6. Scope
- P2 is about multiplicity vectors only.
- Tuple concatenation is not scalar multiplication in cohomology. So nothing here says a Hodge class is algebraic, and nothing here touches the Hodge conjecture.
- Combined with Lemma P1 in `UNIFIED-THEOREM-SIDE-REVIEW.md` (Theorem E Part 1, exact integral presentation + Tate H⁰(C₂, U_d°; σ), pinned to Kubert 1979 [K1]), this establishes that T(L_d) is unconditionally elementary 2-torsion for every integer d ≥ 2.

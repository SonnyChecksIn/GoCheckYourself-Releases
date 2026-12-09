# Side Review v5.0.7 — Joint Unconditional All-Degree Hodge 2-Torsion Arithmetic Multiplicity Lattice Theorem (P1 + P2 + R3-B)

The word "Unconditional" in this document's title and theorem statements applies strictly to the **arithmetic multiplicity-lattice result only** (`PROVED` / `COMPUTED`, all degrees $d \ge 2$); geometric Hodge closure on $X_d^4$ (`Theorem C` / Blocker 3) remains **`OPEN`**.

- **Date (UTC):** `2026-12-08` *(v5.0.7 Release version; verification hardening; mathematical theorems, preregistration, certificates, and archived replay logs unchanged)*
- **Seats:** Horizon Gemini (`P1`, `E1–E5`, `P_660` certificates, packaging, `v5.0.5`–`v5.0.7` verification hardening) + Claude Lead (`P2-PROOF-v0.md` v0.1, `R3-B` stdlib binary-rank completeness `binrank_verify.py`) + Nightwatch Gemini (`v5.0.4` `B13-R11` + `HODGE-R16-01..03` hardening).
- **Status:** Release version (`v5.0.7`, `publication_authorized: true`, release date `2026-12-08`, applying `B13-R13` / `HODGE-R18-01` on top of `B13-R12-5`, `HODGE-R17-B12-5`, `B13-R12`, `HODGE-R17-01..02`, `B13-R11`, `HODGE-R16-01..03`, `B13-R10`, `HODGE-R15-01..07`, `B13-R1..R7`, `B13-R9`, and Batch 12A Q1 fixes `HODGE-R12-01..02`; zero PII).
- **Evidence Labels:** `PROVED` (complete proof given), `COMPUTED` (exact integer `python-flint` / stdlib `int`/`Fraction`, zero floats; replayed by included verifiers), `CITED` (primary-source bibliographic pin), `CONJECTURED`, `OPEN`.
- **Sealed prediction anchors (NEVER edited):**
  - `2026-12-07-bridges/PREDICTIONS-SEALED.md` SHA-256 = `dbb9891db762cd015f6276fe306be930ccc42902585d05809b8bfc9dc231f57f`
  - `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 = `f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2` (verified byte-identical pre- and post-run; chronology is author-recorded, with no external timestamp).

---

## Closure Header (Mapping ChatGPT Batch R2 Findings `Q1-R01..R03`, `Q1-F5`, `Q2-R04..R05`, `R3-B`)

1. **`Q1-R01 / Q1-R02` (Primary-source Kubert 1979 pinning & notation dictionary):** FIXED in Section 2 (`Theorem E`, Part 1). Authenticated directly against the 1979 *Bull. Soc. Math. France* PDFs:
   - **[K1]** D. S. Kubert, *The universal ordinary distribution*, Bull. Soc. Math. France **107** (1979), 179–202, DOI `10.24033/bsmf.1891` — **Theorem 1.8** (p. 183), **Theorem 4.14(i),(iii)** (p. 199), **Corollary 4.15(iii)** (pp. 199–200).
   - **[K2]** D. S. Kubert, *The $\mathbb{Z}/2\mathbb{Z}$ cohomology of the universal ordinary distribution*, Bull. Soc. Math. France **107** (1979), 203–224, DOI `10.24033/bsmf.1892` — **Theorem 2.16** (p. 211, for odd $d > 1$ or $4 \mid d$) and **Corollary 5.5(i)–(ii)** (p. 222, for $d = 2$ and $d = 2M$ with $M > 1$ odd).
   - Explicit proof that our finite-level prime-step relations $K_d^{\mathrm{full}}$ equal Kubert's $D^1(d)$ (eq. `(1.2)`, p. 182), explicit zero-residue decoupling $U^1(d) = \mathbb{Z}e_0 \oplus U_d^{\circ}$, exact authentication of $2^{g(d)-1} - 1$ for $d \ge 3$ and the sole exception $d = 2$ (where $g(2) = 0$ and $T(\tilde{S}_2) = 0$), with zero priority claim on the classical formula.
2. **`Q1-R03` (Synchronize all P1 / P2 status lines):** FIXED across `UNIFIED-THEOREM-SIDE-REVIEW.md`, `P2-PROOF-v0.md`, and `B2-SYMMETRY-AND-EXTINCTION.md`. Both **Lemma P1** (`Theorem E` Part 1, modulo `CITED` [K1] freeness) and **Lemma P2** (`P2-PROOF-v0.md` v0.1 with the `s < d` fix, modulo `CITED` $B_{1,\psi} \ne 0$) are **PROVED**, yielding the **unconditional all-degree elementary 2-torsion theorem** for every $d \ge 2$ (`Theorem E` Part 2).
3. **`Q1-F5` (Tuple weight sums with multiplicities):** FIXED in Section 1 and Theorem E Part 2 — all weight sums are written over indexed tuples **with multiplicities**, $\sum_{j=1}^4 \{t a_j/d\} = 2$ for $(a_1, a_2, a_3, a_4)$ (never set notation over distinct residues).
4. **`Q2-R04` (Missing primitive certificate is FATAL):** FIXED in `verify_side_review.py` — missing `p660_exact_certificates.json` (or missing `primitive_class_P660` / `sources`) now triggers a fatal non-zero exit (`VERIFICATION_FAILED`).
5. **`Q2-R05` (Include `verify_e1_e5_exact.py` and full receipts):** FIXED — this bundle contains `verify_e1_e5_exact.py`, its fresh replay output receipt `verify_e1_e5_exact.out`, `E4-E5-REPAIR-LOG.md`, plus Claude's `P2` scripts/receipts (`handcheck_lib.py`, `p2_dims.py`, `p2_controls.py`, `p2_dims_3_60.out`, `p2_dims_61_130.out`, `p2_controls.out`).
6. **`R3-B` (Stdlib binary-rank completeness route for $P_{660}$):** INCLUDED (`binrank_verify.py`, `binrank_verify.out`, `binrank_result.json`) — pure Python stdlib (zero FLINT), environment-dependent runtime (`~8s` on a local Linux workstation; slower or CPU-constrained sandboxed environments can exceed `200s` at `d = 660`, closing `HODGE-R12-01`), certifies in our own verified run (`binrank_verify.out`) that the 4 listed maximal-proper-divisor source basis vectors span ALL source torsion at `60, 132, 220, 330`, that $\dim_{\mathbb{F}_2} P_{660} = 1$ exactly (modulo Theorem E exponent 2; lower bound $\ge 1$ holds unconditionally via `phi_prim`), and catches `5/5` planted faults. Per `HODGE-R12-02`, independent referee replay completed `d ∈ {60, 132, 220, 330}` before a `200s` timeout at `d = 660`, so degree-660 binary-rank completeness is recorded as our own verified run and is not claimed as independently reproduced in full by the Batch 12A referee. `E5` remains recorded honestly as a **MISS**.
7. **Exploratory items (`Q1-R04..07`) & geometric wall (`Theorem C`):** Exploratory directions are placed strictly in Section 4 (`OPEN`, not claimed). Strict separation between arithmetic multiplicity lattices and geometric Hodge algebraicity on $X_d^4$ stands unchanged (`Theorem C`).

---

## 1. Exact Mathematical Objects & Definitions

Fix an integer $d \ge 2$. Let $\tilde{A}_d := \mathbb{Z}[\mathbb{Z}/d\mathbb{Z}]$ be the free abelian group on $\{e_a : a \in \mathbb{Z}/d\mathbb{Z}\}$, and define the **punctured ambient module**
$$A_d \;:=\; \tilde{A}_d / \mathbb{Z} e_0 \;\cong\; \mathbb{Z}^{d-1}$$
with standard basis $\{e_1, \dots, e_{d-1}\}$ and the convention $e_0 := 0$ in $A_d$. For an ordered tuple $\alpha = (a_1, \dots, a_n)$ of nonzero residues mod $d$ (allowing repeated entries), define its multiplicity vector $v_d(\alpha) := \sum_{j=1}^n e_{a_j} \in A_d$.

1. **Shioda–Katsura inductive generators $\tilde{S}_d \subset A_d$ (corrected odd-pair bound):**
   For every divisor $s \mid d$ ($s \ge 2$) with scale $q = d/s$:
   - `D_pair`: $e_{iq} + e_{(s-i)q}$ for $1 \le i < s/2$ (implemented as `range(1, (s + 1) // 2)`).
   - `D_half`: $e_{(s/2)q}$ when $2 \mid s$.
   - `S(p, i)` (written $R(s, p, i)$): for every prime $p \mid s$ ($\delta = s/p$) and every $1 \le i < s$ with $\delta \nmid i$,
     $$R(s, p, i) \;:=\; \sum_{r=0}^{p-1} e_{((i + r\delta) \bmod s)\,q} + e_{((-pi)\bmod s)\,q} + \mathbf{1}_{p=2}\, e_{(s/2)q}.$$
2. **Surface Hodge $(1,1)$ generators $B_d^2 \subset A_d$ (weight sum over tuples with multiplicities — `Q1-F5`):**
   All multiplicity vectors $v_d(a_1, a_2, a_3, a_4) = \sum_{j=1}^4 e_{a_j}$ for ordered $4$-tuples $(a_1, a_2, a_3, a_4)$ satisfying $1 \le a_1 \le a_2 \le a_3 \le a_4 \le d-1$, $a_1 \le \lfloor d/2 \rfloor$, $a_j + a_k \ne d$ for all $1 \le j < k \le 4$, and the **multiplicity-counted** weight condition
   $$\sum_{j=1}^{4} \left\{\frac{t a_j}{d}\right\} \;=\; 2 \qquad \forall\, t \in (\mathbb{Z}/d\mathbb{Z})^\times.$$
3. **Integral lattice & saturation torsion quotient:**
   $$L_d := \operatorname{span}_{\mathbb{Z}}(\tilde{S}_d \cup B_d^2), \qquad L_d^{\mathrm{sat}} := (\mathbb{Q}L_d) \cap A_d, \qquad T(L_d) := L_d^{\mathrm{sat}} / L_d,$$
   and similarly $T(\tilde{S}_d) := \tilde{S}_d^{\mathrm{sat}} / \tilde{S}_d = \operatorname{Tors}(A_d / \tilde{S}_d)$.
4. **Degree-lift map:** $J_k \colon A_d \to A_{kd}$, $J_k(e_a) := e_{ka}$ ($k \ge 1$).

---

## 2. Formal Statements & Complete Proofs

### Theorem A — Degree-Lift Functoriality (`PROVED`, all $d \ge 2$, $k \ge 1$)
For every $d \ge 2$ and $k, \ell \ge 1$:
1. $J_k(\tilde{S}_d) \subseteq \tilde{S}_{kd}$ and $J_k(B_d^2) \subseteq B_{kd}^2$, hence $J_k(L_d) \subseteq L_{kd}$ and $J_k(L_d^{\mathrm{sat}}) \subseteq L_{kd}^{\mathrm{sat}}$.
2. $J_k$ induces a canonical homomorphism $\overline{J}_k \colon T(L_d) \to T(L_{kd})$, satisfying $\overline{J}_1 = \mathrm{id}$ and $\overline{J}_\ell \circ \overline{J}_k = \overline{J}_{\ell k}$. Thus $\mathcal{T} \colon d \mapsto T(L_d)$ is a covariant functor from $(\mathbb{Z}_{\ge 2}, \mid)$ to finite abelian groups.

*Proof.* Every $g \in \tilde{S}_d$ arises from a divisor $s \mid d$ with scale $q = d/s$ and coordinates $rq$; since $s \mid kd$ with scale $q' = kq$ and $k(rq) = rq' < kd$, $J_k(g)$ is the corresponding generator of $\tilde{S}_{kd}$. Every $(a_1, a_2, a_3, a_4) \in B_d^2$ maps to $(k a_1, k a_2, k a_3, k a_4)$ with no pairwise sum equal to $kd$, and for every $t \in (\mathbb{Z}/kd\mathbb{Z})^\times$, $\gcd(t, d) = 1$ and $\sum_{j=1}^4 \{t(k a_j)/(kd)\} = \sum_{j=1}^4 \{t a_j/d\} = 2$. Linearity yields $\overline{J}_k$ and $\overline{J}_\ell \circ \overline{J}_k = \overline{J}_{\ell k}$. $\blacksquare$

---

### Theorem B — Order-2 Certificate Duality (`PROVED`)
Fix $d \ge 2$ and $w \in A_d$.
1. **($\Leftarrow$, unconditional):** If $2w \in L_d$ and there exists $\varphi \in \mathbb{F}_2^{d-1}$ with $\varphi \cdot g \equiv 0 \pmod 2$ for all $g \in \tilde{S}_d \cup B_d^2$ and $\varphi \cdot w \equiv 1 \pmod 2$, then $[w] \in T(L_d)$ has exact order $2$.
2. **($\Rightarrow$, conditional on no $4$-torsion — discharged for ALL $d \ge 2$ by Theorem E below):** Assume $T(L_d)$ has no element of order $4$. If $[w] \in T(L_d)$ has exact order $2$, then $2w \in L_d$ and there exists $\varphi \in \mathbb{F}_2^{d-1}$ annihilating $L_d \bmod 2$ with $\varphi \cdot w \equiv 1 \pmod 2$. (For general lattices without the no-$4$-torsion hypothesis, $(\Rightarrow)$ fails: $L = \operatorname{diag}(4,1) \subset \mathbb{Z}^2$, $w = (2,0)$.)

*Proof.* (1) $\varphi \cdot L_d \equiv 0$ and $\varphi \cdot w \equiv 1 \pmod 2$ force $w \notin L_d$; with $2w \in L_d$, $\mathrm{ord}([w]) = 2$. (2) If $w - \ell = 2u$ ($\ell \in L_d$), then $4u = 2w - 2\ell \in L_d$ gives an element $[u]$ of order $4$, contradicting the hypothesis; $\mathbb{F}_2$-linear duality yields $\varphi$. $\blacksquare$

---

### Theorem C — Arithmetic-to-Geometric Scope Boundary (Blocker 3)
The arithmetic identity $2 v_d(\alpha) \in L_d$ in $A_d$ does **not**, by the argument provided here, establish $\mathbb{Q}$-algebraicity of $[\alpha] \in H^{2,2}(X_d^4, \mathbb{Q})$: vector addition in $A_d$ corresponds to tuple concatenation / Fermat join (sending a fourfold $6$-tuple $\alpha$ to a $10$-fold $12$-tuple $\alpha \star \alpha$), not cohomological scalar multiplication in $H^{2,2}(X_d^4, \mathbb{Q})$. This is a scope boundary on what the arithmetic theorem establishes, not a proved general non-implication or proof of geometric non-algebraicity; strict separation between arithmetic lattice torsion and geometric Hodge closure on $X_d^4$ is maintained throughout (`OPEN`). $\blacksquare$

---

### Theorem D — Upward Closure of Extinction Sets & Kernel Composition (`PROVED`)
For any nonzero $[w] \in T(L_d)$, set $E_d(w) := \{k \ge 1 : \overline{J}_k([w]) = 0 \in T(L_{kd})\}$ and $K_{d, k} := \ker(\overline{J}_k \colon T(L_d) \to T(L_{kd}))$.
1. **Upward closure:** $k \in E_d(w) \implies k\ell \in E_d(w)$ for all $k, \ell \ge 1$ (since $\overline{J}_{k\ell} = \overline{J}_\ell \circ \overline{J}_k$).
2. **Kernel composition exact sequence:** Writing $f = \overline{J}_k$ and $g = \overline{J}_\ell$,
   $$0 \longrightarrow \ker(f) \longrightarrow \ker(g \circ f) \xrightarrow{\;\;f\;\;} \operatorname{im}(f) \cap \ker(g) \longrightarrow 0.$$
   Delayed extinction ($k \notin E_d(w)$ while $k\ell \in E_d(w)$) occurs iff $f([w]) \in (\operatorname{im} f \cap \ker g) \setminus \{0\}$. $\blacksquare$

---

### Theorem E — Unconditional All-Degree Elementary 2-Torsion Classification (`PROVED` via Joint P1 + P2; two classical `CITED` inputs)

Fix any integer $d \ge 2$. Define the negation involution $\sigma$ on $\tilde{A}_d = \mathbb{Z}[\mathbb{Z}/d\mathbb{Z}]$ and $A_d = \tilde{A}_d / \mathbb{Z}e_0$ by $\sigma(e_a) := e_{-a \bmod d}$ (fixing $e_0$, and fixing $e_{d/2}$ when $2 \mid d$). Let $N := 1 + \sigma$. Define the effective prime count
$$g(d) \;:=\; \begin{cases} \omega(d/2) & \text{if } d \equiv 2 \pmod 4, \\ \omega(d) & \text{otherwise.} \end{cases}$$
Note that $g(d) \ge 1$ for every $d \ge 3$, while $g(2) = \omega(1) = 0$ is the unique exception.

Define the prime-step distribution relations in $\tilde{A}_d$:
$$\tilde{\Delta}(d, p, x) \;:=\; \sum_{r=0}^{p-1} e_{(x + r(d/p)) \bmod d} \;-\; e_{(px) \bmod d} \qquad (p \mid d\text{ prime},\; x \in \mathbb{Z}/d\mathbb{Z}),$$
let $K_d^{\mathrm{full}} := \operatorname{span}_{\mathbb{Z}}\{\tilde{\Delta}(d, p, x)\} \subset \tilde{A}_d$, let $K_d \subset A_d$ be its image modulo $\mathbb{Z}e_0$, and set $U_d^{\mathrm{full}} := \tilde{A}_d / K_d^{\mathrm{full}}$ and $U_d^{\circ} := A_d / K_d$. Let $D_{\mathrm{pair}} := \operatorname{span}_{\mathbb{Z}}\{e_a + e_{d-a} : 1 \le a < d/2\} \subset A_d$ and $D_{\mathrm{half}} := \mathbb{Z}e_{d/2}$ if $2 \mid d$ (else $\{0\}$).

#### Primary-Source Kubert (1979) Notation Dictionary (`Q1-R01 / Q1-R02`, `CITED` — Zero Priority Claim)
Specializing Kubert's dimension parameter to $k = 1$ and level to $N = d$:
- **[K1]** D. S. Kubert, *The universal ordinary distribution*, Bull. Soc. Math. France **107** (1979), 179–202, DOI `10.24033/bsmf.1891`.
- **[K2]** D. S. Kubert, *The $\mathbb{Z}/2\mathbb{Z}$ cohomology of the universal ordinary distribution*, Bull. Soc. Math. France **107** (1979), 203–224, DOI `10.24033/bsmf.1892`.

| Object in this bundle | Object in Kubert [K1]/[K2] ($k = 1$, $N = d$) | Reference |
|---|---|---|
| $\tilde{A}_d = \mathbb{Z}[\mathbb{Z}/d\mathbb{Z}]$, basis $e_a$ | $F^1(d) = \mathbb{Z}[\frac{1}{d}\mathbb{Z}/\mathbb{Z}]$, basis $(a/d)$ via $a \leftrightarrow a/d$ | [K1] §1, p. 182, eq. `(1.1)` |
| $K_d^{\mathrm{full}} = \operatorname{span}_{\mathbb{Z}}\{\tilde{\Delta}(d,p,x)\}$ | Finite-level distribution subgroup $D^1(d)$ generated by $\sum_{Mb=a}(b) - (a)$ ($M \mid d$, $a \in \frac{M}{d}\mathbb{Z}/\mathbb{Z}$) | [K1] §1, p. 182, eq. `(1.2)` (equivalence proved below) |
| $U_d^{\mathrm{full}} = \tilde{A}_d / K_d^{\mathrm{full}}$ | $U^1(d) = F^1(d)/D^1_d = F^1(d)/D^1(d)$ | [K1] Thm 1.8 (p. 183), Thm 4.14(i),(iii) (p. 199) |
| $\sigma \colon e_a \mapsto e_{-a}$ | Sign involution $-\mathrm{id}$ on $\frac{1}{d}\mathbb{Z}/\mathbb{Z}$ | [K1] p. 199; [K2] p. 204 |
| $U_d^{\mathrm{full}} / N U_d^{\mathrm{full}}$ | Odd quotient $U^1_-(d) = U^1(d) / \langle (x) + (-x)\rangle$ | [K1] Cor 4.15(iii) (pp. 199–200) |
| $\hat{H}^0(C_2, U_d^{\mathrm{full}}; \sigma)$ | $H^0(\pm\mathrm{id}, U^1(d))$ | [K2] Thm 2.16 (p. 211), Cor 5.5(i)–(ii) (p. 222) |

*Proof that $K_d^{\mathrm{full}} = D^1(d)$ (`PROVED`):* Under $a \leftrightarrow a/d$, Kubert's relation `(1.2)` for a prime divisor $M = p \mid d$ and $a = px/d$ is $\sum_{r=0}^{p-1} (x/d + r/p) - (px/d)$, which is identically $\tilde{\Delta}(d, p, x) \in K_d^{\mathrm{full}}$. Conversely, for any composite divisor $M = M_1 p \mid d$ ($p$ prime) and $a \in \frac{M}{d}\mathbb{Z}/\mathbb{Z}$, writing $c = pb$ yields the telescoping identity
$$\sum_{M_1 p b = a} (b) - (a) \;=\; \sum_{M_1 c = a}\!\left(\sum_{pb = c} (b) - (c)\right) + \left(\sum_{M_1 c = a} (c) - (a)\right).$$
By induction on the number of prime factors of $M$ (counted with multiplicity), every generator `(1.2)` lies in $K_d^{\mathrm{full}}$. Hence $K_d^{\mathrm{full}} = D^1(d)$ identically inside $\tilde{A}_d = F^1(d)$. By [K1] **Theorem 4.14(iii)** (p. 199), $D^1(d) = D^1_d := F^1(d) \cap D^1$, so $U_d^{\mathrm{full}} = U^1(d)$, and by [K1] **Theorem 1.8(i)–(ii)** (p. 183) and **Theorem 4.14(i)** (p. 199), $U_d^{\mathrm{full}}$ is a **free $\mathbb{Z}$-module of rank $|Z_1^*(d)| = \varphi(d)$**.

#### Part 1 — Lemma P1: Exact Integral Presentation, Tate $\hat{H}^0$, and Exact Rank of $T(\tilde{S}_d)$ (`PROVED` + `CITED` [K1]/[K2])
For every $d \ge 2$:
1. **Zero-residue decoupling ($U^1(d) = \mathbb{Z}e_0 \oplus U_d^{\circ}$):** For every prime $p \mid d$ and $x \in \mathbb{Z}/d\mathbb{Z}$, $e_0$ has coefficient **$0$** in $\tilde{\Delta}(d, p, x)$: if $px \equiv 0 \pmod d$, the unique $r_0$ with $x + r_0(d/p) \equiv 0$ contributes $+e_0$ cancelling $-e_{px} = -e_0$, leaving $\sum_{r=1}^{p-1} e_{r(d/p)}$; if $px \not\equiv 0 \pmod d$, $e_0$ does not appear. Thus $K_d^{\mathrm{full}} = K_d \subset \bigoplus_{a=1}^{d-1}\mathbb{Z}e_a$, giving a canonical $\sigma$-equivariant direct-sum splitting
   $$U^1(d) \;=\; U_d^{\mathrm{full}} \;=\; \mathbb{Z}e_0 \;\oplus\; U_d^{\circ}, \qquad \sigma(e_0) = e_0.$$
   By [K1] Theorem 1.8 / Theorem 4.14(i) (`CITED`), $U^1(d)$ is free abelian of rank $\varphi(d)$, so $U_d^{\circ}$ is **free abelian of rank $\varphi(d) - 1$** for all $d \ge 2$.
2. **Half fixed point lies inside $K_d$:** Whenever $2 \mid d$, $\tilde{\Delta}(d, 2, 0) = e_{d/2} \in K_d$, so $D_{\mathrm{half}} \subseteq K_d$.
3. **Exact subgroup equality $\tilde{S}_d = K_d + D_{\mathrm{pair}} = K_d + D_{\mathrm{pair}} + D_{\mathrm{half}}$ inside $A_d$:**
   - Every sub-divisor `D_pair` generator ($s \mid d$, $q = d/s$, $1 \le i < s/2$) satisfies $e_{iq} + e_{(s-i)q} = e_{iq} + e_{d-iq} \in D_{\mathrm{pair}}$, and every `D_half` generator equals $e_{d/2} \in K_d$.
   - For every split generator $R(s, p, i)$ ($s \mid d$, $p \mid s$, $\delta = s/p$, $1 \le i < s$, $\delta \nmid i$), set $x := iq \bmod d$ ($px \not\equiv 0 \pmod d$); since $\delta q = d/p$,
     $$R(s, p, i) - \Delta(d, p, x) \;=\; \bigl(e_{-px} + e_{px}\bigr) + \mathbf{1}_{p=2}\, e_{d/2} \;\in\; D_{\mathrm{pair}} + D_{\mathrm{half}} \;\subseteq\; K_d + D_{\mathrm{pair}},$$
     (noting $e_{-px} + e_{px} \in D_{\mathrm{pair}}$ when $px \not\equiv d/2$, and $2e_{d/2} \in K_d$ when $px \equiv d/2$). Thus $\tilde{S}_d \subseteq K_d + D_{\mathrm{pair}}$.
   - Conversely, $D_{\mathrm{pair}}, D_{\mathrm{half}} \subseteq \tilde{S}_d$ (from $s = d$). For any $\Delta(d, p, x) \in K_d$: if $px \equiv 0 \pmod d$, $\Delta(d, p, x) = \sum_{r=1}^{p-1} e_{r(d/p)}$ equals $e_{d/2} \in D_{\mathrm{half}}$ ($p = 2$) or $\sum_{r=1}^{(p-1)/2}(e_{r(d/p)} + e_{(p-r)(d/p)}) \in D_{\mathrm{pair}}$ (odd $p$); if $px \not\equiv 0 \pmod d$, the same identity with $i = x \bmod d$ gives $\Delta(d, p, x) = R(d, p, i) - (e_{-px} + e_{px}) - \mathbf{1}_{p=2}e_{d/2} \in \tilde{S}_d$. Hence $\tilde{S}_d = K_d + D_{\mathrm{pair}}$ identically.
4. **Quotient by $N U_d^{\circ}$ and Tate $\hat{H}^0$:** Since $\sigma(\Delta(d, p, x)) = \Delta(d, p, -x)$, $\sigma$ descends to $U_d^{\circ}$, and the image of $D_{\mathrm{pair}}$ in $U_d^{\circ}$ equals $N U_d^{\circ}$ (as $N\bar{e}_{d-a} = N\bar{e}_a$ and $\bar{e}_{d/2} = 0$ in $U_d^{\circ}$). Thus $A_d / \tilde{S}_d \cong U_d^{\circ} / N U_d^{\circ}$. Because $U_d^{\circ}$ is torsion-free, $mu = Ny \implies m(\sigma u - u) = 0 \implies \sigma u = u$, and conversely $\sigma u = u \implies 2u = Nu$. Therefore:
   $$T(\tilde{S}_d) \;\cong\; \frac{(U_d^{\circ})^+}{N U_d^{\circ}} \;=\; \hat{H}^0(C_2, U_d^{\circ}; \sigma) \;=\; \hat{H}^1(C_2, U_d^{\circ}; -\sigma), \qquad 2 \cdot T(\tilde{S}_d) = 0$$
   (matching [K1] Corollary 4.15(iii), pp. 199–200, with the sign-twisted convention $\tau = -\sigma$; strictly distinct from the eigenspace-sum defect $M/(M^+ + M^-)$, as shown by $M = \mathbb{Z}$ with $\sigma = +1$ and $M = \mathbb{Z}[C_2]$).
5. **Exact $\mathbb{F}_2$-dimension of $T(\tilde{S}_d)$ and the $d = 2$ exception:** Because $U^1(d) = \mathbb{Z}e_0 \oplus U_d^{\circ}$ with $\hat{H}^0(C_2, \mathbb{Z}e_0; \sigma) \cong \mathbb{Z}/2\mathbb{Z}$, subtracting $1$ from Kubert [K2] (`CITED`, $k = 1$) gives:
   - **Odd $d > 1$ or $4 \mid d$** ([K2] **Theorem 2.16**, p. 211): $\dim_{\mathbb{F}_2} \hat{H}^0(\pm\mathrm{id}, U^1(d)) = 2^{\omega(d)-1} = 2^{g(d)-1} \implies \dim_{\mathbb{F}_2} T(\tilde{S}_d) = 2^{g(d)-1} - 1$.
   - **$d = 2M$ with $M > 1$ odd** ([K2] **Corollary 5.5(ii)**, p. 222, $k=1 \implies 2^1 - 1 = 1$): $\dim_{\mathbb{F}_2} \hat{H}^0(\pm\mathrm{id}, U^1(2M)) = 2^{\omega(M)-1} = 2^{g(d)-1} \implies \dim_{\mathbb{F}_2} T(\tilde{S}_d) = 2^{g(d)-1} - 1$.
   - **Exception $d = 2$** ([K2] **Corollary 5.5(i)**, p. 222): $\dim_{\mathbb{F}_2} \hat{H}^0(\pm\mathrm{id}, U^1(2)) = 1$ and $U_2^{\circ} = 0$, so $\dim_{\mathbb{F}_2} T(\tilde{S}_2) = 1 - 1 = 0$ ($T(\tilde{S}_2) = 0$). $\blacksquare$

#### Part 2 — Lemma P2 & Unconditional All-Degree Theorem for $T(L_d)$ (`PROVED` via `P2-PROOF-v0.md` v0.1 + Part 1; `CITED` $B_{1,\psi} \ne 0$)
By **Lemma P2** (Claude Lead, `P2-PROOF-v0.md` v0.1, included in this bundle; using only the classical nonvanishing $B_{1,\psi} \ne 0$ for odd primitive Dirichlet characters $\psi$, `CITED`):
- For every $d \ge 3$,
  $$\mathbb{Q}\tilde{S}_d \;=\; \left\{v \in \mathbb{Q}^{d-1} : \sum_{a=1}^{d-1} v_a B_1\!\left(\frac{ta}{d}\right) = 0 \;\;\forall\, t \in (\mathbb{Z}/d\mathbb{Z})^\times\right\}, \qquad \operatorname{rank}_{\mathbb{Q}} \tilde{S}_d = d - 1 - \frac{\varphi(d)}{2}.$$
- Every multiplicity vector $v_d(a_1, \dots, a_n)$ meeting the multiplicity-counted weight condition $\sum_{j=1}^n \{t a_j/d\} = n/2$ for all $t \in (\mathbb{Z}/d\mathbb{Z})^\times$ satisfies $\sum_{j=1}^n B_1(t a_j/d) = n/2 - n/2 = 0$, hence lies in $\mathbb{Q}\tilde{S}_d$. In particular, **$B_d^2 \subseteq \mathbb{Q}\tilde{S}_d$ for every $d \ge 3$** (and $B_2^2 = \emptyset \subseteq \mathbb{Q}\tilde{S}_2$ at $d = 2$).

**Corollary (Unconditional All-Degree Elementary 2-Torsion Theorem — `PROVED`, every $d \ge 2$):**
For **every** integer $d \ge 2$, $\tilde{S}_d \subseteq L_d \subseteq \tilde{S}_d^{\mathrm{sat}} = L_d^{\mathrm{sat}}$, and therefore:
1. $T(L_d) \;=\; L_d^{\mathrm{sat}} / L_d \;\cong\; \dfrac{T(\tilde{S}_d)}{L_d / \tilde{S}_d} \;\cong\; (\mathbb{Z}/2\mathbb{Z})^{t(d)}$, with $t(2) = 0$ and $0 \le t(d) \le 2^{g(d)-1} - 1$ for all $d \ge 3$.
2. **Zero odd-prime torsion and zero $4$-torsion exist at ANY degree $d \ge 2$.** Consequently, **Theorem B's $\mathbb{F}_2$-dual equivalence holds unconditionally for every $d \ge 2$**.
3. Every multiplicity vector $v$ meeting the Hodge weight condition $\sum_{j=1}^n \{t a_j/d\} = n/2$ (with multiplicities) lies in $\tilde{S}_d^{\mathrm{sat}}$, hence satisfies **$2v \in \tilde{S}_d \subseteq L_d$ for every $d \ge 2$**. *(Strictly arithmetic; geometric Hodge closure on $X_d^4$ remains `OPEN` per Theorem C.)* $\blacksquare$

---

### Theorem F — Primitive Quotient Reduction to Maximal Proper Divisors (`PROVED`, all $d \ge 2$)
Defining $P_d := T(L_d) / \sum_{q \mid d,\, 2 \le q < d} \operatorname{im}(\overline{J}_{d/q})$, factorization $\overline{J}_{d/q} = \overline{J}_p \circ \overline{J}_{(d/p)/q}$ gives
$$P_d \;=\; \frac{T(L_d)}{\displaystyle\sum_{\substack{p \mid d\text{ prime} \\ d/p \ge 2}} \operatorname{im}\!\bigl(\overline{J}_p \colon T(L_{d/p}) \to T(L_d)\bigr)}.$$
*(Terminology guard: "primitive" strictly means nonzero in the algebraic quotient $P_d$; no canonical representative, splitting, or geometric cohomological degree is claimed.)* $\blacksquare$

---

## 3. Computational Verification Scopes (`COMPUTED`, Replayed in `v5.0.7` & Archived Receipts)

The sole supported offline verification entrypoint is `python3 -B -O -I -S verify.py` (with optional `python3 -B -O -I -S verify.py --replay-binary`), requiring both exit `0` and the exact final receipt line `ALL_HODGE_V507_CHECKS_PASS` (preceded by `INTERPRETER: <ver> <exe> flags=<I,S,B[,O]>`). Because `verify.py` cannot authenticate itself, obtain the archive SHA-256 digest from a trusted channel (Zenodo record or sidecar `hodge-unified-2torsion-side-review-v5.0.7.zip.sha256`) before unpacking. Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (together with `-I`); missing `-I` or `-S` exits with code `3` and prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`. Using pure Python 3 stdlib with `0` AST `assert`s across all 7 `.py` files, `verify.py` checks `sys.flags.isolated == 1` and `sys.flags.no_site == 1` at entry (`B13-R13`), keeps `_trusted_start()` (`B13-R12`) to re-exec into `-I -S -B` with `PYTHON*` scrubbed and `GCY_TRUSTED_START` preset guard, strips package paths and `''` from `sys.path` before any non-`sys`/`os` import (`B13-R11`), verifies exact directory/file inventories (`PINNED_DIRS = frozenset()`), `st_nlink == 1`, symlink/non-regular object rejection via downward `os.lstat`, strict canonical `SHA256SUMS.txt` grammar (`B13-R10.3`), and hardcoded `PINNED_FILE_SHA256` pins BEFORE loading `verify_side_review.py` via `importlib.util.spec_from_file_location`, then enforces recursive closed nested JSON schemas with exact `type(x) is int`, full-line anchored archived `.out` grammar & JSON field parity (`B13-R10.5`), and 20 isolated R2/R15/R11/R12/R13 non-vacuity kill and environment controls (19 on platforms without `mkfifo`). Every subordinate `.py` file refuses direct `__main__` execution with exit code 2 before any imports (`B13-R10.1`). Authentication is by content pins; the path used to reach the package root (including any symlinked alias of the root or its parent folders) is not authenticated. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Verification evidence is separated strictly into three scopes:

1. **Root pure-stdlib certificate replay (`python3 -B -O -I -S verify.py`, default):**
   - Verifies pre- and post-run `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 (sealed file unchanged; chronology is author-recorded, with no external timestamp), the 33-term constructive certificate `cert_2w110_in_S110.json`, all `11` pinned $\mathbb{F}_2$ dual certificates (`W_70`, `W_110`, `W_114`), and **mandatorily** verifies all source basis upper/lower certificates and `u_prim` upper/lower certificates in `p660_exact_certificates.json` (`Q2-R04`: missing file is **FATAL**), establishing the unconditional lower bound $\dim_{\mathbb{F}_2} P_{660} \ge 1$.
2. **Authenticated optional fast pure-stdlib binary-rank completeness replay (`python3 -B -O -I -S verify.py --replay-binary`):**
   - Runs after the exact same full trust-root preflight and recursive JSON schema checks; uses exact packed-integer meet-in-the-middle $B_d^2$ enumeration and bit-vector $\mathbb{F}_2$ elimination across `d ∈ {60, 132, 220, 330, 660}` to recompute $\mathbb{F}_2$ ranks `(51, 110, 177, 288, 576)`, generator counts `(844, 1120, 1694, 3566, 8758)`, exact integer Lemma P2 membership (`in_QL`), source basis completeness (`rank_F2(L_q + basis) = rQ(q)`), `rank_aug = 578`, `inherited_dim = 2`, `primitive_dim = 1`, `rank_after_u = 579`, and `5/5` binary-rank planted controls (observed workstation runtime `~0.6s`, environment-dependent benchmark).
   - **Dependency boundary:** In `--replay-binary`, $r_{\mathbb{Q}}(d) = d - 1 - \varphi(d)/2$ and `in_QL` rely on Lemma P2, and $\dim_{\mathbb{F}_2} T(L_d) = r_{\mathbb{Q}}(d) - r_2(d)$ plus source completeness rely on Lemma P1 / Theorem E (exponent 2, no 4-torsion). `--replay-binary` does not run the two archived large-prime rank passes or FLINT HNF/SNF.
3. **Archived historical FLINT & legacy script receipts (preserved read-only; direct script execution refused with exit 2 per `B13-R10.1`):**
   - **Historical `binrank_verify.py` / `binrank_verify.out` (`R3-B`):** Archived pure-stdlib run confirming ranks mod two large primes (`1000003`, `998244353`) agree with $r_{\mathbb{Q}}(d) = (51, 111, 179, 289, 579)$ alongside $\mathbb{F}_2$-ranks `(51, 110, 177, 288, 576)` and `5/5` planted faults. *(Historical scope note, `HODGE-R12-01` / `HODGE-R12-02`: the legacy `O(d^3)` script runtime is environment-dependent — `~8s` on a local workstation and `>200s` in constrained sandboxes, where the Batch 12A referee timed out at `d = 660`; the Batch 4 referee independently reproduced all binary ranks through `d = 660` via meet-in-the-middle in `0.579s`, now exposed via `verify.py --replay-binary`, while the two large-prime passes remain archived receipts.)*
   - **Historical FLINT P2 receipts (`p2_controls.py` / `p2_controls.out`, `p2_dims.py` / `p2_dims_3_60.out` / `p2_dims_61_130.out`, `handcheck_lib.py`):** `0` mismatches on `d = 3..130` and `5/5` planted controls caught.
   - **Historical FLINT HNF/SNF receipt (`verify_e1_e5_exact.py` / `verify_e1_e5_exact.out` / `E4-E5-REPAIR-LOG.md`):** Records **E1/E2 (`HIT`)** explicit source cyclicity + exact FLINT HNF doubling checks; **E3 (`HIT`)** `80/80` in `[121, 200]` (`199/199` across `d = 2..200`) with `0` exceptions; **E4 (`HIT` on both scopes via exact HNF `H_aug == H`)** `d = 33..60, k = 2..6` (`8` cyclic sources) and `d = 33..95, k = 2..5` (`21` cyclic sources up to `D = 475`), `0` composite-only extinctions; and **E5 (`MISS` preserved & certified)** exact SNF $P_{660} = \{2:1\}$ + `u_prim` (`342`-term upper cert) + `phi_prim` (`16`-coord $\mathbb{F}_2$ dual). Fresh FLINT HNF/SNF reproduction is not performed by `verify.py` and requires a separate external `python-flint` environment.

---

## 4. Open Directions (`OPEN` — Exploratory Only, Not Claimed)

The following directions from batch R2 (`Q1-R04..07`) are explicitly **open** and **not claimed** in this package:
1. **Explicit torsion coordinates (`Q1-R04`):** Constructing closed-form integral representatives for a basis of $\hat{H}^0(C_2, U_d^{\circ}; \sigma)$ directly from Kubert [K2] Theorem 4.2 cocycles.
2. **$\mathbb{F}_2$-projection of surface relations (`Q1-R05`):** Determining the explicit image of $B_d^2 \bmod \tilde{S}_d$ inside $\mathbb{F}_2^{2^{g(d)-1}-1} \cong T(\tilde{S}_d)$ to predict $t(d)$ and extinction sets $E_d(w)$ directly from prime-factor structure.
3. **Involution block decomposition (`Q1-R06`):** Analyzing the integral $\mathbb{Z}[C_2]$-module decomposition of $U_d^{\circ}$ into trivial, sign, and regular summands.
4. **New 4-effective-prime levels (`Q1-R07`):** Computing $P_d$ at additional $g(d) = 4$ levels (e.g., $d \in \{420, 462, 546, 780\}$) **only after sealing a fresh prospective preregistration**.
5. **Geometric Hodge closure on $X_d^4$ (`Theorem C` / Blocker 3):** Completely separate and `OPEN`.

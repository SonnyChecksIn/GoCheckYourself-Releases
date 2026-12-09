import Mathlib

/-!
# Two-Bit Theorem (C2), part 1: multilinear reduction and Lemma 1

24 October 2026.

PROOF-v2.md, Section 1 ("Reduced form") and Section 2, Lemma 1.

* `red d` is the multilinear reduction of an exponent vector (every exponent `e ≥ 1` becomes `1`).
* `rho` is the multilinear reduction `ρ : P → P` of PROOF-v2.md, as a linear map.
* `J W D` is the span of the Boolean rows `m · (v² - v)` with `v ∈ W`, `m` a monomial in `W`, and
  `deg m + 2 ≤ D`.
* `sub_rho_mem_J`: `p - ρ p ∈ J W (deg p)` for `p` in the variables `W` (no vanishing needed).
* `lemma1`: a polynomial in the variables `W`, of degree `≤ D`, vanishing on the Boolean cube, lies
  in `J W D` (PROOF-v2.md Lemma 1).
-/

open MvPolynomial Finsupp

namespace TwoBit

/-- The field with two elements. -/
abbrev F2 := ZMod 2

variable {σ : Type*}

/-- Ordinary (total) degree of a monomial exponent vector. -/
abbrev deg (d : σ →₀ ℕ) : ℕ := Finsupp.degree d

lemma deg_eq_sum (d : σ →₀ ℕ) : deg d = d.sum (fun _ e => e) := rfl

/-- Multilinear reduction of an exponent vector. -/
noncomputable def red (d : σ →₀ ℕ) : σ →₀ ℕ := d.mapRange (fun k => min k 1) (by simp)

@[simp] lemma red_apply (d : σ →₀ ℕ) (v : σ) : red d v = min (d v) 1 := by
  simp [red]

lemma red_support (d : σ →₀ ℕ) : (red d).support = d.support := by
  ext v
  simp only [Finsupp.mem_support_iff, red_apply]
  omega

lemma red_red_add (a b : σ →₀ ℕ) : red (red a + b) = red (a + b) := by
  ext v
  simp only [red_apply, Finsupp.coe_add, Pi.add_apply]
  omega

lemma deg_red_le (d : σ →₀ ℕ) : deg (red d) ≤ deg d := by
  simp only [deg, Finsupp.degree_apply, red_support]
  exact Finset.sum_le_sum fun v _ => by simp

lemma red_eq_self_of_le_one (d : σ →₀ ℕ) (h : ∀ v, d v ≤ 1) : red d = d := by
  ext v
  simp only [red_apply]
  have := h v
  omega

/-- The multilinear reduction `ρ`, as an `F2`-linear map. -/
noncomputable def rho : MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2 :=
  (MvPolynomial.basisMonomials σ F2).constr F2 (fun d => monomial (red d) 1)

lemma rho_monomial (d : σ →₀ ℕ) (c : F2) : rho (monomial d c) = monomial (red d) c := by
  have h1 : (monomial d c : MvPolynomial σ F2) = c • (MvPolynomial.basisMonomials σ F2 d) := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h1, map_smul, rho, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_one]

lemma rho_as_sum (p : MvPolynomial σ F2) :
    rho p = ∑ d ∈ p.support, monomial (red d) (p.coeff d) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => rho_monomial d _

lemma mem_support_rho [DecidableEq σ] {p : MvPolynomial σ F2} {m : σ →₀ ℕ}
    (hm : m ∈ (rho p).support) : ∃ d ∈ p.support, m = red d := by
  rw [rho_as_sum] at hm
  have := MvPolynomial.support_sum hm
  simp only [Finset.mem_biUnion] at this
  obtain ⟨d, hd, hm'⟩ := this
  exact ⟨d, hd, Finset.mem_singleton.mp (support_monomial_subset hm')⟩

lemma pow_succ_F2 (a : F2) : ∀ k : ℕ, a ^ (k + 1) = a
  | 0 => pow_one a
  | k + 1 => by rw [pow_succ, pow_succ_F2 a k, ← sq, ZMod.pow_card]

lemma pow_min_one (a : F2) (k : ℕ) (hk : k ≠ 0) : a ^ min k 1 = a ^ k := by
  have : min k 1 = 1 := by omega
  rw [this, pow_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact (pow_succ_F2 a k).symm

lemma eval_rho (x : σ → F2) (p : MvPolynomial σ F2) : eval x (rho p) = eval x p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [rho_monomial, eval_monomial, eval_monomial]
    congr 1
    simp only [Finsupp.prod, red_support]
    exact Finset.prod_congr rfl fun v hv => by
      rw [red_apply]; exact pow_min_one _ _ (Finsupp.mem_support_iff.mp hv)
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

lemma rho_mul (p q : MvPolynomial σ F2) : rho (p * q) = rho (rho p * q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b c' =>
      rw [rho_monomial, monomial_mul_monomial, monomial_mul_monomial, rho_monomial, rho_monomial, red_red_add]
    | add q q' hq hq' => rw [mul_add, mul_add, map_add, map_add, hq, hq']
  | add p p' hp hp' => rw [add_mul, map_add, map_add, add_mul, map_add, hp, hp']

lemma degreeOf_rho_le [DecidableEq σ] (p : MvPolynomial σ F2) (i : σ) :
    degreeOf i (rho p) ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨d, -, rfl⟩ := mem_support_rho hm
  simp

lemma totalDegree_rho_le (p : MvPolynomial σ F2) : (rho p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨d, hd, rfl⟩ := mem_support_rho hm
  exact (deg_red_le d).trans (le_totalDegree hd)

lemma support_subset_of_mem_supported {W : Set σ} {p : MvPolynomial σ F2}
    (hp : p ∈ supported F2 W) {d : σ →₀ ℕ} (hd : d ∈ p.support) : ↑d.support ⊆ W := by
  classical
  intro v hv
  rw [MvPolynomial.mem_supported] at hp
  exact hp (MvPolynomial.mem_vars v |>.mpr ⟨d, hd, hv⟩)

lemma mem_supported_of_support {W : Set σ} {p : MvPolynomial σ F2}
    (h : ∀ d ∈ p.support, ↑d.support ⊆ W) : p ∈ supported F2 W := by
  classical
  rw [MvPolynomial.mem_supported]
  intro v hv
  obtain ⟨d, hd, hvd⟩ := (MvPolynomial.mem_vars v).mp hv
  exact h d hd hvd

lemma rho_mem_supported {W : Set σ} {p : MvPolynomial σ F2} (hp : p ∈ supported F2 W) :
    rho p ∈ supported F2 W := by
  classical
  refine mem_supported_of_support fun m hm => ?_
  obtain ⟨d, hd, rfl⟩ := mem_support_rho hm
  rw [red_support]
  exact support_subset_of_mem_supported hp hd

/-- The Boolean rows over the variables `W` with degree budget `D`:
`m · (v² - v)` with `v ∈ W`, `m` a monomial in `W`, `deg m + 2 ≤ D`. -/
noncomputable def J (W : Set σ) (D : ℕ) : Submodule F2 (MvPolynomial σ F2) :=
  Submodule.span F2
    {p | ∃ (a : σ →₀ ℕ) (v : σ), ↑a.support ⊆ W ∧ v ∈ W ∧ deg a + 2 ≤ D ∧
      p = monomial a 1 * (X v ^ 2 - X v)}

lemma J_mono {W : Set σ} {D D' : ℕ} (h : D ≤ D') : J W D ≤ J W D' := by
  refine Submodule.span_mono ?_
  rintro p ⟨a, v, ha, hv, hd, rfl⟩
  exact ⟨a, v, ha, hv, hd.trans h, rfl⟩

/-- One reduction step on a monomial (the induction of Lemma 1). -/
lemma monomial_sub_red_mem (W : Set σ) (D : ℕ) :
    ∀ n (d : σ →₀ ℕ), deg d = n → ↑d.support ⊆ W → n ≤ D →
      monomial d (1 : F2) - monomial (red d) 1 ∈ J W D := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hdeg hW hD
  by_cases hle : ∀ v, d v ≤ 1
  · rw [red_eq_self_of_le_one d hle, sub_self]; exact Submodule.zero_mem _
  simp only [not_forall, not_le] at hle
  obtain ⟨v, hv⟩ := hle
  set a := d - Finsupp.single v 2 with ha
  set d' := d - Finsupp.single v 1 with hd'
  have hda : d = a + Finsupp.single v 2 := by
    ext w; simp only [ha, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]; split_ifs with h <;> [subst h; skip] <;> omega
  have hd'a : d' = a + Finsupp.single v 1 := by
    ext w; simp only [ha, hd', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]; split_ifs with h <;> [subst h; skip] <;> omega
  have hred : red d' = red d := by
    ext w; simp only [red_apply, hd', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with h <;> [subst h; skip] <;> omega
  have hdeg_a : deg a + 2 = n := by
    have := congrArg Finsupp.degree hda
    simp only [map_add, Finsupp.degree_single] at this
    simp only [deg] at hdeg ⊢; omega
  have hdeg_d' : deg d' = n - 1 := by
    have := congrArg Finsupp.degree hd'a
    simp only [map_add, Finsupp.degree_single] at this
    simp only [deg] at hdeg_a ⊢; omega
  have hsupp_a : ↑a.support ⊆ W := fun w hw => hW (by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hw ⊢
    simp only [ha, Finsupp.coe_tsub, Pi.sub_apply] at hw; omega)
  have hsupp_d' : ↑d'.support ⊆ W := fun w hw => hW (by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hw ⊢
    simp only [hd', Finsupp.coe_tsub, Pi.sub_apply] at hw; omega)
  have hvW : v ∈ W := hW (by rw [Finset.mem_coe, Finsupp.mem_support_iff]; omega)
  have hstep : monomial d (1 : F2) - monomial d' 1 = monomial a 1 * (X v ^ 2 - X v) := by
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, ← hda, ← hd'a]
  have hsplit : monomial d (1 : F2) - monomial (red d) 1 =
      (monomial d 1 - monomial d' 1) + (monomial d' 1 - monomial (red d') 1) := by
    rw [hred]; ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  · rw [hstep]
    exact Submodule.subset_span ⟨a, v, hsupp_a, hvW, by omega, rfl⟩
  · exact ih (n - 1) (by omega) d' hdeg_d' hsupp_d' (by omega)

/-- `p - ρ p` is a combination of Boolean rows in the variables of `p`, within degree `deg p`. -/
lemma sub_rho_mem_J {W : Set σ} {p : MvPolynomial σ F2} (hp : p ∈ supported F2 W) :
    p - rho p ∈ J W p.totalDegree := by
  have e : p - rho p = ∑ d ∈ p.support, p.coeff d • (monomial d (1 : F2) - monomial (red d) 1) := by
    calc p - rho p = (∑ d ∈ p.support, monomial d (p.coeff d)) -
          ∑ d ∈ p.support, monomial (red d) (p.coeff d) := by rw [← p.as_sum, rho_as_sum]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_sub, smul_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  exact monomial_sub_red_mem W _ _ d rfl (support_subset_of_mem_supported hp hd) (le_totalDegree hd)

/-- A multilinear polynomial over `F2` that vanishes on the Boolean cube is zero. -/
lemma rho_eq_zero_of_vanish [Finite σ] {p : MvPolynomial σ F2} (hv : ∀ x : σ → F2, eval x p = 0) :
    rho p = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset (rho p) (fun _ => Finset.univ) (fun i => ?_)
    (fun x _ => by rw [eval_rho]; exact hv x)
  have := degreeOf_rho_le p i
  show degreeOf i (rho p) < (Finset.univ : Finset F2).card
  rw [Finset.card_univ, ZMod.card]
  omega

/-- **Lemma 1** (PROOF-v2.md §2). Let `p` be a polynomial in the variables `W`, of degree `≤ D`,
vanishing at every point of the Boolean cube. Then `p = Σ_v h_v (v² - v)` with `v ∈ W`, each `h_v`
a polynomial in `W` with `deg h_v ≤ D - 2`, i.e. `p ∈ J W D`. -/
theorem lemma1 [Finite σ] {W : Set σ} {D : ℕ} {p : MvPolynomial σ F2} (hp : p ∈ supported F2 W)
    (hdeg : p.totalDegree ≤ D) (hv : ∀ x : σ → F2, eval x p = 0) : p ∈ J W D := by
  have h := sub_rho_mem_J hp
  rw [rho_eq_zero_of_vanish hv, sub_zero] at h
  exact J_mono hdeg h

/-- **Lemma 2** (PROOF-v2.md §2): for an affine `ℓ = c₀ + Σ_v c_v v` over `F2`,
`ℓ² - ℓ = Σ_v c_v (v² - v)`. -/
theorem lemma2 {ι : Type*} (s : Finset ι) (c₀ : F2) (c : ι → F2) (x : ι → MvPolynomial σ F2) :
    (C c₀ + ∑ i ∈ s, C (c i) * x i) ^ 2 - (C c₀ + ∑ i ∈ s, C (c i) * x i) =
      ∑ i ∈ s, C (c i) * (x i ^ 2 - x i) := by
  classical
  have hfrob : ∀ q : MvPolynomial σ F2, ∀ r : MvPolynomial σ F2, (q + r) ^ 2 = q ^ 2 + r ^ 2 := by
    intro q r
    exact CharTwo.add_sq q r
  have hsq : ∀ t : Finset ι, (∑ i ∈ t, C (c i) * x i) ^ 2 = ∑ i ∈ t, C (c i) * x i ^ 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hfrob, ih, mul_pow, ← C_pow]
      congr 2
      rw [ZMod.pow_card]
  have hc0 : (C c₀ : MvPolynomial σ F2) ^ 2 = C c₀ := by
    rw [← C_pow, ZMod.pow_card]
  rw [hfrob, hc0, hsq]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end TwoBit

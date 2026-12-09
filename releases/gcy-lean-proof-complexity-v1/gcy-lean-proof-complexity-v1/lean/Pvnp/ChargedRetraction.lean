import Pvnp.PrefixRetraction
import Mathlib.Tactic.Linarith

/- Nonnegative degree costs and charged retained-target transfer. -/
namespace Pvnp
noncomputable section
open scoped Classical
open Finset MvPolynomial

def delta {n : ℕ} (P : Poly n) : ℕ := P.totalDegree
def signedDegree {n : ℕ} (P : Poly n) : ℤ := if P = 0 then -1 else (P.totalDegree : ℤ)
theorem delta_convention {n : ℕ} (P : Poly n) : (delta P : ℤ) = max 0 (signedDegree P) := by
  by_cases h : P = 0
  · simp [h,delta,signedDegree]
  · simp [h,delta,signedDegree]

def prefixPoly {n : ℕ} (A : ℕ → Poly n) (t : ℕ) : Poly n :=
  ∏ l ∈ Finset.range t, (1 + A l)
def prefixCost {n k : ℕ} (A : Fin k → ℕ → Poly n) (m : ℕ) (c : Fin k) : ℕ :=
  ∑ l ∈ Finset.range m, delta (A c l)
def Emax {n k : ℕ} (A : Fin k → ℕ → Poly n) (m : ℕ) : ℕ :=
  Finset.univ.sup (prefixCost A m)
def touched {k m : ℕ} (J : Fin k → Finset (Fin (m+1))) : Finset (Fin k) :=
  Finset.univ.filter (fun c => (J c).Nonempty)
def basePoly {n : ℕ} (M : Finset (Fin n)) : Poly n := ∏ i ∈ M, X i
def baseMon {n : ℕ} (M : Finset (Fin n)) : BoolQ (Fin n) := ∏ i ∈ M, qvar i
def multiplierPoly {n k m : ℕ} (A : Fin k → ℕ → Poly n) (M : Finset (Fin n))
    (J : Fin k → Finset (Fin (m+1))) : Poly n :=
  basePoly M * ∏ c, prefixPoly (A c) ((J c).sup Fin.val)
def fullMon {n k m : ℕ} (M : Finset (Fin n)) (J : Fin k → Finset (Fin (m+1))) :
    BoolQ (FullVar n k m) :=
  retainedEmbed (baseMon M) * ∏ c, ∏ j ∈ J c, qvar (Sum.inr (c,j))

theorem prefix_polynomial_image {n : ℕ} (A : ℕ → Poly n) (t : ℕ) :
    qmk (Fin n) (prefixPoly A t) = prefixR (fun l => qmk (Fin n) (A l)) t := by
  simp [prefixPoly,prefixR,map_prod,map_add,map_one]

theorem prefix_polynomial_degree {n k m : ℕ} (A : Fin k → ℕ → Poly n)
    (c : Fin k) (t : ℕ) (ht : t ≤ m) : delta (prefixPoly (A c) t) ≤ Emax A m := by
  have hd : delta (prefixPoly (A c) t) ≤ ∑ l ∈ Finset.range t, delta (A c l) := by
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    apply Finset.sum_le_sum
    intro l hl
    have h := MvPolynomial.totalDegree_add (1 : Poly n) (A c l)
    simpa [delta] using h
  have hs : (∑ l ∈ Finset.range t, delta (A c l)) ≤ prefixCost A m c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (by intros; omega)
  exact hd.trans (hs.trans (Finset.le_sup (Finset.mem_univ c)))

theorem touched_card_bounds {k m : ℕ} (J : Fin k → Finset (Fin (m+1))) :
    (touched J).card ≤ k ∧ (touched J).card ≤ ∑ c, (J c).card := by
  constructor
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  · calc
      (touched J).card = ∑ c ∈ touched J, 1 := by simp
      _ ≤ ∑ c ∈ touched J, (J c).card := by
        apply Finset.sum_le_sum
        intro c hc
        exact Finset.card_pos.mpr ((Finset.mem_filter.mp hc).2)
      _ ≤ ∑ c, (J c).card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; omega)

theorem multiplier_degree {n k m : ℕ} (A : Fin k → ℕ → Poly n) (M : Finset (Fin n))
    (J : Fin k → Finset (Fin (m+1))) :
    delta (multiplierPoly A M J) ≤ M.card + (touched J).card * Emax A m := by
  have hb : (basePoly M).totalDegree ≤ M.card := by
    have h := MvPolynomial.totalDegree_finset_prod M (fun i => (X i : Poly n))
    simpa [basePoly] using h
  have hprefix : ∀ c, delta (prefixPoly (A c) ((J c).sup Fin.val)) ≤ Emax A m := by
    intro c
    apply prefix_polynomial_degree
    exact Finset.sup_le (fun j hj => Nat.le_of_lt_succ j.isLt)
  have hs : (∑ c, delta (prefixPoly (A c) ((J c).sup Fin.val))) =
      ∑ c ∈ touched J, delta (prefixPoly (A c) ((J c).sup Fin.val)) := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro c hc hnot
    have he : J c = ∅ := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr h⟩)
    simp [he,prefixPoly,delta]
  have hsum : (∑ c, delta (prefixPoly (A c) ((J c).sup Fin.val))) ≤
      (touched J).card * Emax A m := by
    rw [hs]
    simpa using Finset.sum_le_card_nsmul (touched J)
      (fun c => delta (prefixPoly (A c) ((J c).sup Fin.val))) (Emax A m) (by intros; apply hprefix)
  have hm := MvPolynomial.totalDegree_mul (basePoly M)
    (∏ c, prefixPoly (A c) ((J c).sup Fin.val))
  have hp := MvPolynomial.totalDegree_finset_prod Finset.univ
    (fun c => prefixPoly (A c) ((J c).sup Fin.val))
  exact hm.trans (Nat.add_le_add hb (hp.trans hsum))

theorem retraction_charge_bound (a s q c cmin D k E : ℕ)
    (hrow : a + s + c ≤ D) (hc : cmin ≤ c) (hq : q ≤ s) (hk : q ≤ k) :
    a + q * E + c ≤ D + min k (D-cmin) * (E-1) := by
  have hqK : q ≤ min k (D-cmin) := Nat.le_min.mpr ⟨hk,by omega⟩
  by_cases hE : E = 0
  · simp [hE]
    omega
  · have he : E = (E-1)+1 := by omega
    have hmul := Nat.mul_le_mul_right (E-1) hqK
    nlinarith

theorem retract_multiplier {n k m : ℕ} (A : Fin k → ℕ → Poly n) (M : Finset (Fin n))
    (J : Fin k → Finset (Fin (m+1))) :
    prefixRetract A (fullMon M J) = qmk (Fin n) (multiplierPoly A M J) := by
  unfold fullMon multiplierPoly
  rw [map_mul,retract_retained,map_mul]
  simp only [map_prod]
  have hv (c : Fin k) (j : Fin (m+1)) : prefixRetract (m := m) A (qvar (Sum.inr (c,j))) =
      prefixR (fun l => qmk (Fin n) (A c l)) j.val := quotient_eval_variable _ _
  simp_rw [hv,selector_subset_collapse,prefix_polynomial_image]
  congr 1
  simp [baseMon,basePoly,qvar,map_prod]

def lowerSpace {n g : ℕ} (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ) (D : ℕ) :
    Submodule (ZMod 2) (BoolQ (Fin n)) :=
  Submodule.span (ZMod 2) {r | ∃ i M, M.card + charge i ≤ D ∧ r = baseMon M * G i}

theorem quotient_monomial_reduction {n : ℕ} (e : Fin n →₀ ℕ) (a : ZMod 2) :
    qmk (Fin n) ((MvPolynomial.monomial e) a) =
      qmk (Fin n) (MvPolynomial.C a) * baseMon e.support := by
  rw [MvPolynomial.monomial_eq,map_mul]
  congr 1
  simp only [Finsupp.prod,map_prod,map_pow,baseMon,qvar]
  apply Finset.prod_congr rfl
  intro i hi
  have hn : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [ht]
  exact IsIdempotentElem.pow_succ_eq _ (quotient_square _)

theorem polynomial_row_mem {n g D : ℕ} (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ)
    (i : Fin g) (P : Poly n) (hP : delta P + charge i ≤ D) :
    qmk (Fin n) P * G i ∈ lowerSpace G charge D := by
  classical
  rw [MvPolynomial.as_sum P,map_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro e he
  have hcard : e.support.card ≤ e.sum (fun _ k => k) := by
    change e.support.card ≤ ∑ j ∈ e.support, e j
    calc
      e.support.card = ∑ j ∈ e.support, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
  have hd : e.support.card + charge i ≤ D := by
    have h := MvPolynomial.le_totalDegree he
    unfold delta at hP
    omega
  rw [quotient_monomial_reduction,mul_assoc]
  have hm : P.coeff e • (baseMon e.support * G i) ∈ lowerSpace G charge D :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,e.support,hd,rfl⟩)
  have hs (a : ZMod 2) (z : BoolQ (Fin n)) : qmk (Fin n) (MvPolynomial.C a) * z = a • z := by
    fin_cases a
    · change qmk (Fin n) (MvPolynomial.C (0 : ZMod 2)) * z = (0 : ZMod 2) • z
      simp only [MvPolynomial.C_0,map_zero,zero_mul,zero_smul]
    · change qmk (Fin n) (MvPolynomial.C (1 : ZMod 2)) * z = (1 : ZMod 2) • z
      simp only [MvPolynomial.C_1,map_one,one_mul,one_smul]
  rw [hs]
  exact hm

def fullSpace {n k m g : ℕ} (A : Fin k → ℕ → Poly n) (G : Fin g → BoolQ (Fin n))
    (charge : Fin g → ℕ) (topCharge : Fin k → Fin (m+1) → ℕ) (D : ℕ) :
    Submodule (ZMod 2) (BoolQ (FullVar n k m)) :=
  Submodule.span (ZMod 2)
    ({r | ∃ i : Fin g, ∃ M : Finset (Fin n), ∃ J : Fin k → Finset (Fin (m+1)),
      M.card + (∑ c, (J c).card) + charge i ≤ D ∧
      r = fullMon M J * retainedEmbed (G i)} ∪
    {r | ∃ c : Fin k, ∃ j : Fin (m+1), ∃ M : Finset (Fin n), ∃ J : Fin k → Finset (Fin (m+1)),
      M.card + (∑ c, (J c).card) + topCharge c j ≤ D ∧
      r = fullMon M J * companion A c j})

theorem N1_PCA_plus {n k m g D cmin : ℕ} (A : Fin k → ℕ → Poly n)
    (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ)
    (topCharge : Fin k → Fin (m+1) → ℕ) (hcmin : 1 ≤ cmin)
    (hc : ∀ i, cmin ≤ charge i) (x : BoolQ (Fin n))
    (hx : retainedEmbed x ∈ fullSpace A G charge topCharge D) :
    x ∈ lowerSpace G charge (D + min k (D-cmin) * (Emax A m - 1)) := by
  have hmap : fullSpace A G charge topCharge D ≤
      Submodule.comap (prefixRetract A).toLinearMap
        (lowerSpace G charge (D + min k (D-cmin) * (Emax A m - 1))) := by
    unfold fullSpace
    apply Submodule.span_le.mpr
    intro r hr
    change prefixRetract A r ∈ lowerSpace G charge _
    rcases hr with hr | hr
    · obtain ⟨i,M,J,hcost,rfl⟩ := hr
      rw [map_mul,retract_multiplier,retract_retained]
      apply polynomial_row_mem
      have ht := touched_card_bounds J
      have hn := retraction_charge_bound M.card (∑ c, (J c).card) (touched J).card
        (charge i) cmin D k (Emax A m) hcost (hc i) ht.2 ht.1
      exact (Nat.add_le_add_right (multiplier_degree A M J) (charge i)).trans hn
    · obtain ⟨c,j,M,J,hcost,rfl⟩ := hr
      rw [map_mul,retract_companion,mul_zero]
      exact Submodule.zero_mem _
  have h := hmap hx
  change prefixRetract A (retainedEmbed x) ∈ lowerSpace G charge _ at h
  simpa only [retract_retained] using h

theorem below_min_charge {n k m g D cmin : ℕ} (A : Fin k → ℕ → Poly n)
    (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ)
    (topCharge : Fin k → Fin (m+1) → ℕ) (hcmin : 1 ≤ cmin)
    (hc : ∀ i, cmin ≤ charge i) (hD : D < cmin) (x : BoolQ (Fin n))
    (hx : retainedEmbed x ∈ fullSpace A G charge topCharge D) : x = 0 := by
  have h := N1_PCA_plus A G charge topCharge hcmin hc x hx
  have hsub : D-cmin = 0 := by omega
  simp only [hsub,Nat.min_zero,zero_mul,add_zero] at h
  have he : lowerSpace G charge D ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro r ⟨i,M,hcost,hr⟩
    have := hc i
    omega
  exact he h

theorem retained_in_full {n k m g D : ℕ} (A : Fin k → ℕ → Poly n)
    (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ)
    (topCharge : Fin k → Fin (m+1) → ℕ) (x : BoolQ (Fin n))
    (hx : x ∈ lowerSpace G charge D) : retainedEmbed x ∈ fullSpace A G charge topCharge D := by
  have hmap : lowerSpace G charge D ≤ Submodule.comap
      (retainedEmbed (k := k) (m := m)).toLinearMap (fullSpace A G charge topCharge D) := by
    apply Submodule.span_le.mpr
    rintro r ⟨i,M,hcost,rfl⟩
    change retainedEmbed (k := k) (m := m) (baseMon M * G i) ∈ fullSpace A G charge topCharge D
    rw [map_mul]
    apply Submodule.subset_span
    left
    refine ⟨i,M,(fun _ => ∅),?_,?_⟩
    · simpa using hcost
    · simp [fullMon]
  exact hmap hx

theorem zero_loss_equivalence {n k m g D cmin : ℕ} (A : Fin k → ℕ → Poly n)
    (G : Fin g → BoolQ (Fin n)) (charge : Fin g → ℕ)
    (topCharge : Fin k → Fin (m+1) → ℕ) (hcmin : 1 ≤ cmin)
    (hc : ∀ i, cmin ≤ charge i) (hE : Emax A m ≤ 1) (x : BoolQ (Fin n)) :
    (retainedEmbed x ∈ fullSpace A G charge topCharge D) ↔ x ∈ lowerSpace G charge D := by
  constructor
  · intro hx
    have h := N1_PCA_plus A G charge topCharge hcmin hc x hx
    simpa only [Nat.sub_eq_zero_of_le hE,mul_zero,add_zero] using h
  · exact retained_in_full A G charge topCharge x

end
end Pvnp

import Pvnp.MomentRank
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/- Ordinary-degree source interface. No multiplicativity is assumed for L. -/
namespace Pvnp
noncomputable section
open Finset MvPolynomial
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
def wordPoly {n : ℕ} (s : Multiset (Fin n)) : Poly n := (s.map X).prod
def squarefree {n : ℕ} (J : Finset (Fin n)) : Poly n := wordPoly J.val
def momentsOf {n : ℕ} (L : Poly n →ₗ[F2] F2) : Moments n := fun J => L (squarefree J)
def BooleanAnnihilation {n : ℕ} (d : ℕ) (L : Poly n →ₗ[F2] F2) : Prop :=
  ∀ (i : Fin n) (q : Poly n), 2 + q.totalDegree ≤ d → L ((X i ^ 2 - X i) * q) = 0

theorem word_degree {n : ℕ} (s : Multiset (Fin n)) :
    (wordPoly s).totalDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [wordPoly]
  | @cons i s ih =>
    have hd := MvPolynomial.totalDegree_mul (X i : Poly n) (wordPoly s)
    simp only [wordPoly, Multiset.map_cons, Multiset.prod_cons] at *
    have hx : (X i : Poly n).totalDegree ≤ 1 := (MvPolynomial.totalDegree_X i).le
    simp only [Multiset.card_cons]
    omega

theorem boolean_reduce_word {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (hb : BooleanAnnihilation d L) (s : Multiset (Fin n)) (hd : s.card ≤ d) :
    L (wordPoly s) = L (squarefree s.toFinset) := by
  classical
  suffices main : ∀ k (s : Multiset (Fin n)), s.card = k → k ≤ d →
      L (wordPoly s) = L (squarefree s.toFinset) from main s.card s rfl hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hc hkd
    by_cases hn : s.Nodup
    · congr 1
      unfold squarefree
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    · have hex : ∃ i, 2 ≤ s.count i := by
        by_contra! h
        exact hn (Multiset.nodup_iff_count_le_one.mpr (fun i => by have := h i; omega))
      obtain ⟨i, hi⟩ := hex
      obtain ⟨s1, rfl⟩ := Multiset.exists_cons_of_mem
        (Multiset.count_pos.mp (by omega : 0 < s.count i))
      simp only [Multiset.count_cons_self] at hi
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem
        (Multiset.count_pos.mp (by omega : 0 < s1.count i))
      have ht : 2 + (wordPoly t).totalDegree ≤ d := by
        have := word_degree t
        simp only [Multiset.card_cons] at hc
        omega
      have hz := hb i (wordPoly t) ht
      have hp : (X i ^ 2 - X i) * wordPoly t =
          wordPoly (i ::ₘ i ::ₘ t) - wordPoly (i ::ₘ t) := by
        simp only [wordPoly, Multiset.map_cons, Multiset.prod_cons]
        ring
      rw [hp, map_sub, sub_eq_zero] at hz
      rw [hz]
      have he := ih (i ::ₘ t).card (by simp only [Multiset.card_cons] at *; omega)
        (i ::ₘ t) rfl (by simp only [Multiset.card_cons] at *; omega)
      simpa [Multiset.toFinset_cons, Finset.insert_idem] using he

theorem word_monomial {n : ℕ} (e : Fin n →₀ ℕ) :
    wordPoly e.toMultiset = (monomial e) (1 : F2) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [wordPoly]
  | @single_add i k e hi hk ih =>
    rw [Finsupp.toMultiset_add]
    simp only [wordPoly, Multiset.map_add, Multiset.prod_add] at *
    rw [ih, Finsupp.toMultiset_single]
    simp only [Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul,
      Multiset.prod_singleton]
    rw [add_comm, MvPolynomial.monomial_add_single, mul_comm]

theorem evaluation_if_no_defect {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (hb : BooleanAnnihilation d L)
    (hm : ∀ J, J.card ≤ d → momentsOf L J = evalMoment (momentsOf L) J)
    (f : Poly n) (hf : f.totalDegree ≤ d) :
    L f = MvPolynomial.eval (point (momentsOf L)) f := by
  classical
  have mon (e : Fin n →₀ ℕ) (he : e ∈ f.support) :
      L ((monomial e) (f.coeff e)) =
        MvPolynomial.eval (point (momentsOf L)) ((monomial e) (f.coeff e)) := by
    have hd : e.toMultiset.card ≤ d := by
      rw [Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree he).trans hf
    have hr := boolean_reduce_word L hb e.toMultiset hd
    rw [word_monomial, Finsupp.toFinset_toMultiset] at hr
    have hcard : e.support.card ≤ d := by
      simpa only [Finsupp.toFinset_toMultiset] using (Multiset.toFinset_card_le e.toMultiset).trans hd
    have hmoment := hm e.support hcard
    change L ((monomial e) 1) = momentsOf L e.support at hr
    rw [hmoment] at hr
    have hp : (monomial e) (f.coeff e) = f.coeff e • (monomial e) (1 : F2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [MvPolynomial.eval_monomial, hp, map_smul, smul_eq_mul, hr]
    simp only [smul_eq_mul, one_mul, evalMoment, Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hn : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hp (a : F2) : a ^ e i = a := by
      fin_cases a
      · change (0 : F2) ^ e i = 0
        exact zero_pow hn
      · change (1 : F2) ^ e i = 1
        exact one_pow _
    exact (hp _).symm
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  exact Finset.sum_congr rfl mon

theorem visible_unsat_defect {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (hb : BooleanAnnihilation d L) (F : Finset (Poly n))
    (hv : ∀ f ∈ F, f.totalDegree ≤ d) (ha : ∀ f ∈ F, L f = 0)
    (hu : ∀ a : Fin n → F2, ∃ f ∈ F, MvPolynomial.eval a f ≠ 0) :
    ∃ J, J.card ≤ d ∧ momentsOf L J ≠ evalMoment (momentsOf L) J := by
  classical
  by_contra! h
  obtain ⟨f,hf,hne⟩ := hu (point (momentsOf L))
  exact hne ((evaluation_if_no_defect L hb h f (hv f hf)).symm.trans (ha f hf))

theorem ordinary_all_degree_rank {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (h0 : L 1 = 1) (hb : BooleanAnnihilation d L) (F : Finset (Poly n))
    (hv : ∀ f ∈ F, f.totalDegree ≤ d) (ha : ∀ f ∈ F, L f = 0)
    (hu : ∀ a : Fin n → F2, ∃ f ∈ F, MvPolynomial.eval a f ≠ 0) :
    2 ≤ (defectMatrix (d := d) (momentsOf L)).rank := by
  have hm0 : momentsOf L ∅ = 1 := by simpa [momentsOf, squarefree, wordPoly] using h0
  obtain ⟨I,h2,hd,hbad,hmin⟩ := minimum_defect (momentsOf L) hm0
    (visible_unsat_defect L hb F hv ha hu)
  exact h2.trans (rank_from_minimum_defect _ _ h2 hd hbad hmin)

def ordinaryMatrix {n d : ℕ} (L : Poly n →ₗ[F2] F2) :
    Matrix (Fin n) (Columns n d) F2 :=
  fun i J => L (X i * squarefree J.val) - L (X i) * L (squarefree J.val)

theorem ordinary_matrix_eq {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (hb : BooleanAnnihilation d L) : ordinaryMatrix (d := d) L = defectMatrix (momentsOf L) := by
  ext i J
  have hd : (i ::ₘ J.val.val).card ≤ d := by
    simpa only [Multiset.card_cons, Finset.card] using Nat.succ_le_of_lt J.property.2
  have hr := boolean_reduce_word L hb (i ::ₘ J.val.val) hd
  simpa [ordinaryMatrix, defectMatrix, momentsOf, point, squarefree, wordPoly,
    Multiset.toFinset_cons] using congrArg (fun z => z - L (X i) * L (squarefree J.val)) hr

theorem ordinary_identity_minor {n d : ℕ} (L : Poly n →ₗ[F2] F2)
    (h0 : L 1 = 1) (hb : BooleanAnnihilation d L) (F : Finset (Poly n))
    (hv : ∀ f ∈ F, f.totalDegree ≤ d) (ha : ∀ f ∈ F, L f = 0)
    (hu : ∀ a : Fin n → F2, ∃ f ∈ F, MvPolynomial.eval a f ≠ 0) :
    ∃ I, ∃ h2 : 2 ≤ I.card, ∃ hd : I.card ≤ d,
      (ordinaryMatrix (d := d) L).submatrix Subtype.val (complementaryColumn I h2 hd) =
        (1 : Matrix I I F2) ∧ I.card ≤ (ordinaryMatrix (d := d) L).rank := by
  have hm0 : momentsOf L ∅ = 1 := by simpa [momentsOf,squarefree,wordPoly] using h0
  have hex := visible_unsat_defect L hb F hv ha hu
  rw [ordinary_matrix_eq L hb]
  exact all_degree_moment_rank (momentsOf L) hm0 hex

def degreeSpace (n d : ℕ) : Submodule F2 (Poly n) where
  carrier := {f | f.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' hp hq := (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' c p hp := by
    exact (MvPolynomial.totalDegree_smul_le _ _).trans hp

theorem bounded_domain_all_degree_rank {n d : ℕ}
    (L : degreeSpace n d →ₗ[F2] F2) (h0 : L ⟨1, by simp [degreeSpace]⟩ = 1)
    (F : Finset (Poly n)) (hv : ∀ f ∈ F, f.totalDegree ≤ d)
    (ha : ∀ f (hf : f ∈ F), L ⟨f, hv f hf⟩ = 0)
    (hb : ∀ i q, 2 + q.totalDegree ≤ d →
      ∀ hp : ((X i ^ 2 - X i) * q : Poly n).totalDegree ≤ d,
        L ⟨(X i ^ 2 - X i) * q, hp⟩ = 0)
    (hu : ∀ a : Fin n → F2, ∃ f ∈ F, MvPolynomial.eval a f ≠ 0) :
    ∃ g : Poly n →ₗ[F2] F2,
      (∀ p (hp : p.totalDegree ≤ d), g p = L ⟨p,hp⟩) ∧
      2 ≤ (ordinaryMatrix (d := d) g).rank := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (K := F2) (V := Poly n) (V' := F2)
    (p := degreeSpace n d) L
  have he : ∀ p (hp : p.totalDegree ≤ d), g p = L ⟨p,hp⟩ := by
    intro p hp
    exact LinearMap.congr_fun hg ⟨p,hp⟩
  have hg0 : g 1 = 1 := (he 1 (by simp)).trans h0
  have hgb : BooleanAnnihilation d g := by
    intro i q hq
    have hd : ((X i ^ 2 - X i) * q : Poly n).totalDegree ≤ d := by
      have hm := MvPolynomial.totalDegree_mul (X i ^ 2 - X i : Poly n) q
      have heq : (X i ^ 2 - X i : Poly n) = X i ^ 2 + (-1 : F2) • X i := by
        simp only [sub_eq_add_neg, neg_smul, one_smul]
      have hs := MvPolynomial.totalDegree_add (X i ^ 2 : Poly n) ((-1 : F2) • X i)
      have hsm := MvPolynomial.totalDegree_smul_le (-1 : F2) (X i : Poly n)
      rw [← heq] at hs
      simp only [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X] at hs hsm
      omega
    exact (he _ hd).trans (hb i q hq hd)
  have hga : ∀ f ∈ F, g f = 0 := fun f hf => (he f (hv f hf)).trans (ha f hf)
  refine ⟨g,he,?_⟩
  rw [ordinary_matrix_eq g hgb]
  exact ordinary_all_degree_rank g hg0 hgb F hv hga hu

end
end Pvnp

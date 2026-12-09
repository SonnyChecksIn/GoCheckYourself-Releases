import P02Certificates

/- Sonny. Transfer the exact integer certificates to arbitrary fields. -/
namespace P02
open scoped BigOperators Matrix

theorem certificate_sound {K : Type*} [Field K] (c : Certificate) (hc : certValid c)
    (hscale : (scale : K) ≠ 0) (v : Fin 4 → K)
    (hv : ((block c.support).map (Int.castRingHom K)).mulVec v = 0) : v = 0 := by
  have hi : c.inverse.map (Int.castRingHom K) * (block c.support).map (Int.castRingHom K)
      = (scale : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by
    ext i j
    have h := congrArg (Int.castRingHom K) (congrFun (congrFun hc i) j)
    simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using h
  have h := congrArg (Matrix.mulVec (c.inverse.map (Int.castRingHom K))) hv
  rw [Matrix.mulVec_mulVec, hi, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  funext i
  have hz : (scale : K) * v i = 0 := by simpa using congrFun h i
  exact (mul_eq_zero.mp hz).resolve_left hscale

theorem ordered_block_kernel {K : Type*} [Field K] (s : Support) (hs : StrictMono s)
    (hscale : (scale : K) ≠ 0) (v : Fin 4 → K)
    (hv : ((block s).map (Int.castRingHom K)).mulVec v = 0) : v = 0 := by
  have h := certificates_cover (s 0) (s 1) (s 2) (s 3)
    (hs (by decide)) (hs (by decide)) (hs (by decide))
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
  have he' : c.support = s := by
    have hc' := of_decide_eq_true he
    rw [hc']
    funext i
    fin_cases i <;> rfl
  apply certificate_sound c (certificates_valid c hc) hscale v
  simpa [he'] using hv

theorem hits_of_scale_ne_zero {K : Type*} [Field K] (hscale : (scale : K) ≠ 0) : Hits K := by
  classical
  intro a ha hz
  let S : Finset (Fin 10) := Finset.univ.filter fun j => a j ≠ 0
  have hS : S.card ≤ 4 := ha
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hS (show 4 ≤ (Finset.univ : Finset (Fin 10)).card by decide)
  let s : Support := T.orderEmbOfFin hT
  have hs : StrictMono s := (T.orderEmbOfFin hT).strictMono
  have outside : ∀ j ∉ T, a j = 0 := by
    intro j hj
    by_contra h
    exact hj (hST (by simp [S, h]))
  have hv : ((block s).map (Int.castRingHom K)).mulVec (fun i => a (s i)) = 0 := by
    funext r
    have hsum : (∑ i : Fin 4, (entry r (s i) : K) * a (s i)) =
        ∑ j : Fin 10, (entry r j : K) * a j := by
      calc
        _ = ∑ j ∈ T, (entry r j : K) * a j := by
          rw [← Finset.image_orderEmbOfFin_univ T hT, Finset.sum_image]
          exact fun _ _ _ _ h => hs.injective h
        _ = _ := Finset.sum_subset (Finset.subset_univ T) (by
          intro j _ hj
          simp [outside j hj])
    change (∑ i : Fin 4, (entry r (s i) : K) * a (s i)) = 0
    rw [hsum]
    simpa [value, entry_cast, mul_assoc, mul_comm, mul_left_comm] using hz r
  have hk := ordered_block_kernel s hs hscale (fun i => a (s i)) hv
  funext j
  by_cases hj : j ∈ T
  · obtain ⟨i, hi⟩ := (T.orderIsoOfFin hT).surjective ⟨j, hj⟩
    have hij : s i = j := congrArg Subtype.val hi
    simpa [hij] using congrFun hk i
  · exact outside j hj

theorem sparse_cast {K : Type*} [Field K] (a : Fin 10 → ℤ) (n : ℕ) (ha : sparse a n) :
    sparse (fun j => (a j : K)) n := by
  classical
  apply le_trans (Finset.card_le_card ?_) ha
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact fun h => hj (by simp [h])

theorem sparse_of_support {K : Type*} [Zero K] (a : Fin 10 → K) (n : ℕ)
    (S : Finset (Fin 10)) (hcard : S.card ≤ n) (hs : ∀ j, a j ≠ 0 → j ∈ S) : sparse a n := by
  classical
  apply le_trans (Finset.card_le_card ?_) hcard
  intro j hj
  exact hs j (by simpa using hj)

theorem value_cast {K : Type*} [Field K] (a : Fin 10 → ℤ) (r : Fin 5) :
    value (fun j => (a j : K)) ((points r).1 : K) ((points r).2 : K) =
      ((∑ j, a j * entry r j : ℤ) : K) := by
  simp [value, entry_cast, mul_assoc]

theorem bad_of_integer_witness {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (a : Fin 10 → ℤ) (ha : sparse a 4) (j : Fin 10) (hj : a j = 1)
    (hv : ∀ r : Fin 5, (p : ℤ) ∣ ∑ k, a k * entry r k) : ¬ Hits K := by
  intro h
  have hz : ∀ r : Fin 5, value (fun j => (a j : K)) ((points r).1 : K) ((points r).2 : K) = 0 := by
    intro r
    rw [value_cast]
    exact (CharP.intCast_eq_zero_iff K p _).mpr (hv r)
  have hall := h (fun j => (a j : K)) (sparse_cast a 4 ha) hz
  have hf := congrFun hall j
  simpa [hj] using hf

#print axioms hits_of_scale_ne_zero
#print axioms bad_of_integer_witness
end P02

import P03RationalData

/- Sonny. The rational five-point certificate implies sparse detection. -/
namespace P03
open scoped BigOperators Matrix

theorem rational_certificate_sound {K : Type*} [Field K] [CharP K 0]
    (c : BaseCertificate) (hc : c ∈ rationalCertificates) (v : Fin 5 → K)
    (hv : ∀ r, supportValue c.support v (rationalPoints r) = 0) : v = 0 := by
  obtain ⟨hne, hi0⟩ := rational_valid c hc
  have hs : (c.scalar : K) ≠ 0 := by
    apply (CharP.intCast_eq_zero_iff K 0 _).not.mpr
    simpa using hne
  have hi : c.inverse.map (Int.castRingHom K) * (rationalBlock c.support).map (Int.castRingHom K)
      = (c.scalar : K) • (1 : Matrix (Fin 5) (Fin 5) K) := by
    ext i j
    have h := congrArg (Int.castRingHom K) (congrFun (congrFun hi0 i) j)
    simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using h
  have hz : ((rationalBlock c.support).map (Int.castRingHom K)).mulVec v = 0 := by
    funext r
    simpa [supportValue, rationalBlock, Matrix.mulVec, dotProduct, mul_comm] using hv r
  have h := congrArg (Matrix.mulVec (c.inverse.map (Int.castRingHom K))) hz
  rw [Matrix.mulVec_mulVec, hi, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  funext i
  have hz : (c.scalar : K) * v i = 0 := by simpa using congrFun h i
  exact (mul_eq_zero.mp hz).resolve_left hs

theorem five_point_char0 {K : Type*} [Field K] [CharP K 0] : Hits rationalPoints K := by
  apply hits_of_support_kernels
  intro s hs v hv
  have hcover := base_covers (s 0) (s 1) (s 2) (s 3) (s 4)
    (hs (by decide)) (hs (by decide)) (hs (by decide)) (hs (by decide))
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcover
  have he' : c.support = s := by
    rw [of_decide_eq_true he]
    funext i
    fin_cases i <;> rfl
  have hm : s ∈ baseCertificates.map BaseCertificate.support := List.mem_map.mpr ⟨c,hc,he'⟩
  rw [← rational_supports_match] at hm
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
  apply rational_certificate_sound d hd v
  simpa [heq] using hv

theorem minimum_char0 {K : Type*} [Field K] [CharP K 0] :
    (∃ points : Fin 5 → Point, InGrid points ∧ Hits points K) ∧
    ∀ n (points : Fin n → Point), Hits points K → 5 ≤ n := by
  exact ⟨⟨rationalPoints,rational_in_grid,five_point_char0⟩,fun _ points hh => hits_minimum_five points hh⟩

#print axioms five_point_char0
#print axioms minimum_char0
end P03

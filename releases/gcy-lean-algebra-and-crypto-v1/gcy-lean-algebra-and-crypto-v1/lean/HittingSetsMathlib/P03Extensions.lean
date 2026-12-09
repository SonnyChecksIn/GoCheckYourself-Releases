import P03ExtensionData

/- Sonny. All successful sixth points in the three requested characteristics. -/
namespace P03
open scoped BigOperators Matrix

theorem extension_hits_of_good {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ p = 17 ∨ p = 19) (z : Point)
    (hg : ∀ c ∈ baseCertificates, PointGood c p z) : Hits (extended z) K := by
  have hp4 : p = 0 ∨ 13 ≤ p := by omega
  have h4 : P02.Hits K := (P02.characteristic_classification p).mpr hp4
  apply hits_of_support_kernels
  intro s hs v hv
  have hcover := base_covers (s 0) (s 1) (s 2) (s 3) (s 4)
    (hs (by decide)) (hs (by decide)) (hs (by decide)) (hs (by decide))
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcover
  have he' : c.support = s := by
    have he0 := of_decide_eq_true he
    rw [he0]
    funext i
    fin_cases i <;> rfl
  apply repaired_certificate_sound p h4 c (by simpa [he'] using hs.injective)
    (base_valid c hc) (kernels_valid p hp c hc) z (hg c hc) v
  · intro r
    have hr : extended z r.castSucc = P02.points r := by fin_cases r <;> rfl
    simpa [he', hr] using hv r.castSucc
  · simpa [he', extended] using hv 5

theorem all_extensions_char0 {K : Type*} [Field K] [CharP K 0]
    (z : Point) (hz : z ∈ goodPoints0) : Hits (extended z) K :=
  extension_hits_of_good 0 (by omega) z (good_valid_0 z hz)

theorem all_extensions_char17 {K : Type*} [Field K] [CharP K 17]
    (z : Point) (hz : z ∈ goodPoints17) : Hits (extended z) K :=
  extension_hits_of_good 17 (by omega) z (good_valid_17 z hz)

theorem all_extensions_char19 {K : Type*} [Field K] [CharP K 19]
    (z : Point) (hz : z ∈ goodPoints19) : Hits (extended z) K :=
  extension_hits_of_good 19 (by omega) z (good_valid_19 z hz)

theorem common_six_point_construction {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ p = 17 ∨ p = 19) : Hits (extended (1,1)) K := by
  rcases hp with rfl | rfl | rfl
  · exact all_extensions_char0 (1,1) (by decide)
  · exact all_extensions_char17 (1,1) (by decide)
  · exact all_extensions_char19 (1,1) (by decide)

theorem common_six_in_grid : InGrid (extended (1,1)) := by unfold InGrid; decide +kernel
theorem success_list_counts : goodPoints0.length = 20 ∧ goodPoints17.length = 12 ∧
    goodPoints19.length = 20 := by decide +kernel

theorem rational_success_grid_description : ∀ x y : Fin 6,
    ((x.val,y.val) ∈ goodPoints0) ↔
      0 < x.val ∧ 0 < y.val ∧ ∀ r : Fin 5, (x.val,y.val) ≠ P02.points r := by decide +kernel

#print axioms all_extensions_char0
#print axioms all_extensions_char17
#print axioms all_extensions_char19
#print axioms common_six_point_construction
end P03

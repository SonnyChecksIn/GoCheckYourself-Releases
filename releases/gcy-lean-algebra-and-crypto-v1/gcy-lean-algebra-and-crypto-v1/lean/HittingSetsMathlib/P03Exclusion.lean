import P03ExclusionCoverage00
import P03ExclusionCoverage01
import P03ExclusionCoverage02
import P03ExclusionCoverage03
import P03ExclusionCoverage04
import P03ExclusionCoverage05
import P03ExclusionCoverage06
import P03ExclusionCoverage07
import P03ExclusionCoverage08
import P03ExclusionCoverage09

/- Sonny. Exhaustive exclusion on the original grid. -/
namespace P03.Exclusion
theorem partCoverage_bounded (a : Fin 25) (ha : a.val < 10) : partCoverage a := by
  fin_cases a
  · exact partCoverage00
  · exact partCoverage01
  · exact partCoverage02
  · exact partCoverage03
  · exact partCoverage04
  · exact partCoverage05
  · exact partCoverage06
  · exact partCoverage07
  · exact partCoverage08
  · exact partCoverage09
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha
  · norm_num at ha

theorem certificates_cover (c : Choice) (hc : StrictMono c) (he : eligible c = true) :
    c ∈ certificates.map Certificate.choice := by
  have hpart := partCoverage_bounded (c 0) (eligible_first_small c hc he)
  have hmem : c ∈ (choicesPart (c 0)).filter fastEligible :=
    List.mem_filter.mpr ⟨choicesPart_cover c hc, (eligible_fast c).mp he⟩
  rw [← hpart] at hmem
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
  exact List.mem_map.mpr ⟨w, mem_partCertificates hw, heq⟩

theorem sorted_not_hits {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 17 ∨ p = 19) (c : Choice) (hc : StrictMono c) :
    ¬ Hits (choicePoints c) K := by
  intro hh
  have hmem := certificates_cover c hc (eligible_of_hits c hh)
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
  have hv := certificates_valid w hw
  rcases hp with rfl | rfl
  · have hn := obstruction_sound (K := K) 17 w.choice w.witness17 hv.1
    exact hn (by simpa [heq] using hh)
  · have hn := obstruction_sound (K := K) 19 w.choice w.witness19 hv.2
    exact hn (by simpa [heq] using hh)

theorem no_five_in_grid {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 17 ∨ p = 19) (points : Fin 5 → Point) (hg : InGrid points) :
    ¬ Hits points K := by
  intro hh
  obtain ⟨c, hc, hhit⟩ := sorted_choice_of_hits points hg hh
  exact sorted_not_hits p hp c hc hhit

theorem minimum_six {n : ℕ} {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 17 ∨ p = 19) (points : Fin n → Point)
    (hg : InGrid points) (hh : Hits points K) : 6 ≤ n := by
  have h5 := hits_minimum_five points hh
  by_contra h6
  have hn : n = 5 := by omega
  subst n
  exact no_five_in_grid p hp points hg hh

#print axioms certificates_cover
#print axioms no_five_in_grid
#print axioms minimum_six
end P03.Exclusion

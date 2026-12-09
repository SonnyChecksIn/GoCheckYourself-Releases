import P03ExclusionData00
import P03ExclusionData01
import P03ExclusionData02
import P03ExclusionData03
import P03ExclusionData04
import P03ExclusionData05
import P03ExclusionData06
import P03ExclusionData07
import P03ExclusionData08
import P03ExclusionData09
import P03ExclusionData10
import P03ExclusionData11
import P03ExclusionData12
import P03ExclusionData13
import P03ExclusionTransport
import P03ExclusionFast

/- Sonny. Complete finite coverage, split by first point. -/
namespace P03.Exclusion
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def certificates : List Certificate := chunk00 ++ (chunk01 ++ (chunk02 ++ (chunk03 ++ (chunk04 ++ (chunk05 ++ (chunk06 ++ (chunk07 ++ (chunk08 ++ (chunk09 ++ (chunk10 ++ (chunk11 ++ (chunk12 ++ (chunk13)))))))))))))
theorem append_valid {xs ys : List Certificate}
    (hx : ∀ c ∈ xs, validBoth c) (hy : ∀ c ∈ ys, validBoth c) :
    ∀ c ∈ xs ++ ys, validBoth c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hx c h
  · exact hy c h
theorem certificates_valid : ∀ c ∈ certificates, validBoth c :=
  (append_valid chunk00_valid (append_valid chunk01_valid (append_valid chunk02_valid (append_valid chunk03_valid (append_valid chunk04_valid (append_valid chunk05_valid (append_valid chunk06_valid (append_valid chunk07_valid (append_valid chunk08_valid (append_valid chunk09_valid (append_valid chunk10_valid (append_valid chunk11_valid (append_valid chunk12_valid chunk13_valid)))))))))))))
def partStart : Fin 25 → ℕ := ![0,2664,5088,7272,9216,10920,11520,12060,12540,12960,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320,13320]
def partSize : Fin 25 → ℕ := ![2664,2424,2184,1944,1704,600,540,480,420,360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def partCertificates (a : Fin 25) : List Certificate :=
  (certificates.drop (partStart a)).take (partSize a)

theorem mem_partCertificates {a : Fin 25} {w : Certificate}
    (hw : w ∈ partCertificates a) : w ∈ certificates :=
  List.mem_of_mem_drop (List.mem_of_mem_take hw)

def choicesPart (a : Fin 25) : List Choice :=
  ((List.finRange 25).filter fun b => a < b).flatMap fun b =>
  ((List.finRange 25).filter fun c => b < c).flatMap fun c =>
  ((List.finRange 25).filter fun d => c < d).flatMap fun d =>
  ((List.finRange 25).filter fun e => d < e).map fun e => ![a,b,c,d,e]

def partCoverage (a : Fin 25) : Prop :=
  (partCertificates a).map Certificate.choice =
    (choicesPart a).filter fastEligible

theorem choicesPart_cover (c : Choice) (hc : StrictMono c) : c ∈ choicesPart (c 0) := by
  have he : ![c 0,c 1,c 2,c 3,c 4] = c := by funext i; fin_cases i <;> rfl
  have hmem : ![c 0,c 1,c 2,c 3,c 4] ∈ choicesPart (c 0) := by
    simp only [choicesPart, List.mem_flatMap, List.mem_filter, List.mem_map,
      List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨c 1, hc (by decide), ⟨c 2, hc (by decide),
      ⟨c 3, hc (by decide), ⟨c 4, hc (by decide), rfl⟩⟩⟩⟩
  simpa only [he] using hmem

theorem eligible_first_small (c : Choice) (hc : StrictMono c) (he : eligible c = true) :
    (c 0).val < 10 := by
  have hx : 4 ≤ (Finset.univ.image fun r => (choicePoints c r).1).card :=
    (of_decide_eq_true he).1
  by_contra hn
  have hlarge : ∀ i, 10 ≤ (c i).val := by
    intro i
    have hle := hc.monotone (show (0 : Fin 5) ≤ i from Fin.zero_le _)
    change (c 0).val ≤ (c i).val at hle
    omega
  have hsubset : (Finset.univ.image fun r => (choicePoints c r).1) ⊆ {3,4,5} := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    have hl := hlarge r
    have hu := (c r).isLt
    simp only [choicePoints, gridPoint, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard := Finset.card_le_card hsubset
  norm_num at hcard
  omega

#print axioms certificates_valid
#print axioms eligible_first_small
end P03.Exclusion

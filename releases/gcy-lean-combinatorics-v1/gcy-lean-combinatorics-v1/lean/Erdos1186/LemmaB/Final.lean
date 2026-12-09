/- Final statements for the m = 41, K = 10 certificate. Sonny's route. -/
import CertData

open Finset

namespace Erdos1186.LemmaB

theorem cert_K : 0 < cert.K := by decide
theorem cert_m : 4 ≤ cert.m := by decide
theorem cert_A : 0 < cert.A := by decide
theorem cert_B : 0 < cert.B := by decide

theorem cert_value : (∑ k ∈ range cert.K, ((cert.R k * cert.t k : ℕ) : ℚ) * cert.Z k) * cert.A / cert.B =
    (1016692855689445753219210937159050827666892426568058882679/2171675659611198651032413343414518794193540332466014731005600 : ℚ) := by
  decide +kernel

/-- **Lemma B, certified value.** Given only the ten window minima (hypothesis `cert.WindowMin`, COMPUTED outside
Lean), the certified bound holds for the upstream `δ 4`. Coverage is discharged by the kernel. -/
theorem delta4_ge_of_windowMin (hT : cert.WindowMin) :
    ((1016692855689445753219210937159050827666892426568058882679/2171675659611198651032413343414518794193540332466014731005600 : ℚ) : ℝ) ≤ δ 4 := by
  have h := lemmaB cert cert_K cert_m cert_A cert_B hT (covBound_of_grid cert cert_K cert_m cert_grid)
  rwa [cert_value] at h

theorem certSharp_value (hT : certSharp.WindowMin) :
    ((140296379650638688888970611546638597018435363503239/297738416922746097608877443514438170686820184969288000 : ℚ) : ℝ) ≤ δ 4 := by
  have hA : 0 < certSharp.A := by decide
  have hB : 0 < certSharp.B := by decide
  have h := lemmaB certSharp (by decide) (by decide) hA hB hT
    (covBound_of_grid certSharp (by decide) (by decide) certSharp_grid)
  have hv : (∑ k ∈ range certSharp.K, ((certSharp.R k * certSharp.t k : ℕ) : ℚ) * certSharp.Z k) *
      certSharp.A / certSharp.B = (140296379650638688888970611546638597018435363503239/297738416922746097608877443514438170686820184969288000 : ℚ) := by decide +kernel
  rwa [hv] at h

/-- Control: the planted coverage constant is exceeded at a concrete point. -/
theorem certPlanted_fails : ¬ certPlanted.CovBound := by
  intro h
  exact absurd (h 500 1 1000 (by decide) (by decide)) (by decide +kernel)

/-- Control: the grid checker refuses the planted constant. -/
theorem certPlanted_grid_rejected : certPlanted.gridOK = false := by decide +kernel

end Erdos1186.LemmaB

#print axioms Erdos1186.LemmaB.lemmaB
#print axioms Erdos1186.LemmaB.covBound_of_grid
#print axioms Erdos1186.LemmaB.delta4_ge_of_windowMin
#print axioms Erdos1186.LemmaB.certSharp_value
#print axioms Erdos1186.LemmaB.certPlanted_fails

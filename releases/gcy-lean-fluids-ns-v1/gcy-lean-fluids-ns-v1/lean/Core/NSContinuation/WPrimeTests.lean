import NSLemmas.UnprovedTargets
import NSLemmas.IdentityAlgebra

/- GCY. Quantified integral identities reuse the
predecessor's scalar theorems. Integration by parts and distributional duality
are separate obligations and are not assumptions hidden in these definitions.
-/
noncomputable section
namespace NSContinuation
open JustCheckin NSLemmas.Targets

def TimeCorrectedIdentity (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, TextTest θ → TestTermsIntegrable f u p θ ∧
    -A u θ - B u θ = L ν u θ + F f θ - P p θ

def PressureCorrectedIdentity (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, TextTest θ → TestTermsIntegrable f u p θ ∧
    A u θ - B u θ = L ν u θ + F f θ + P p θ

theorem Wprime_printed_test_iff {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hc : CorrectedIdentity ν f u p) :
    PrintedIdentity ν f u p ↔ ∀ θ : Velocity, TextTest θ → A u θ + P p θ = 0 := by
  constructor
  · intro h θ ht
    exact (NSLemmas.printed_identity_iff _ _ _ _ _ (hc θ ht).2).mp (h θ ht).2
  · intro h θ ht
    exact ⟨(hc θ ht).1,(NSLemmas.printed_identity_iff _ _ _ _ _ (hc θ ht).2).mpr (h θ ht)⟩

theorem Wprime_time_corrected_test_iff {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hc : CorrectedIdentity ν f u p) :
    TimeCorrectedIdentity ν f u p ↔ ∀ θ : Velocity, TextTest θ → P p θ = 0 := by
  constructor
  · intro h θ ht
    exact (NSLemmas.time_corrected_identity_iff _ _ _ _ _ (hc θ ht).2).mp (h θ ht).2
  · intro h θ ht
    exact ⟨(hc θ ht).1,(NSLemmas.time_corrected_identity_iff _ _ _ _ _ (hc θ ht).2).mpr (h θ ht)⟩

theorem Wprime_pressure_corrected_test_iff {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hc : CorrectedIdentity ν f u p) :
    PressureCorrectedIdentity ν f u p ↔ ∀ θ : Velocity, TextTest θ → A u θ = 0 := by
  constructor
  · intro h θ ht
    exact (NSLemmas.pressure_corrected_identity_iff _ _ _ _ _ (hc θ ht).2).mp (h θ ht).2
  · intro h θ ht
    exact ⟨(hc θ ht).1,(NSLemmas.pressure_corrected_identity_iff _ _ _ _ _ (hc θ ht).2).mpr (h θ ht)⟩

end NSContinuation

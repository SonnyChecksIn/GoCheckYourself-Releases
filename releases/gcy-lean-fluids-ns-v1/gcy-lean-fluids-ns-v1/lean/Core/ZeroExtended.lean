/-
c-closures, 27 Oct 2026. GCY.
ZERO-EXTENDED-IDENTITY, formalised against the book's weak-identity definitions
(`NSLemmas.Targets.A, B, L, F, P, TestTermsIntegrable`).

The reading (C), weak solutions, the erratum applied to all of space, the corrected identity tested
through time zero with the fields extended by zero and no initial term. The identity is the book's
`CorrectedIdentity` with a larger test class (`ThroughZeroTest`: smooth, compact support, and the support
may touch `t = 0`), with free signs: `σ * A - B = L + F + τ * P`, `σ² = 1`. The four printed variants are
`σ = ±1`, `τ = ±1`.

Result: for a nonzero smooth compactly supported divergence-free start `b` and the zero force, no weak
solution exists (weak class: square integrable on `closedBall × [0,R]` up to `t = 0`, distributional
initial value `b`).
-/
import ZeroExtendedDeriv

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace CClosures
open JustCheckin JustCheckin.Statement NSLemmas.Targets

/-- Test fields of the through-zero identity: smooth with compact support, support allowed at `t = 0`. -/
def ThroughZeroTest (θ : Velocity) : Prop := ContDiff ℝ ∞ θ ∧ HasCompactSupport θ

/-- The zero-extended corrected identity, with free signs of the time and pressure terms
(`σ = -1, τ = 1` is the book's corrected identity; the other three signs are the printed variants). -/
def ZeroExtendedIdentity (σ τ ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, ThroughZeroTest θ → TestTermsIntegrable f u p θ ∧
    σ * A u θ - B u θ = L ν u θ + F f θ + τ * P p θ

/-- The same identity required only for DIVERGENCE-FREE through-zero tests. For such tests the pressure
term vanishes whatever the pressure is, so this version places no integrability condition on the pressure
(the written weak class allows a distributional pressure). It is implied by `ZeroExtendedIdentity`, so a
theorem about it is the stronger theorem. -/
def ZeroExtendedIdentitySol (σ τ ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, ThroughZeroTest θ → (∀ z ∈ positiveDomain, divergence θ z = 0) →
    TestTermsIntegrable f u p θ ∧ σ * A u θ - B u θ = L ν u θ + F f θ + τ * P p θ

theorem ZeroExtendedIdentity.toSol {σ τ ν : ℝ} {f u : Velocity} {p : Pressure}
    (h : ZeroExtendedIdentity σ τ ν f u p) : ZeroExtendedIdentitySol σ τ ν f u p :=
  fun θ hθ _ => h θ hθ

/-- A smooth cutoff in time: `1` at `0`, `0` for `|s| ≥ 2`, values in `[0,1]`. -/
def bumpρ (s : ℝ) : ℝ := Real.smoothTransition (2 - s ^ 2)

theorem bumpρ_contDiff : ContDiff ℝ ∞ bumpρ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem bumpρ_zero : bumpρ 0 = 1 := by
  unfold bumpρ
  exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem bumpρ_vanish (s : ℝ) (hs : 2 ≤ |s|) : bumpρ s = 0 := by
  unfold bumpρ
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  linarith

theorem bumpρ_abs_le (s : ℝ) : |bumpρ s| ≤ 1 := by
  unfold bumpρ
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem deriv_scaled (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (ε t : ℝ) :
    deriv (fun s : ℝ => ρ (s / ε)) t = rr ρ ε t := by
  have h1 : HasDerivAt ρ (deriv ρ (t / ε)) (t / ε) := (hρ.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have h3 := h1.comp t h2
  have h4 : deriv (fun s : ℝ => ρ (s / ε)) t = deriv ρ (t / ε) * (1 / ε) := h3.deriv
  rw [h4]
  show deriv ρ (t / ε) * (1 / ε) = deriv ρ (t / ε) / ε
  rw [mul_one_div]

/-- The main result: no weak solution, with the identity required for divergence-free tests only. -/
theorem no_weak_solution_zero_extended_sol
    (b : Space → Space) (hbs : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ b x (EuclideanSpace.single j 1)) j = 0)
    (hb0 : ∃ x, b x ≠ 0) (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ∃ (u : Velocity) (p : Pressure), LocallySquareIntegrable u ∧ HasInitialTrace u b ∧
        ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p := by
  rintro ⟨u, p, hu2, htr, hid⟩
  set K : Set R3 := tsupport b with hKdef
  have hK : IsCompact K := hbc
  have hbK : ∀ x, x ∉ K → b x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  let c : Fin 3 → R3 → R3 := fun j y => fderiv ℝ b y (EuclideanSpace.single j 1)
  have hcs : ∀ j, ContDiff ℝ ∞ (c j) := fun j =>
    (hbs.fderiv_right (by simp)).clm_apply contDiff_const
  have hcK : ∀ j x, x ∉ K → c j x = 0 := by
    intro j x hx
    have : fderiv ℝ b x = 0 := by
      by_contra hne
      exact hx (support_fderiv_subset ℝ hne)
    simp [c, this]
  have hts : ∀ j, tsupport (c j) ⊆ K := by
    intro j
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hcK j x hxK)
  let D : R3 → Fin 3 → Fin 3 → ℝ := fun x i j => (c j x) i
  let Lb : R3 → R3 := fun x => ∑ j, fderiv ℝ (c j) x (EuclideanSpace.single j 1)
  have hLK : ∀ x, x ∉ K → Lb x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun j _ => ?_
    have : fderiv ℝ (c j) x = 0 := by
      by_contra hne
      exact hx (hts j (support_fderiv_subset ℝ hne))
    simp [this]
  have hLcont : Continuous Lb :=
    continuous_finsetSum _ fun j _ =>
      ((hcs j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hLcs : HasCompactSupport Lb := HasCompactSupport.intro hK hLK
  obtain ⟨CL, hCL⟩ := hLcs.exists_bound_of_continuous hLcont
  have hccont : ∀ j, Continuous (c j) := fun j => (hcs j).continuous
  have hccs : ∀ j, HasCompactSupport (c j) := fun j => HasCompactSupport.intro hK (hcK j)
  choose Cj hCj using fun j => (hccs j).exists_bound_of_continuous (hccont j)
  set CD : ℝ := ∑ j, |Cj j| with hCDdef
  have hD : ∀ x i j, |D x i j| ≤ CD := by
    intro x i j
    have h1 : |D x i j| ≤ ‖c j x‖ := by
      simpa [D, Real.norm_eq_abs] using PiLp.norm_apply_le (c j x) i
    have h2 : Cj j ≤ |Cj j| := le_abs_self _
    have h3 : |Cj j| ≤ CD := Finset.single_le_sum (f := fun j => |Cj j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    linarith [hCj j x]
  have hDK : ∀ x, x ∉ K → ∀ i j, D x i j = 0 := by
    intro x hx i j
    simp [D, hcK j x hx]
  have hdivD : ∀ x, ∑ j : Fin 3, D x j j = 0 := fun x => hdiv x
  -- the explicit data of the test field
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IntegrableOn (fun z : R3 × ℝ => inner ℝ (u z) (rr bumpρ ε z.2 • b z.1)) (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ i j, IntegrableOn (fun z : R3 × ℝ => u z i * u z j * (bumpρ (z.2 / ε) * D z.1 i j))
        (univ ×ˢ Ioi (0 : ℝ))) ∧
      IntegrableOn (fun z : R3 × ℝ => inner ℝ (u z) (bumpρ (z.2 / ε) • Lb z.1)) (univ ×ˢ Ioi (0 : ℝ)) ∧
      σ * (∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr bumpρ ε z.2 • b z.1))
        - ∑ i, ∑ j, ∫ z in univ ×ˢ Ioi (0 : ℝ), u z i * u z j * (bumpρ (z.2 / ε) * D z.1 i j)
        = ν * ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (bumpρ (z.2 / ε) • Lb z.1) := by
    intro ε hε hε1
    set φ : ℝ → ℝ := fun t => bumpρ (t / ε) with hφ
    have hφs : ContDiff ℝ ∞ φ := bumpρ_contDiff.comp (contDiff_id.div_const ε)
    set θ : Velocity := fun w : R3 × ℝ => φ w.2 • b w.1 with hθ
    have hθs : ContDiff ℝ ∞ θ := (hφs.comp contDiff_snd).smul (hbs.comp contDiff_fst)
    have hθc : HasCompactSupport θ := by
      apply HasCompactSupport.intro (hK.prod (isCompact_Icc (a := -(2 * ε)) (b := 2 * ε)))
      intro w hw
      by_cases h1 : w.1 ∈ K
      · have h2 : 2 * ε < |w.2| := by
          by_contra hle
          exact hw ⟨h1, abs_le.1 (not_lt.1 hle)⟩
        have : φ w.2 = 0 := by
          apply bumpρ_vanish
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith
        simp [hθ, this]
      · simp [hθ, hbK w.1 h1]
    have hmeasPos : MeasurableSet (positiveDomain) := MeasurableSet.univ.prod measurableSet_Ioi
    have hdom : ∀ z ∈ positiveDomain, z ∈ domain := fun z hz => ⟨mem_univ _, mem_Ici.2 (le_of_lt hz.2)⟩
    have hdivθ : ∀ z ∈ positiveDomain, divergence θ z = 0 := by
      intro z hz
      rw [divergence_prod_field φ b hφs hbs z (hdom z hz), hdiv z.1]; simp
    obtain ⟨hint, hident⟩ := hid θ ⟨hθs, hθc⟩ hdivθ
    -- explicit forms
    have eT : EqOn (fun z => inner ℝ (u z) (timePartial θ z))
        (fun z => inner ℝ (u z) (rr bumpρ ε z.2 • b z.1)) positiveDomain := by
      intro z hz
      simp only
      rw [timePartial_prod_field φ b hφs hbs z (hdom z hz), deriv_scaled bumpρ bumpρ_contDiff ε z.2]
    have eB : ∀ i j, EqOn (fun z => (u z) i * (u z) j * («partial» j θ z i))
        (fun z => u z i * u z j * (bumpρ (z.2 / ε) * D z.1 i j)) positiveDomain := by
      intro i j z hz
      simp only
      rw [partial_prod_field φ b hφs hbs j z (hdom z hz)]
      simp [D, c, hφ]
    have eL : EqOn (fun z => inner ℝ (u z) (laplacian θ z))
        (fun z => inner ℝ (u z) (bumpρ (z.2 / ε) • Lb z.1)) positiveDomain := by
      intro z hz
      simp only
      rw [laplacian_prod_field φ b hφs hbs z (hdom z hz)]
    have eDiv : EqOn (fun z => p z * divergence θ z) (fun _ => (0 : ℝ)) positiveDomain := by
      intro z hz
      simp only
      rw [divergence_prod_field φ b hφs hbs z (hdom z hz), mul_comm (φ z.2)]
      have := hdiv z.1
      simp [this]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hint.1.congr_fun eT hmeasPos
    · intro i j
      exact (hint.2.1 i j).congr_fun (eB i j) hmeasPos
    · exact hint.2.2.1.congr_fun eL hmeasPos
    · have hA : A u θ = ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr bumpρ ε z.2 • b z.1) :=
        setIntegral_congr_fun hmeasPos eT
      have hBsum : B u θ = ∑ i, ∑ j, ∫ z in univ ×ˢ Ioi (0 : ℝ),
          u z i * u z j * (bumpρ (z.2 / ε) * D z.1 i j) := by
        unfold B
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact setIntegral_congr_fun hmeasPos (eB i j)
      have hLL : L ν u θ = ν * ∫ z in univ ×ˢ Ioi (0 : ℝ),
          inner ℝ (u z) (bumpρ (z.2 / ε) • Lb z.1) := by
        unfold L
        rw [setIntegral_congr_fun hmeasPos eL]
        rfl
      have hFF : F (fun _ => 0) θ = 0 := by
        unfold F; simp
      have hPP : P p θ = 0 := by
        unfold P
        rw [setIntegral_congr_fun hmeasPos eDiv]; simp
      rw [hA, hBsum, hLL, hFF, hPP] at hident
      linarith
  -- the core
  have hcore := core_zero_extended u b bumpρ ν σ D Lb K hK hσ hbs hbK CD CL hD hDK
    hCL hLK bumpρ_contDiff bumpρ_zero bumpρ_vanish bumpρ_abs_le hu2 htr key
  -- hence b = 0
  obtain ⟨x0, hx0⟩ := hb0
  have hpos : 0 < ∫ x, inner ℝ (b x) (b x) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (f := fun x => inner ℝ (b x) (b x)) (x := x0)
      (hbs.continuous.inner hbs.continuous)
      (HasCompactSupport.intro hK (fun x hx => by simp [hbK x hx]))
      (fun x => real_inner_self_nonneg) (by simpa using hx0)
  linarith

/-- The main result in the book's terms (identity for all through-zero tests). -/
theorem no_weak_solution_zero_extended
    (b : Space → Space) (hbs : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ b x (EuclideanSpace.single j 1)) j = 0)
    (hb0 : ∃ x, b x ≠ 0) (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ∃ (u : Velocity) (p : Pressure), LocallySquareIntegrable u ∧ HasInitialTrace u b ∧
        ZeroExtendedIdentity σ τ ν (fun _ => 0) u p := by
  rintro ⟨u, p, h1, h2, h3⟩
  exact no_weak_solution_zero_extended_sol b hbs hbc hdiv hb0 σ τ ν hσ ⟨u, p, h1, h2, h3.toSol⟩

end CClosures

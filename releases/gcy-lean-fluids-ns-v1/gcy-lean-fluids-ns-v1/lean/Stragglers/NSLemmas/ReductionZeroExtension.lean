import WRPositive
import ZeroExtended

/- GCY. Result 31, form (2): a smooth solution that is zero (velocity and pressure)
on a window [0, ε] satisfies the corrected identity for tests through t = 0, with
no initial term: the zero-extended identity of `CClosures` with the book's signs.
Proof: cut the test off in time below ε; the cut test is a text test, the
existing positive-time identity applies to it, and every integrand is unchanged,
since the fields (and so the force) vanish where the cut-off acts. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace
namespace NSLemmas.ReductionZeroExtension
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation WrittenRows WeakClass

theorem derivative_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) :
    EqOn (derivative F) (derivative G) U := by
  intro q hq
  have he : F =ᶠ[𝓝 q] G := Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h
  exact (he.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (h hq)

theorem partial_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) (j : Fin 3) :
    EqOn («partial» j F) («partial» j G) U :=
  fun q hq => by simp only [«partial», derivative_local hU h hq]

theorem timePartial_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) :
    EqOn (timePartial F) (timePartial G) U :=
  fun q hq => by simp only [timePartial, derivative_local hU h hq]

theorem laplacian_local {F G : Velocity} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) :
    EqOn (laplacian F) (laplacian G) U := fun q hq => by
  unfold laplacian
  exact Finset.sum_congr rfl (fun j _ =>
    partial_local hU (partial_local hU h j) j hq)

theorem divergence_local {F G : Velocity} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) :
    EqOn (divergence F) (divergence G) U := fun q hq => by
  unfold divergence
  exact Finset.sum_congr rfl (fun j _ => by rw [partial_local hU h j hq])

theorem derivative_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E)
    (z : SpaceTime) : derivative (fun _ : SpaceTime => c) z = 0 :=
  fderivWithin_const_apply c

/-- The window [0, ε] of zero fields also carries zero force (strictly inside the window). -/
theorem force_zero_of_window {ν : ℝ} {f : Velocity} {u0 : Space → Space} {u : Velocity}
    {p : Pressure} (hs : SmoothSolution ν f u0 u p) {ε : ℝ}
    (hw : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → u z = 0 ∧ p z = 0)
    (z : SpaceTime) (hz0 : 0 < z.2) (hz1 : z.2 < ε) : f z = 0 := by
  let U : Set SpaceTime := {q | 0 < q.2} ∩ {q | q.2 < ε}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hzU : z ∈ U := ⟨hz0, hz1⟩
  have hu : EqOn u (fun _ => 0) U := fun q hq => (hw q hq.1.le hq.2.le).1
  have hp : EqOn p (fun _ => 0) U := fun q hq => (hw q hq.1.le hq.2.le).2
  have hres := hs.2.2.1 z ⟨mem_univ _, hz0.le⟩
  unfold Statement.residual at hres
  have h1 : timePartial u z = 0 := by
    rw [timePartial_local hU hu hzU]; simp only [timePartial, derivative_const]; rfl
  have h2 : derivative u z (u z, 0) = 0 := by
    rw [derivative_local hU hu hzU, derivative_const]; rfl
  have h3 : laplacian u z = 0 := by
    rw [laplacian_local hU hu hzU]
    unfold laplacian
    apply Finset.sum_eq_zero
    intro j _
    have hz : EqOn («partial» j (fun _ : SpaceTime => (0 : Space))) (fun _ => 0) U :=
      fun q _ => by simp only [«partial», derivative_const]; rfl
    rw [partial_local hU hz j hzU]
    simp only [«partial», derivative_const]
    rfl
  have h4 : Statement.gradient p z = 0 := by
    unfold Statement.gradient
    have : (fun j => «partial» j p z) = 0 := by
      funext j
      rw [partial_local hU hp j hzU]
      simp only [«partial», derivative_const]
      rfl
    rw [this, map_zero]
  rw [h1, h2, h3, h4] at hres
  simpa using hres

/-- Result 31, form (2): the zero-extended identity, book signs (σ = -1, τ = 1). -/
theorem reduction_zeroExtension {ν : ℝ} {f : Velocity} (hf : ContinuousOn f positiveDomain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hs : SmoothSolution ν f u0 u p)
    {ε : ℝ} (hε : 0 < ε) (hw : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → u z = 0 ∧ p z = 0) :
    CClosures.ZeroExtendedIdentity (-1) 1 ν f u p := by
  intro θ hθ
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - ε / 3) / (ε / 3))
  let ϑ : Velocity := fun z => χ z.2 • θ z
  have hχ0 : ∀ t, t ≤ ε / 3 → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ t, 2 * ε / 3 ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  -- the cut test is a text test
  have hTT : TextTest ϑ := by
    refine ⟨(hχs.comp contDiff_snd).smul hθ.1,
      hθ.2.mono (fun z hz h0 => hz (by simp only [ϑ, h0, smul_zero])), ?_⟩
    have hsupp : Function.support ϑ ⊆ {z : SpaceTime | ε / 3 ≤ z.2} := by
      intro z hz
      by_contra hlt
      exact hz (by simp only [ϑ, hχ0 z.2 (le_of_lt (not_le.mp hlt)), zero_smul])
    have hcl : tsupport ϑ ⊆ {z : SpaceTime | ε / 3 ≤ z.2} :=
      closure_minimal hsupp (isClosed_le continuous_const continuous_snd)
    intro z hz
    have h3 : ε / 3 ≤ z.2 := hcl hz
    exact ⟨mem_univ _, show (0 : ℝ) < z.2 by linarith⟩
  obtain ⟨hint, hid⟩ := positive_identity hf (WrittenRows.SmoothSolution.toPositive hs) ϑ hTT
  -- where the cut-off is 1, the test is unchanged together with its derivatives
  let U1 : Set SpaceTime := {z | 2 * ε / 3 < z.2}
  have hU1 : IsOpen U1 := isOpen_lt continuous_const continuous_snd
  have hθϑ : EqOn θ ϑ U1 := fun z hz => by
    simp only [ϑ, hχ1 z.2 (le_of_lt hz), one_smul]
  -- below 2ε/3 the fields and the force are zero
  have hlow : ∀ z ∈ positiveDomain, z ∉ U1 → u z = 0 ∧ p z = 0 ∧ f z = 0 := by
    intro z hz hn
    have h1 : z.2 ≤ 2 * ε / 3 := le_of_not_gt hn
    have h0 : 0 < z.2 := hz.2
    exact ⟨(hw z h0.le (by linarith)).1, (hw z h0.le (by linarith)).2,
      force_zero_of_window hs hw z h0 (by linarith)⟩
  have hm : MeasurableSet positiveDomain := measurableSet_positiveDomain
  have eA : EqOn (fun z => ⟪u z, timePartial θ z⟫_ℝ) (fun z => ⟪u z, timePartial ϑ z⟫_ℝ)
      positiveDomain := fun z hz => by
    by_cases h : z ∈ U1
    · simp only [timePartial_local hU1 hθϑ h]
    · simp [(hlow z hz h).1]
  have eB : ∀ i j : Fin 3, EqOn (fun z => u z i * u z j * «partial» j θ z i)
      (fun z => u z i * u z j * «partial» j ϑ z i) positiveDomain := fun i j z hz => by
    by_cases h : z ∈ U1
    · simp only [partial_local hU1 hθϑ j h]
    · simp [(hlow z hz h).1]
  have eL : EqOn (fun z => ⟪u z, laplacian θ z⟫_ℝ) (fun z => ⟪u z, laplacian ϑ z⟫_ℝ)
      positiveDomain := fun z hz => by
    by_cases h : z ∈ U1
    · simp only [laplacian_local hU1 hθϑ h]
    · simp [(hlow z hz h).1]
  have eF : EqOn (fun z => ⟪f z, θ z⟫_ℝ) (fun z => ⟪f z, ϑ z⟫_ℝ) positiveDomain :=
    fun z hz => by
      by_cases h : z ∈ U1
      · simp only [hθϑ h]
      · simp [(hlow z hz h).2.2]
  have eP : EqOn (fun z => p z * divergence θ z) (fun z => p z * divergence ϑ z)
      positiveDomain := fun z hz => by
    by_cases h : z ∈ U1
    · simp only [divergence_local hU1 hθϑ h]
    · simp [(hlow z hz h).2.1]
  have hA : A u θ = A u ϑ := setIntegral_congr_fun hm eA
  have hB : B u θ = B u ϑ := by
    unfold B
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      setIntegral_congr_fun hm (eB i j)))
  have hL : L ν u θ = L ν u ϑ := by
    unfold L
    rw [setIntegral_congr_fun hm eL]
  have hF : F f θ = F f ϑ := setIntegral_congr_fun hm eF
  have hP : P p θ = P p ϑ := setIntegral_congr_fun hm eP
  obtain ⟨i1, i2, i3, i4, i5⟩ := hint
  refine ⟨⟨i1.congr_fun eA.symm hm, fun i j => (i2 i j).congr_fun (eB i j).symm hm,
    i3.congr_fun eL.symm hm, i4.congr_fun eF.symm hm, i5.congr_fun eP.symm hm⟩, ?_⟩
  rw [hA, hB, hL, hF, hP]
  linarith

end NSLemmas.ReductionZeroExtension

#print axioms NSLemmas.ReductionZeroExtension.force_zero_of_window
#print axioms NSLemmas.ReductionZeroExtension.reduction_zeroExtension

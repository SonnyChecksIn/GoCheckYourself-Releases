import NavierStokes.PeriodicPaperTheorem
import NSClose.Bridge

/- The additive shear: the strong form for the book's periodic candidate, the corollary that no
   additive-shear competitor exists for any k and d, and the bridge to the chapter 6 literal class.
   Credit: OpenAI (the periodic candidate and its force, as ported in this book). -/

noncomputable section
open Set
open scoped BigOperators
namespace AdditiveShear.Boundary
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper

theorem candidate_zero_on_cube_boundary
    {ν : ℝ} {U f : VelocityField} {P : PressureField} {K : Set Space}
    (hU : NavierStokes.PeriodicPaper.CandidateProperties ν U P f K)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x : Space}
    (hx : x ∈ fundamentalCube)
    (hboundary : ∃ i : Fin 3, |x i| = (1 / 2 : ℝ)) :
    U (t, x) = 0 := by
  by_contra hn
  have hk : x ∈ K :=
    hU.velocity_support t ht ⟨subset_tsupport _ hn, hx⟩
  obtain ⟨i, hi⟩ := hboundary
  have hinside : |x i| < (1 / 2 : ℝ) :=
    hU.support_interior hk i
  linarith

/-- The slice rigidity statement, as a proposition. It is proved below
    (`AdditiveShear.slice_rigidity_closed`). -/
def SliceRigidity : Prop :=
  ∀ (V : Space → Space) (S : Set Space) (d : Space),
    d ≠ 0 →
    Differentiable ℝ V →
    IsOpen S →
    (∀ x ∈ S, ∀ s : ℝ, x + s • d ∈ S) →
    (∀ x ∈ S, ∑ i : Fin 3,
      (fderiv ℝ V x (coordinateVector i)) i = 0) →
    (∀ x ∈ S, ∃ a : ℝ, fderiv ℝ V x d = a • d) →
    (∀ x ∈ S, ∃ s : ℝ, V (x + s • d) = 0) →
    ∀ x ∈ S, V x = 0

/-- The slab theorem from slice rigidity. -/
theorem zero_on_slab_of_slice_rigidity
    (hrig : SliceRigidity)
    (V : Space → Space) (S : Set Space) (d : Space)
    (hd : d ≠ 0) (hV : Differentiable ℝ V)
    (hS : IsOpen S)
    (hinv : ∀ x ∈ S, ∀ s : ℝ, x + s • d ∈ S)
    (hdiv : ∀ x ∈ S, ∑ i : Fin 3,
      (fderiv ℝ V x (coordinateVector i)) i = 0)
    (hdir : ∀ x ∈ S, ∃ a : ℝ, fderiv ℝ V x d = a • d)
    (hzero : ∀ x ∈ S, ∃ s : ℝ, V (x + s • d) = 0) :
    ∀ x ∈ S, V x = 0 :=
  hrig V S d hd hV hS hinv hdiv hdir hzero

end AdditiveShear.Boundary

#print axioms AdditiveShear.Boundary.candidate_zero_on_cube_boundary
#print axioms AdditiveShear.Boundary.zero_on_slab_of_slice_rigidity

/- A proof of slice rigidity. The proposition is restated so that this block stands alone. -/

noncomputable section
open Set
open scoped BigOperators InnerProductSpace
namespace AdditiveShear.Slice
open NavierStokes.ProblemStatement

def SliceRigidity : Prop :=
  ∀ (V : Space → Space) (S : Set Space) (d : Space),
    d ≠ 0 →
    Differentiable ℝ V →
    IsOpen S →
    (∀ x ∈ S, ∀ s : ℝ, x + s • d ∈ S) →
    (∀ x ∈ S, ∑ i : Fin 3,
      (fderiv ℝ V x (coordinateVector i)) i = 0) →
    (∀ x ∈ S, ∃ a : ℝ, fderiv ℝ V x d = a • d) →
    (∀ x ∈ S, ∃ s : ℝ, V (x + s • d) = 0) →
    ∀ x ∈ S, V x = 0

/-- Derivative of `V` along the line through `x` in direction `d`. -/
theorem line_hasDerivAt {V : Space → Space} (hV : Differentiable ℝ V)
    (x d : Space) (s : ℝ) :
    HasDerivAt (fun r : ℝ => V (x + r • d)) (fderiv ℝ V (x + s • d) d) s := by
  have hl : HasDerivAt (fun r : ℝ => x + r • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add x
  exact (hV (x + s • d)).hasFDerivAt.comp_hasDerivAt s hl

/-- A function on a line whose derivative vanishes is constant. -/
theorem line_const {V : Space → Space} (hV : Differentiable ℝ V) (x d : Space)
    (h0 : ∀ s : ℝ, fderiv ℝ V (x + s • d) d = 0) (s₁ s₂ : ℝ) :
    V (x + s₁ • d) = V (x + s₂ • d) := by
  have hd : ∀ s, HasDerivAt (fun r : ℝ => V (x + r • d)) 0 s := by
    intro s; simpa [h0 s] using line_hasDerivAt hV x d s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s₁ s₂

theorem sliceRigidity_holds : SliceRigidity := by
  intro V S d hd hV hS hinv hdiv hdir hzero
  have hdd : (0 : ℝ) < ‖d‖ ^ 2 := by positivity
  -- Step A: on S, V is orthogonal to every w ⟂ d.
  have stepA : ∀ y ∈ S, ∀ w : Space, ⟪w, d⟫_ℝ = 0 → ⟪w, V y⟫_ℝ = 0 := by
    intro y hy w hw
    obtain ⟨s₀, hs₀⟩ := hzero y hy
    let g : ℝ → ℝ := fun r => (innerSL ℝ w) (V (y + r • d))
    have hg : ∀ s, HasDerivAt g 0 s := by
      intro s
      have h1 := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s (line_hasDerivAt hV y d s)
      obtain ⟨a, ha⟩ := hdir (y + s • d) (hinv y hy s)
      have : (innerSL ℝ w) (fderiv ℝ V (y + s • d) d) = 0 := by
        rw [ha, innerSL_apply_apply, inner_smul_right, hw, mul_zero]
      simpa [g, Function.comp_def, this] using h1
    have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) 0 s₀
    simp only [g, zero_smul, add_zero, hs₀, map_zero] at hc
    simpa [innerSL_apply_apply] using hc
  -- Step B: on S, V y = α y • d.
  let α : Space → ℝ := fun y => ⟪d, V y⟫_ℝ / ‖d‖ ^ 2
  have stepB : ∀ y ∈ S, V y = α y • d := by
    intro y hy
    set r := V y - α y • d with hr
    have hrd : ⟪r, d⟫_ℝ = 0 := by
      rw [hr, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [α, RCLike.conj_to_real]
      rw [real_inner_comm (V y) d, div_mul_cancel₀ _ hdd.ne', sub_self]
    have h1 : ⟪r, V y⟫_ℝ = 0 := stepA y hy r hrd
    have h2 : ⟪r, r⟫_ℝ = 0 := by
      rw [hr, inner_sub_right, ← hr, h1, inner_smul_right, hrd]; ring
    have : r = 0 := inner_self_eq_zero.mp h2
    rw [hr] at this
    exact sub_eq_zero.mp this
  have hα : Differentiable ℝ α := by
    intro y
    show DifferentiableAt ℝ (fun z => ⟪d, V z⟫_ℝ / ‖d‖ ^ 2) y
    have h := ((differentiableAt_const d).inner ℝ (hV y)).mul_const ((‖d‖ ^ 2)⁻¹)
    simpa [div_eq_mul_inv] using h
  -- Step C: on S, the derivative along d vanishes.
  have stepC : ∀ y ∈ S, fderiv ℝ V y d = 0 := by
    intro y hy
    have heq : V =ᶠ[nhds y] fun z => α z • d :=
      Filter.eventually_of_mem (hS.mem_nhds hy) (fun z hz => stepB z hz)
    have hF : fderiv ℝ V y = (fderiv ℝ α y).smulRight d := by
      rw [heq.fderiv_eq, fderiv_smul_const (hα y)]
    have hdivy := hdiv y hy
    simp only [hF, ContinuousLinearMap.smulRight_apply] at hdivy
    have hlin : fderiv ℝ α y d = 0 := by
      have hsum : (∑ i : Fin 3, (fderiv ℝ α y (coordinateVector i)) * d i)
          = fderiv ℝ α y d := by
        conv_rhs => rw [← NavierStokes.PeriodicUniqueness.sum_coordinates d]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [← hsum]
      simpa [PiLp.smul_apply, smul_eq_mul] using hdivy
    rw [hF, ContinuousLinearMap.smulRight_apply, hlin, zero_smul]
  -- Step D: constant along each line, zero at the known zero.
  intro x hx
  obtain ⟨s₀, hs₀⟩ := hzero x hx
  have := line_const hV x d (fun s => stepC _ (hinv x hx s)) 0 s₀
  simpa [hs₀] using this

end AdditiveShear.Slice

#print axioms AdditiveShear.Slice.sliceRigidity_holds

/-- Slice rigidity holds. -/
theorem AdditiveShear.slice_rigidity_closed : AdditiveShear.Boundary.SliceRigidity :=
  AdditiveShear.Slice.sliceRigidity_holds
#print axioms AdditiveShear.slice_rigidity_closed

/-! ## The strong form for the candidate, and the corollary for every k and d. -/

namespace AdditiveShear
open Set Filter
open scoped BigOperators InnerProductSpace ContDiff Topology
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper
open NavierStokes.PeriodicUniqueness

/-- The unconditional slab theorem: `zero_on_slab_of_slice_rigidity` with its
    hypothesis discharged by `slice_rigidity_closed`. -/
theorem zero_on_slab
    (V : Space → Space) (S : Set Space) (d : Space)
    (hd : d ≠ 0) (hV : Differentiable ℝ V)
    (hS : IsOpen S)
    (hinv : ∀ x ∈ S, ∀ s : ℝ, x + s • d ∈ S)
    (hdiv : ∀ x ∈ S, ∑ i : Fin 3,
      (fderiv ℝ V x (coordinateVector i)) i = 0)
    (hdir : ∀ x ∈ S, ∃ a : ℝ, fderiv ℝ V x d = a • d)
    (hzero : ∀ x ∈ S, ∃ s : ℝ, V (x + s • d) = 0) :
    ∀ x ∈ S, V x = 0 :=
  AdditiveShear.Boundary.zero_on_slab_of_slice_rigidity slice_rigidity_closed
    V S d hd hV hS hinv hdiv hdir hzero

/-- A continuous linear functional that kills `G` near `x` kills its derivative. -/
theorem functional_fderiv_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : F →L[ℝ] ℝ) {G : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ℓ (G y) = 0) (v : E) : ℓ (fderiv ℝ G x v) = 0 := by
  by_cases hd : DifferentiableAt ℝ G x
  · have h1 : fderiv ℝ (fun y => ℓ (G y)) x = ℓ.comp (fderiv ℝ G x) :=
      (ℓ.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun y => ℓ (G y)) x = fderiv ℝ (fun _ : E => (0 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq h
    have h0 : fderiv ℝ (fun _ : E => (0 : ℝ)) x = 0 := by simp
    rw [h2, h0] at h1
    have := congrArg (fun A : E →L[ℝ] ℝ => A v) h1
    simpa using this.symm
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- Coordinates of an integer lattice vector. -/
theorem lattice_coord (n : Fin 3 → ℤ) (j : Fin 3) :
    (∑ i : Fin 3, n i • coordinateVector i) j = (n j : ℝ) := by
  change (EuclideanSpace.proj j) (∑ i : Fin 3, n i • coordinateVector i) = (n j : ℝ)
  simp only [map_sum, map_zsmul]
  simp [coordinateVector, EuclideanSpace.single_apply]

theorem periodic_slice {V : Type*} {times : Set ℝ} {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn times g) {t : ℝ} (ht : t ∈ times) :
    ∀ i : Fin 3, Function.Periodic (fun x : Space => g (t, x)) (coordinateVector i) :=
  fun i x => hg t ht x i

/-- Line zeros, first half: the candidate vanishes on every half-integer coordinate plane. -/
theorem candidate_zero_on_plane
    {ν : ℝ} {U f : VelocityField} {P : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {y : Space} {i : Fin 3}
    (hy : y i = 1 / 2) : U (t, y) = 0 := by
  let n : Fin 3 → ℤ := fun j => if j = i then 0 else -⌊y j + 1 / 2⌋
  let z : Space := y + ∑ j : Fin 3, n j • coordinateVector j
  have hz : ∀ j, z j = y j + (n j : ℝ) := by
    intro j
    simp only [z, PiLp.add_apply, lattice_coord]
  have hcube : z ∈ fundamentalCube := by
    intro j
    rw [hz j]
    by_cases hj : j = i
    · subst hj; simp [n, hy]
    · simp only [n, hj, if_false, Int.cast_neg]
      have h1 := Int.floor_le (y j + 1 / 2)
      have h2 := Int.lt_floor_add_one (y j + 1 / 2)
      rw [abs_le]; constructor <;> linarith
  have hzero : U (t, z) = 0 := by
    apply AdditiveShear.Boundary.candidate_zero_on_cube_boundary hU ht hcube
    refine ⟨i, ?_⟩
    rw [hz i]; simp [n, hy]
  have hp := periodic_lattice (periodic_slice hU.velocity_periodic ht) n y
  simpa [z, hzero] using hp.symm

/-- Line zeros: every line in a nonzero direction `d` meets a zero of the candidate. -/
theorem candidate_zero_on_line
    {ν : ℝ} {U f : VelocityField} {P : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {d : Space} (hd : d ≠ 0) (x : Space) :
    ∃ s : ℝ, U (t, x + s • d) = 0 := by
  have : ∃ i : Fin 3, d i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd (by ext i; simp [h i])
  obtain ⟨i, hi⟩ := this
  refine ⟨(1 / 2 - x i) / d i, candidate_zero_on_plane hU ht (i := i) ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Standard: if every `w ⟂ d` is orthogonal to `v`, then `v` is a multiple of `d`. -/
theorem multiple_of_perp {d v : Space} (hd : d ≠ 0)
    (h : ∀ w : Space, ⟪w, d⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0) : ∃ a : ℝ, v = a • d := by
  have hdd : (0 : ℝ) < ‖d‖ ^ 2 := by positivity
  refine ⟨⟪d, v⟫_ℝ / ‖d‖ ^ 2, ?_⟩
  set r := v - (⟪d, v⟫_ℝ / ‖d‖ ^ 2) • d with hr
  have hrd : ⟪r, d⟫_ℝ = 0 := by
    rw [hr, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm v d, div_mul_cancel₀ _ hdd.ne', sub_self]
  have h1 : ⟪r, v⟫_ℝ = 0 := h r hrd
  have h2 : ⟪r, r⟫_ℝ = 0 := by
    rw [hr, inner_sub_right, ← hr, h1, inner_smul_right, hrd]; ring
  have : r = 0 := inner_self_eq_zero.mp h2
  rw [hr] at this
  exact sub_eq_zero.mp this

theorem slab_sub_open {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    slab a b ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩

theorem slab_sub_pre {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    slab a b ⊆ preSingularDomain := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩

/-- Momentum subtraction: subtracting the two momentum equations and testing with `w ⟂ d`.
    Only `u - U ∈ span d` is used; no derivative of `H` is computed. -/
theorem projected_identity
    {ν : ℝ} {U f u : VelocityField} {P p : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    (hu : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    {k d : Space} (hkd : ⟪k, d⟫_ℝ = 0) (H : ℝ → ℝ → ℝ)
    (hshear : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (t, x) = U (t, x) + H t ⟪k, x⟫_ℝ • d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (w : Space) (hw : ⟪w, d⟫_ℝ = 0) (y : Space) :
    H t ⟪k, y⟫_ℝ * ⟪w, spatialDerivative U t y d⟫_ℝ +
      (⟪w, pressureGradient p t y⟫_ℝ - ⟪w, pressureGradient P t y⟫_ℝ) = 0 := by
  let ℓ : Space →L[ℝ] ℝ := innerSL ℝ w
  have hℓ : ∀ v, ℓ v = ⟪w, v⟫_ℝ := fun v => rfl
  have ha : 0 < t / 2 := by linarith [ht.1]
  have hb : (1 + t) / 2 < 1 := by linarith [ht.2]
  have hta : t ∈ Ioo (t / 2) ((1 + t) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUs : ContDiffOn ℝ ∞ U (slab (t / 2) ((1 + t) / 2)) :=
    hU.velocity_smooth.mono (slab_sub_pre ha hb)
  have hus : ContDiffOn ℝ ∞ u (slab (t / 2) ((1 + t) / 2)) :=
    hu.mono (slab_sub_open ha hb)
  have hUt : ContDiff ℝ ∞ (fun z : Space => U (t, z)) := spatial_smooth hUs (Ioo_subset_Icc_self hta)
  have hut : ContDiff ℝ ∞ (fun z : Space => u (t, z)) := spatial_smooth hus (Ioo_subset_Icc_self hta)
  have hWv : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : Space, ℓ ((u - U) (s, z)) = 0 := by
    intro s hs z
    rw [hℓ, Pi.sub_apply, hshear s hs z, add_sub_cancel_left, inner_smul_right, hw, mul_zero]
  -- time derivative of W is killed
  have hT : ℓ (temporalDerivative (u - U) t y) = 0 := by
    unfold temporalDerivative
    apply functional_fderiv_zero
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hWv s hs y
  -- spatial derivative of W is killed
  have hD : ∀ z v, ℓ (spatialDerivative (u - U) t z v) = 0 := by
    intro z v
    unfold spatialDerivative
    apply functional_fderiv_zero
    exact Filter.Eventually.of_forall (fun z' => hWv t ht z')
  -- Laplacian of W is killed
  have hL : ℓ (spatialLaplacian (u - U) t y) = 0 := by
    unfold spatialLaplacian
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply functional_fderiv_zero
    exact Filter.Eventually.of_forall (fun z => hD z (coordinateVector i))
  have hres := (hNS t ht y).trans (hU.navier_stokes t ht y).symm
  have hdiff : ℓ (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t y) -
      ℓ (NavierStokesR3.ProblemStatement.navierStokesResidual ν U P t y) = 0 := by
    rw [hres, sub_self]
  have hTsub := temporalDerivative_sub (x := y)
    (time_differentiable_at_interior hus hta y) (time_differentiable_at_interior hUs hta y)
  have hLsub := spatialLaplacian_sub hut hUt y
  have hAdv := advection_difference hut hUt y
  have hDsub := spatialDerivative_sub hut hUt y
  have hWy : (u - U) (t, y) = H t ⟪k, y⟫_ℝ • d := by
    rw [Pi.sub_apply, hshear t ht y, add_sub_cancel_left]
  have hAdvℓ : ℓ (advection u t y - advection U t y) =
      H t ⟪k, y⟫_ℝ * ℓ (spatialDerivative U t y d) := by
    rw [hAdv, map_add, hD y, add_zero, hWy, map_smul, map_smul, smul_eq_mul]
    have : spatialDerivative u t y d =
        spatialDerivative U t y d + spatialDerivative (u - U) t y d := by
      rw [hDsub]; simp
    rw [this, map_add, hD y, add_zero]
  have hexp : ℓ (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t y) -
      ℓ (NavierStokesR3.ProblemStatement.navierStokesResidual ν U P t y) =
      ℓ (temporalDerivative (u - U) t y) + ℓ (advection u t y - advection U t y) -
        ν * ℓ (spatialLaplacian (u - U) t y) +
        (ℓ (pressureGradient p t y) - ℓ (pressureGradient P t y)) := by
    rw [hTsub, hLsub]
    simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, map_add, map_sub,
      map_smul, smul_eq_mul]
    ring
  rw [hexp, hT, hL, hAdvℓ] at hdiff
  simpa [hℓ] using (by linarith [hdiff] : H t ⟪k, y⟫_ℝ * ℓ (spatialDerivative U t y d) +
      (ℓ (pressureGradient p t y) - ℓ (pressureGradient P t y)) = 0)

theorem pressureGradient_periodic {times : Set ℝ} {p : PressureField}
    (hp : UnitSpatialPeriodsOn times p) {t : ℝ} (ht : t ∈ times) (y : Space) (j : Fin 3) :
    pressureGradient p t (y + coordinateVector j) = pressureGradient p t y := by
  unfold pressureGradient
  rw [periodic_fderiv (f := fun z : Space => p (t, z)) (fun z i => hp t ht z i) y j]

theorem spatialDerivative_periodic {times : Set ℝ} {U : VelocityField}
    (hU : UnitSpatialPeriodsOn times U) {t : ℝ} (ht : t ∈ times) (y : Space) (j : Fin 3) :
    spatialDerivative U t (y + coordinateVector j) = spatialDerivative U t y := by
  unfold spatialDerivative
  exact periodic_fderiv (f := fun z : Space => U (t, z)) (fun z i => hU t ht z i) y j

/-- The strong form: the slab theorem for the book's candidate, with no unproved hypothesis.
    For `0 < t < 1`, `d ≠ 0`, `⟪k,d⟫ = 0`, periodic `p`, and a competitor `u` smooth on
    the open slab with `u = U + H(t,⟪k,x⟫)d` there: a nonzero period difference of `H`
    at `⟪k,x⟫` forces `U(t,x) = 0`. -/
theorem shear_forces_zero
    {ν : ℝ} {U f u : VelocityField} {P p : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    (hu : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hpper : UnitSpatialPeriodsOn (Ioo (0 : ℝ) 1) p)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    {k d : Space} (hkd : ⟪k, d⟫_ℝ = 0) (hd : d ≠ 0) (H : ℝ → ℝ → ℝ)
    (hshear : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (t, x) = U (t, x) + H t ⟪k, x⟫_ℝ • d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : Fin 3) (x : Space)
    (hne : H t ⟪k, x + coordinateVector j⟫_ℝ ≠ H t ⟪k, x⟫_ℝ) : U (t, x) = 0 := by
  have htc : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self ht
  have ha : 0 < t / 2 := by linarith [ht.1]
  have hb : (1 + t) / 2 < 1 := by linarith [ht.2]
  have hta : t ∈ Icc (t / 2) ((1 + t) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUt : ContDiff ℝ ∞ (fun z : Space => U (t, z)) :=
    spatial_smooth (hU.velocity_smooth.mono (slab_sub_pre ha hb)) hta
  have hut : ContDiff ℝ ∞ (fun z : Space => u (t, z)) :=
    spatial_smooth (hu.mono (slab_sub_open ha hb)) hta
  let g : Space → ℝ := fun z => H t ⟪k, z⟫_ℝ
  have hdd : (0 : ℝ) < ‖d‖ ^ 2 := by positivity
  have hg : g = fun z => ⟪d, u (t, z) - U (t, z)⟫_ℝ / ‖d‖ ^ 2 := by
    funext z
    simp only [g]
    rw [hshear t ht z, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_assoc, div_self hdd.ne', mul_one]
  have hgc : Continuous g := by
    rw [hg]
    exact ((continuous_const.inner (hut.continuous.sub hUt.continuous)).div_const _)
  let S : Set Space := {z | g (z + coordinateVector j) ≠ g z}
  have hS : IsOpen S :=
    isOpen_ne_fun (hgc.comp (continuous_id.add continuous_const)) hgc
  have hginv : ∀ z : Space, ∀ s : ℝ, g (z + s • d) = g z := by
    intro z s
    simp only [g, inner_add_right, inner_smul_right, hkd, mul_zero, add_zero]
  have hinv : ∀ z ∈ S, ∀ s : ℝ, z + s • d ∈ S := by
    intro z hz s
    show g (z + s • d + coordinateVector j) ≠ g (z + s • d)
    rw [show z + s • d + coordinateVector j = (z + coordinateVector j) + s • d by abel,
      hginv, hginv]
    exact hz
  have hdir : ∀ z ∈ S, ∃ a : ℝ, fderiv ℝ (fun y : Space => U (t, y)) z d = a • d := by
    intro z hz
    apply multiple_of_perp hd
    intro w hw
    have h1 := projected_identity hU hu hNS hkd H hshear ht w hw z
    have h2 := projected_identity hU hu hNS hkd H hshear ht w hw (z + coordinateVector j)
    rw [spatialDerivative_periodic hU.velocity_periodic htc,
      pressureGradient_periodic hpper ht, pressureGradient_periodic hU.pressure_periodic htc] at h2
    have h3 : (g (z + coordinateVector j) - g z) *
        ⟪w, spatialDerivative U t z d⟫_ℝ = 0 := by
      simp only [g]; linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) hz
    · exact h
  have hdiv : ∀ z ∈ S, ∑ i : Fin 3,
      (fderiv ℝ (fun y : Space => U (t, y)) z (coordinateVector i)) i = 0 :=
    fun z _ => hU.divergence_free t htc z
  have hzero : ∀ z ∈ S, ∃ s : ℝ, (fun y : Space => U (t, y)) (z + s • d) = 0 :=
    fun z _ => candidate_zero_on_line hU htc hd z
  exact zero_on_slab (fun y : Space => U (t, y)) S d hd (hUt.differentiable (by simp))
    hS hinv hdiv hdir hzero x hne

/-- Orbit step for the corollary: where `U(t,·) ≠ 0`, the shear value and `U` are constant
    along every integer multiple of a coordinate vector. -/
theorem orbit_step {U : VelocityField} {t : ℝ} {g : Space → ℝ}
    (hper : ∀ z : Space, ∀ i : Fin 3, U (t, z + coordinateVector i) = U (t, z))
    (hStrong : ∀ z : Space, U (t, z) ≠ 0 → ∀ i : Fin 3, g (z + coordinateVector i) = g z)
    (z : Space) (hz : U (t, z) ≠ 0) (i : Fin 3) (n : ℤ) :
    g (z + n • coordinateVector i) = g z ∧ U (t, z + n • coordinateVector i) = U (t, z) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have e : z + ((m : ℤ) + 1) • coordinateVector i =
        (z + (m : ℤ) • coordinateVector i) + coordinateVector i := by rw [add_smul, one_smul]; abel
    have hne : U (t, z + (m : ℤ) • coordinateVector i) ≠ 0 := by rw [ih.2]; exact hz
    rw [e, hStrong _ hne i, hper]
    exact ih
  | pred m ih =>
    have e : z + (-(m : ℤ)) • coordinateVector i =
        (z + (-(m : ℤ) - 1) • coordinateVector i) + coordinateVector i := by
      rw [sub_smul, one_smul]; abel
    have hU1 : U (t, z + (-(m : ℤ) - 1) • coordinateVector i) = U (t, z) := by
      rw [← ih.2, e, hper]
    have hne : U (t, z + (-(m : ℤ) - 1) • coordinateVector i) ≠ 0 := by rw [hU1]; exact hz
    refine ⟨?_, hU1⟩
    rw [← ih.1, e, hStrong _ hne i]

theorem orbit_all {U : VelocityField} {t : ℝ} {g : Space → ℝ}
    (hper : ∀ z : Space, ∀ i : Fin 3, U (t, z + coordinateVector i) = U (t, z))
    (hStrong : ∀ z : Space, U (t, z) ≠ 0 → ∀ i : Fin 3, g (z + coordinateVector i) = g z)
    (x : Space) (hx : U (t, x) ≠ 0) (n : Fin 3 → ℤ) :
    g (x + ∑ i : Fin 3, n i • coordinateVector i) = g x := by
  rw [Fin.sum_univ_three]
  obtain ⟨g0, U0⟩ := orbit_step hper hStrong x hx 0 (n 0)
  have hx1 : U (t, x + n 0 • coordinateVector 0) ≠ 0 := by rw [U0]; exact hx
  obtain ⟨g1, U1⟩ := orbit_step hper hStrong _ hx1 1 (n 1)
  have hx2 : U (t, x + n 0 • coordinateVector 0 + n 1 • coordinateVector 1) ≠ 0 := by
    rw [U1]; exact hx1
  obtain ⟨g2, -⟩ := orbit_step hper hStrong _ hx2 2 (n 2)
  rw [← add_assoc, ← add_assoc, g2, g1, g0]

/-- An explicit integer shift into the unit cube `[0,1]^3`. -/
theorem cube_shift (x : Space) : ∃ n : Fin 3 → ℤ,
    (x + ∑ i : Fin 3, n i • coordinateVector i) ∈
      (EuclideanSpace.equiv (Fin 3) ℝ).symm '' (univ.pi fun _ => Icc (0 : ℝ) 1) := by
  refine ⟨fun i => -⌊x i⌋, ?_⟩
  refine ⟨EuclideanSpace.equiv (Fin 3) ℝ (x + ∑ i : Fin 3, (-⌊x i⌋) • coordinateVector i),
    ?_, (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply _⟩
  intro j _
  change (x + ∑ i : Fin 3, (-⌊x i⌋) • coordinateVector i) j ∈ Icc (0 : ℝ) 1
  rw [PiLp.add_apply, lattice_coord]
  have h1 := Int.floor_le (x j)
  have h2 := Int.lt_floor_add_one (x j)
  push_cast
  constructor <;> linarith

/-- The all-k corollary. For the book's candidate `U` there is no competitor `u`,
    smooth on the open slab `0 < t < 1`, continuous on `[0,1] × R³`, with periodic
    pressure, the same force, and `u = U + H(t,⟪k,x⟫)d` with `⟪k,d⟫ = 0`, for any
    `k`, `d` (including `d = 0` and `k = 0`). No growth condition on `u` is used. -/
theorem no_additive_shear_competitor
    {ν : ℝ} {U f u : VelocityField} {P p : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    (hu : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hcont : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hpper : UnitSpatialPeriodsOn (Ioo (0 : ℝ) 1) p)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    {k d : Space} (hkd : ⟪k, d⟫_ℝ = 0) (H : ℝ → ℝ → ℝ)
    (hshear : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (t, x) = U (t, x) + H t ⟪k, x⟫_ℝ • d) :
    False := by
  let C : Set Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm '' (univ.pi fun _ => Icc (0 : ℝ) 1)
  have hC : IsCompact C :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ C) := isCompact_Icc.prod hC
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (prod_mono subset_rfl (subset_univ C)))
  obtain ⟨t, x, ht, -, hbig⟩ := hU.speed_unbounded (2 * (max M 0) + 1) (by positivity) 1 one_pos
  have htc : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self ht
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hper : ∀ z : Space, ∀ i : Fin 3, U (t, z + coordinateVector i) = U (t, z) :=
    fun z i => hU.velocity_periodic t htc z i
  have hbound : ∀ z ∈ C, ‖u (t, z)‖ ≤ max M 0 :=
    fun z hz => (hM (t, z) ⟨htI, hz⟩).trans (le_max_left _ _)
  have hUlat : ∀ (z : Space) (n : Fin 3 → ℤ),
      U (t, z + ∑ i : Fin 3, n i • coordinateVector i) = U (t, z) :=
    fun z n => periodic_lattice (periodic_slice hU.velocity_periodic htc) n z
  have hxne : U (t, x) ≠ 0 := by
    intro h; rw [h, norm_zero] at hbig; linarith [le_max_right M 0]
  let g : Space → ℝ := fun z => H t ⟪k, z⟫_ℝ
  -- bound on the shear amplitude at x and on u(t,x)
  have hmain : ‖u (t, x)‖ ≤ max M 0 ∧ ‖g x • d‖ ≤ max M 0 := by
    by_cases hd : d = 0
    · subst hd
      obtain ⟨n, hn⟩ := cube_shift x
      have e1 := hbound _ hn
      rw [hshear t ht, smul_zero, add_zero, hUlat] at e1
      rw [hshear t ht]
      simp only [smul_zero, add_zero, norm_zero]
      exact ⟨e1, le_max_right _ _⟩
    · have hStrong : ∀ z : Space, U (t, z) ≠ 0 → ∀ i : Fin 3, g (z + coordinateVector i) = g z := by
        intro z hz i
        by_contra hne
        exact hz (shear_forces_zero hU hu hpper hNS hkd hd H hshear ht i z hne)
      have horb := orbit_all hper hStrong x hxne
      have horb' : ∀ n : Fin 3 → ℤ,
          H t ⟪k, x + ∑ i : Fin 3, n i • coordinateVector i⟫_ℝ = H t ⟪k, x⟫_ℝ := horb
      have hinvk : ∀ (z : Space) (s : ℝ), ⟪k, z + s • d⟫_ℝ = ⟪k, z⟫_ℝ := by
        intro z s; rw [inner_add_right, inner_smul_right, hkd, mul_zero, add_zero]
      obtain ⟨n, hn⟩ := cube_shift x
      have e1 := hbound _ hn
      rw [hshear t ht, hUlat, horb' n, ← hshear t ht] at e1
      obtain ⟨s, hs⟩ := candidate_zero_on_line hU htc hd x
      obtain ⟨n', hn'⟩ := cube_shift (x + s • d)
      have e2 := hbound _ hn'
      have hgs : H t ⟪k, x + s • d + ∑ i : Fin 3, n' i • coordinateVector i⟫_ℝ =
          H t ⟪k, x⟫_ℝ := by
        rw [show x + s • d + ∑ i : Fin 3, n' i • coordinateVector i =
            (x + ∑ i : Fin 3, n' i • coordinateVector i) + s • d by abel, hinvk, horb' n']
      rw [hshear t ht, hUlat, hs, zero_add, hgs] at e2
      exact ⟨e1, e2⟩
  have hUx : U (t, x) = u (t, x) - g x • d := by
    rw [hshear t ht x]; simp [g]
  have : ‖U (t, x)‖ ≤ 2 * max M 0 := by
    rw [hUx]
    calc ‖u (t, x) - g x • d‖ ≤ ‖u (t, x)‖ + ‖g x • d‖ := norm_sub_le _ _
      _ ≤ 2 * max M 0 := by linarith [hmain.1, hmain.2]
  linarith

/-- The same corollary for a competitor of the book's global class shape:
    smooth on the closed future domain `t ≥ 0`. -/
theorem no_additive_shear_global_competitor
    {ν : ℝ} {U f u : VelocityField} {P p : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    (hu : ContDiffOn ℝ ∞ u futureDomain)
    (hpper : UnitSpatialPeriodsOn (Ici (0 : ℝ)) p)
    (hNS : ∀ t ∈ Ioi (0 : ℝ), ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    {k d : Space} (hkd : ⟪k, d⟫_ℝ = 0) (H : ℝ → ℝ → ℝ)
    (hshear : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (t, x) = U (t, x) + H t ⟪k, x⟫_ℝ • d) :
    False := by
  have hsub1 : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ futureDomain :=
    prod_mono (fun s hs => le_of_lt hs.1) subset_rfl
  have hsub2 : Icc (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ futureDomain :=
    prod_mono (fun s hs => hs.1) subset_rfl
  exact no_additive_shear_competitor hU (hu.mono hsub1) (hu.continuousOn.mono hsub2)
    (fun s hs z i => hpper s (le_of_lt hs.1) z i) (fun s hs z => hNS s hs.1 z) hkd H hshear

end AdditiveShear

#print axioms AdditiveShear.zero_on_slab
#print axioms AdditiveShear.candidate_zero_on_line
#print axioms AdditiveShear.projected_identity
#print axioms AdditiveShear.shear_forces_zero
#print axioms AdditiveShear.no_additive_shear_competitor
#print axioms AdditiveShear.no_additive_shear_global_competitor

/-- Non-vacuous instance: for every ν > 0 the book's periodic corollary supplies a candidate
    (with its force), and for that force no additive-shear competitor of the global class
    shape exists. -/
theorem AdditiveShear.book_candidate_no_shear_competitor (ν : ℝ) (hν : 0 < ν) :
    ∃ (U : NavierStokes.ProblemStatement.VelocityField)
      (P : NavierStokes.ProblemStatement.PressureField)
      (f : NavierStokes.ProblemStatement.VelocityField)
      (K : Set NavierStokes.ProblemStatement.Space),
      NavierStokes.PeriodicPaper.CandidateProperties ν U P f K ∧
      ∀ (u : NavierStokes.ProblemStatement.VelocityField)
        (p : NavierStokes.ProblemStatement.PressureField)
        (k d : NavierStokes.ProblemStatement.Space) (H : ℝ → ℝ → ℝ),
        inner ℝ k d = 0 →
        ContDiffOn ℝ (⊤ : ℕ∞) u NavierStokes.ProblemStatement.futureDomain →
        NavierStokes.ProblemStatement.UnitSpatialPeriodsOn (Set.Ici (0 : ℝ)) p →
        (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x,
          NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, u (t, x) = U (t, x) + H t (inner ℝ k x) • d) →
        False := by
  obtain ⟨U, P, f, K, hc, -⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  exact ⟨U, P, f, K, hc, fun u p k d H hkd hu hp hNS hsh =>
    AdditiveShear.no_additive_shear_global_competitor hc hu hp hNS hkd H hsh⟩

#print axioms AdditiveShear.book_candidate_no_shear_competitor

/-! ## The bridge to the chapter 6 literal class

The chapter 6 literal class (`NSClose.LiteralSolution`, equivalently
`NSCloseBridge.VelocityUnrestricted`) writes fields space first, time second. Its force is
`Function.uncurry (toComparator f)`, built from the candidate's force `f` exactly as in
`ForcedBreakdown.forced_periodic_from_rest`. Reading a literal-class field in the candidate's
order is `fromComparator (curryField ·)`. -/

namespace AdditiveShear
open Set
open scoped InnerProductSpace ContDiff Laplacian
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper
open NavierStokes.ComparatorBridge JustCheckin.StatementBridge

/-- The momentum equation of a velocity-unrestricted solution, in the candidate's order. -/
theorem candidateOrder_momentum {ν : ℝ} {F u : JustCheckin.Velocity} {p : JustCheckin.Pressure}
    (h : NavierStokes.Comparator.NavierStokesExistenceAndSmoothness ν (fun _ => 0)
      (curryField F) (curryField u) (curryField p))
    {t : ℝ} (ht : 0 < t) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν
      (fromComparator (curryField u)) (fromComparator (curryField p)) t x = F (x, t) := by
  have hv := smooth_space_slice (fromComparator_smooth h.velocity_smooth) ht.le
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual
  rw [temporalDerivative_eq _ ht, NavierStokes.ComparatorBridge.laplacian_eq _ _ _ (hv.of_le (by
    exact (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)),
    NavierStokes.ComparatorBridge.gradient_eq]
  change derivWithin (curryField u x ·) (Ici 0) t +
      fderiv ℝ (curryField u · t) x (curryField u x t) -
      ν • Δ (curryField u · t) x + _root_.gradient (curryField p · t) x = curryField F x t
  rw [h.navier_stokes x t ht.le]
  abel

/-- Unit periods of a literal-class field carry over to the candidate's order. -/
theorem candidateOrder_periodic {E : Type*} {F : JustCheckin.SpaceTime → E}
    (hF : JustCheckin.Statement.Periodic F) :
    UnitSpatialPeriodsOn (Ici (0 : ℝ)) (fromComparator (curryField F)) := by
  intro t ht x i
  exact hF (x, t) ⟨mem_univ _, ht⟩ i

/-- The corollary for the chapter 6 literal class: for the candidate's force, written in the
    literal class's order, no literal-class solution has the additive-shear form. -/
theorem literal_no_additive_shear_competitor
    {ν : ℝ} {U f : VelocityField} {P : PressureField} {K : Set Space}
    (hU : CandidateProperties ν U P f K)
    {u : JustCheckin.Velocity} {p : JustCheckin.Pressure}
    (h : NSClose.LiteralSolution ν (Function.uncurry (toComparator f)) u p)
    {k d : Space} (hkd : ⟪k, d⟫_ℝ = 0) (H : ℝ → ℝ → ℝ)
    (hshear : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (x, t) = U (t, x) + H t ⟪k, x⟫_ℝ • d) :
    False := by
  have hu := (NSCloseBridge.unrestricted_of_literal ν _ u p h).1
  exact no_additive_shear_global_competitor (u := fromComparator (curryField u))
    (p := fromComparator (curryField p)) hU
    (fromComparator_smooth hu.velocity_smooth)
    (candidateOrder_periodic h.pressure_periodic)
    (fun t ht x => candidateOrder_momentum hu ht x)
    hkd H (fun t ht x => hshear t ht x)

/-- Chapter 6, in one statement. For every ν > 0 there are the book's periodic candidate
    `(U, P)` and its force `f` (OpenAI's construction, as ported) such that the literal force
    `Function.uncurry (toComparator f)` meets the printed force conditions, has no periodic
    solution from rest with periodic pressure, and has no velocity-unrestricted solution of
    the form `u(x,t) = U(t,x) + H(t,⟪k,x⟫) d` with `⟪k,d⟫ = 0`, for any `k`, `d` and `H`. -/
theorem chapter6_no_additive_shear (ν : ℝ) (hν : 0 < ν) :
    ∃ (U : VelocityField) (P : PressureField) (f : VelocityField) (K : Set Space),
      CandidateProperties ν U P f K ∧
      ForcedBreakdown.PrintedForce (Function.uncurry (toComparator f)) ∧
      ¬ (∃ u : JustCheckin.Velocity, ∃ p : JustCheckin.Pressure,
          JustCheckin.Statement.PrintedSolution ν (Function.uncurry (toComparator f)) u p ∧
            JustCheckin.Statement.Periodic p) ∧
      ∀ (u : JustCheckin.Velocity) (p : JustCheckin.Pressure) (k d : Space) (H : ℝ → ℝ → ℝ),
        NSCloseBridge.VelocityUnrestricted ν (Function.uncurry (toComparator f)) u p →
        ⟪k, d⟫_ℝ = 0 →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, u (x, t) = U (t, x) + H t ⟪k, x⟫_ℝ • d) →
        False := by
  obtain ⟨U, P, f, K, hc, hno⟩ := periodic_corollary ν hν
  have he := option_D_same_force_of_paper_candidate hc hno
  refine ⟨U, P, f, K, hc, (ForcedBreakdown.printed_force_iff_comparator _).mpr he.2.1, ?_, ?_⟩
  · rintro ⟨v, q, hsol⟩
    exact he.2.2 ⟨curryField v, curryField q, (periodic_solution_iff ν _ v q).mp hsol⟩
  · intro u p k d H hun hkd hsh
    exact literal_no_additive_shear_competitor hc
      (NSCloseBridge.literal_of_unrestricted ν _ u p hun) hkd H hsh

/-- Consistency check: the force of `chapter6_no_additive_shear` is a force of the book's
    headline statement `ForcedBreakdown.ForcedPeriodicStatement`. -/
theorem chapter6_force_is_headline_force : ForcedBreakdown.ForcedPeriodicStatement := by
  intro ν hν
  obtain ⟨_, _, f, _, _, hf, hno, _⟩ := chapter6_no_additive_shear ν hν
  exact ⟨_, hf, hno⟩

end AdditiveShear

#print axioms AdditiveShear.candidateOrder_momentum
#print axioms AdditiveShear.candidateOrder_periodic
#print axioms AdditiveShear.literal_no_additive_shear_competitor
#print axioms AdditiveShear.chapter6_no_additive_shear
#print axioms AdditiveShear.chapter6_force_is_headline_force

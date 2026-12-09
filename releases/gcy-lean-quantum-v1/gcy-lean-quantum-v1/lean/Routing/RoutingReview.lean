import ExactRouting

/-! Extensions to the exact routing algebra.
The analytic integral/decay bridge remains an explicit premise.
No admissions or additional axioms. -/

namespace ExactRouting

section JointPorts
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {J : Type*}

def jointInvisible (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ) : Submodule ℂ V :=
  ⨅ j, invisible G (φ j)

theorem mem_jointInvisible {G : V →ₗ[ℂ] V} {φ : J → V →ₗ[ℂ] ℂ} {x : V} :
    x ∈ jointInvisible G φ ↔ ∀ j, x ∈ invisible G (φ j) := by
  simp [jointInvisible, Submodule.mem_iInf]

theorem jointInvisible_mapsTo (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ) {x : V}
    (hx : x ∈ jointInvisible G φ) : G x ∈ jointInvisible G φ := by
  rw [mem_jointInvisible] at hx ⊢
  exact fun j => invisible_mapsTo G (φ j) (hx j)

theorem le_jointInvisible_of_invariant (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) (hS : ∀ x ∈ S, G x ∈ S)
    (hzero : ∀ j, S ≤ LinearMap.ker (φ j)) : S ≤ jointInvisible G φ := by
  intro x hx
  rw [mem_jointInvisible]
  exact fun j => le_invisible_of_invariant G (φ j) S hS (hzero j) hx

/-- Any linear feedback vanishing on the common port kernel preserves joint
invisibility. This covers simultaneous damping at any finite set of wrong ports. -/
theorem jointInvisible_add_feedback (G B : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ)
    (hB : ∀ x, (∀ j, φ j x = 0) → B x = 0) :
    jointInvisible (G + B) φ = jointInvisible G φ := by
  apply le_antisymm
  · apply le_jointInvisible_of_invariant
    · intro x hx
      have hz : ∀ j, φ j x = 0 := fun j =>
        LinearMap.mem_ker.1 (invisible_le_ker _ _ ((mem_jointInvisible.1 hx) j))
      have heq : G x = (G + B) x := by simp [LinearMap.add_apply, hB x hz]
      rw [heq]
      exact jointInvisible_mapsTo _ _ hx
    · intro j x hx
      exact invisible_le_ker _ _ ((mem_jointInvisible.1 hx) j)
  · apply le_jointInvisible_of_invariant
    · intro x hx
      have hz : ∀ j, φ j x = 0 := fun j =>
        LinearMap.mem_ker.1 (invisible_le_ker _ _ ((mem_jointInvisible.1 hx) j))
      have heq : (G + B) x = G x := by simp [LinearMap.add_apply, hB x hz]
      rw [heq]
      exact jointInvisible_mapsTo _ _ hx
    · intro j x hx
      exact invisible_le_ker _ _ ((mem_jointInvisible.1 hx) j)

theorem jointInvisible_add_port_damping [Fintype J]
    (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ) (u : J → V) (c : J → ℂ) :
    jointInvisible (G + ∑ j, c j • LinearMap.smulRight (φ j) (u j)) φ =
      jointInvisible G φ := by
  apply jointInvisible_add_feedback
  intro x hx
  simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, hx]

end JointPorts

section FiniteMoments
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V] {J : Type*} [Fintype J] [DecidableEq J]

/-- Explicit finite-moment version of the conditional exact routing iff. -/
theorem captureIsIdentity_iff_finite_moments
    {G : V →ₗ[ℂ] V} {φ : J → V →ₗ[ℂ] ℂ} (C : CaptureData G φ)
    (storage : Submodule ℂ V) (x : J → V)
    (hpark : ∀ l, x l ∈ storage) (hunit : ∀ l, ‖x l‖ = 1) :
    CaptureIsIdentity C x ↔
      ∀ l, x l ∈ C.bright ∧
        ∀ j, j ≠ l → ∀ k : ℕ, k < Module.finrank ℂ V → φ j ((G ^ k) (x l)) = 0 := by
  rw [captureIsIdentity_iff C storage x hpark hunit]
  constructor
  · intro h l
    obtain ⟨_, hi, hb⟩ := mem_routingSpace.1 (h l)
    exact ⟨hb, fun j hj k _ => mem_invisible.1 (hi j hj) k⟩
  · intro h l
    rw [mem_routingSpace]
    refine ⟨hpark l, ?_, (h l).1⟩
    intro j hj
    rw [← invisibleUpTo_finrank_eq G (φ j), mem_invisibleUpTo]
    exact (h l).2 j hj

end FiniteMoments

section OutputOrthogonality
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- An output-space inner-product balance supplies the missing orthogonality
bridge. Instantiating it by continuous emitted waveforms is still analytic work. -/
theorem routingSpace_orthogonal_of_output_balance
    {G : V →ₗ[ℂ] V} {φ : J → V →ₗ[ℂ] ℂ} (C : CaptureData G φ)
    (storage : Submodule ℂ V) (T : J → V →ₗ[ℂ] W)
    (hzero : ∀ j x, x ∈ invisible G (φ j) → T j x = 0)
    (hbalance : ∀ x ∈ C.bright, ∀ y ∈ C.bright,
      (∑ j, inner ℂ (T j x) (T j y)) = inner ℂ x y)
    {l m : J} (hlm : l ≠ m) {x y : V}
    (hx : x ∈ routingSpace C storage l) (hy : y ∈ routingSpace C storage m) :
    inner ℂ x y = 0 := by
  obtain ⟨_, hxi, hxb⟩ := mem_routingSpace.1 hx
  obtain ⟨_, hyi, hyb⟩ := mem_routingSpace.1 hy
  rw [← hbalance x hxb y hyb]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = l
  · subst j
    rw [hzero l y (hyi l hlm)]
    simp
  · rw [hzero j x (hxi j hj)]
    simp

end OutputOrthogonality

end ExactRouting

namespace DiamondReview

/-- Residual fraction for the explicit remaining dark vector after a same-cell
link cut. The graph-to-template proof is written in proofs/diamond-chain.md. -/
theorem same_cell_release (k : ℕ) :
    1 - (1 : ℝ) / (k + 1) = (k : ℝ) / (k + 1) := by
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Residual fraction after a forward link cut, k cells remaining to the right. -/
theorem forward_release (k : ℕ) :
    1 - (4 : ℝ) / (k + 4) = (k : ℝ) / (k + 4) := by
  have h : (k : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  <;> ring

end DiamondReview

#print axioms ExactRouting.jointInvisible_mapsTo
#print axioms ExactRouting.le_jointInvisible_of_invariant
#print axioms ExactRouting.jointInvisible_add_feedback
#print axioms ExactRouting.jointInvisible_add_port_damping
#print axioms ExactRouting.captureIsIdentity_iff_finite_moments
#print axioms ExactRouting.routingSpace_orthogonal_of_output_balance
#print axioms DiamondReview.same_cell_release
#print axioms DiamondReview.forward_release

import Mathlib

namespace GcyNegProof

/-- The false non-closed variant on `ℓ²(ℕ, ℂ)`: omitting `IsClosed` from `Statement.OnL2`. -/
def GcyStrongerNoClosed : Prop :=
  ∃ T : ↥(lp (fun _ : ℕ => ℂ) 2) →L[ℂ] ↥(lp (fun _ : ℕ => ℂ) 2),
    ∀ M : Submodule ℂ ↥(lp (fun _ : ℕ => ℂ) 2),
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

private lemma submodule_interior_empty {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (hne : S ≠ ⊤) : interior (S : Set E) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
  rcases hz with ⟨r, hr, hball⟩
  apply hne
  rw [Submodule.eq_top_iff']
  intro y
  have hzS : z ∈ S := hball (Metric.mem_ball_self hr)
  let c : ℂ := ((r / (2 * (‖y‖ + 1))) : ℝ)
  have hc0 : c ≠ 0 := by
    have : (0 : ℝ) < r / (2 * (‖y‖ + 1)) := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hnorm : ‖z + c • y - z‖ < r := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpos : 0 < ‖y‖ + 1 := by positivity
    calc (r / (2 * (‖y‖ + 1))) * ‖y‖
        < (r / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by gcongr; linarith
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  have hyz : z + c • y ∈ S := hball (mem_ball_iff_norm.mpr hnorm)
  have hcy : c • y ∈ S := by
    simpa [add_sub_cancel_left] using S.sub_mem hyz hzS
  have hmem := S.smul_mem c⁻¹ hcy
  rwa [inv_smul_smul₀ hc0] at hmem

lemma span_range_not_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hInf : ¬ FiniteDimensional ℂ E) (f : ℕ → E) :
    Submodule.span ℂ (Set.range f) ≠ ⊤ := by
  intro htop
  let S : ℕ → Submodule ℂ E := fun n => Submodule.span ℂ (Set.range fun k : Fin n => f k.1)
  have hfd : ∀ n, FiniteDimensional ℂ (S n) := fun n =>
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hclosed : ∀ n, IsClosed (S n : Set E) := fun n => by
    let _ := hfd n
    exact Submodule.closed_of_finiteDimensional (S n)
  have hne : ∀ n, S n ≠ ⊤ := by
    intro n htopS
    apply hInf
    have hfdTop : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := htopS ▸ hfd n
    exact (Submodule.topEquiv (R := ℂ) (M := E)).finiteDimensional
  have hint : ∀ n, interior (S n : Set E) = ∅ := fun n => submodule_interior_empty (S n) (hne n)
  have hunion : (⋃ n, (S n : Set E)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    have hx : x ∈ Submodule.span ℂ (Set.range f) := htop ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, hc⟩
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range c.support
    refine ⟨m, ?_⟩
    rw [← hc]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp (hm hk)⟩, rfl⟩
  have hbaire := dense_iUnion_interior_of_closed hclosed hunion
  simp only [hint, Set.iUnion_empty] at hbaire
  exact hbaire.nonempty.ne_empty rfl

private lemma l2_not_fd : ¬ FiniteDimensional ℂ ↥(lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have ho : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : ↥(lp (fun _ : ℕ => ℂ) 2))) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  exact Module.Finite.not_linearIndependent_of_infinite _ ho.linearIndependent

/-- Pure-Mathlib refutation of the non-closed variant: for every bounded operator `T` on `ℓ²`,
the countable-dimensional algebraic orbit span of a nonzero vector is a proper nontrivial
`T`-invariant linear subspace (not required to be closed). -/
theorem not_GcyStrongerNoClosed : ¬ GcyStrongerNoClosed := by
  rintro ⟨T, hT⟩
  let x₀ : ↥(lp (fun _ : ℕ => ℂ) 2) := lp.single 2 0 (1 : ℂ)
  let M : Submodule ℂ ↥(lp (fun _ : ℕ => ℂ) 2) :=
    Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x₀)
  have hinv : ∀ y ∈ M, T y ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨n, rfl⟩
      refine Submodule.subset_span ⟨n + 1, ?_⟩
      simp [pow_succ']
    | zero => simp
    | add a b _ _ ha hb => simpa [map_add] using M.add_mem ha hb
    | smul c a _ ha => simpa [map_smul] using M.smul_mem c ha
  rcases hT M hinv with hbot | htop
  · have hxMem : x₀ ∈ M := Submodule.subset_span ⟨0, by simp⟩
    rw [hbot, Submodule.mem_bot] at hxMem
    have h0 : x₀ 0 = (0 : ℂ) := by rw [hxMem]; rfl
    have h1 : x₀ 0 = (1 : ℂ) := by simp [x₀, lp.single_apply]
    exact one_ne_zero (h1.symm.trans h0)
  · exact span_range_not_top l2_not_fd (fun n => (T ^ n) x₀) htop

end GcyNegProof

#print axioms GcyNegProof.not_GcyStrongerNoClosed

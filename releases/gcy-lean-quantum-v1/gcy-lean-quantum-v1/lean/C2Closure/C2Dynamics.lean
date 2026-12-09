import C2Projection

/-! Bind real receiver walks to the complex capture bridge. -/
noncomputable section
open Matrix Filter Topology NormedSpace
namespace C2Closure

def operator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : HC N →L[ℂ] HC N :=
  (Matrix.toEuclideanLin (fun i j => (A i j : ℂ))).toContinuousLinearMap

lemma operator_eC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    operator A (eC x) = eC (A.mulVec x) := by
  ext i
  change (∑ j, (A i j : ℂ) * (x j : ℂ)) = ((A.mulVec x) i : ℂ)
  simp [Matrix.mulVec, dotProduct]

lemma operator_symmetric {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ i j, A i j = A j i) :
    (operator A : HC N →ₗ[ℂ] HC N).IsSymmetric := by
  change (Matrix.toEuclideanLin (fun i j => (A i j : ℂ))).IsSymmetric
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  apply Matrix.ext
  intro i j
  change star (A j i : ℂ) = (A i j : ℂ)
  simp [hA j i]

lemma operator_powers {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (k : ℕ) :
    (operator A ^ k) (eC w) = eC (FiniteLadder.walk A w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, operator_eC]
      rfl

theorem receiver_columns_eq_walkSpace {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    columnsC (FiniteLadder.receiverMatrix A w) = BridgeProof.walkSpace (operator A) (eC w) := by
  change Submodule.span ℂ (Set.range fun j : Fin N => eC (FiniteLadder.walk A w j.val)) = _
  rw [BridgeProof.walkSpace_eq_first_powers]
  rw [show Module.finrank ℂ (HC N) = N from finrank_euclideanSpace_fin]
  congr 1
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,operator_powers A w k⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(operator_powers A w k).symm⟩

theorem capture_from_real_certificate {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (w s p : Fin N → ℝ) (q : ℝ)
    (hA : ∀ i j, A i j = A j i)
    (hs : dotProduct s s = 1)
    (hc : FiniteLadder.ProjectionClaim (FiniteLadder.receiverMatrix A w) s p q)
    (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => 1 - ‖exp (t • BridgeProof.gen (operator A) (eC w) γ) (eC s)‖ ^ 2)
      atTop (𝓝 q) := by
  have hsym := operator_symmetric A hA
  have hnorm : ‖eC s‖ = 1 := by
    have h := norm_sq_eC s
    rw [hs] at h
    nlinarith [norm_nonneg (eC s)]
  have hproj := projection_complex (FiniteLadder.receiverMatrix A w) s p q hc
  have hsplit := BridgeProof.capture_eq_walk_projection (eC w) hsym (eC s) hnorm
  have hspace : (BridgeProof.darkSpace (operator A) (eC w))ᗮ =
      columnsC (FiniteLadder.receiverMatrix A w) :=
    hsplit.2.trans (receiver_columns_eq_walkSpace A w).symm
  have horthproj : (BridgeProof.darkSpace (operator A) (eC w))ᗮ.starProjection (eC s) = eC p := by
    simpa only [hspace] using hproj.1
  have htarget : 1 - ‖(BridgeProof.darkSpace (operator A) (eC w)).starProjection (eC s)‖ ^ 2 = q := by
    rw [hsplit.1, horthproj, hproj.2]
  simpa only [htarget] using BridgeProof.capture_tendsto (eC w) γ hsym hγ (eC s)

end C2Closure

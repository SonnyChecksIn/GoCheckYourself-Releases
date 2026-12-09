import WalkCore
import BridgeProof.FirstPowers
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian

/-! Real certificates and complex Euclidean projections. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace C2Closure

abbrev HR (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev HC (N : ℕ) := EuclideanSpace ℂ (Fin N)

def eR {N : ℕ} (x : Fin N → ℝ) : HR N := WithLp.toLp 2 x
def eC {N : ℕ} (x : Fin N → ℝ) : HC N := WithLp.toLp 2 (fun i => (x i : ℂ))
def complexify {N : ℕ} (x : HR N) : HC N := eC (fun i => x i)

def columnsR {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Submodule ℝ (HR N) :=
  Submodule.span ℝ (Set.range fun j => eR (fun i => W i j))
def columnsC {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Submodule ℂ (HC N) :=
  Submodule.span ℂ (Set.range fun j => eC (fun i => W i j))

lemma inner_eR {N : ℕ} (x y : Fin N → ℝ) :
    inner ℝ (eR x) (eR y) = dotProduct x y := by
  simp [eR, PiLp.inner_apply, dotProduct, mul_comm]

lemma inner_eC {N : ℕ} (x y : Fin N → ℝ) :
    inner ℂ (eC x) (eC y) = ((dotProduct x y : ℝ) : ℂ) := by
  simp [eC, PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]

lemma norm_sq_eR {N : ℕ} (x : Fin N → ℝ) :
    ‖eR x‖ ^ 2 = dotProduct x x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [eR, dotProduct, pow_two]

lemma norm_sq_eC {N : ℕ} (x : Fin N → ℝ) :
    ‖eC x‖ ^ 2 = dotProduct x x := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [inner_eC]
  simp

lemma eR_mulVec {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) :
    eR (W.mulVec c) = ∑ j, c j • eR (fun i => W i j) := by
  ext i
  simp [eR, Matrix.mulVec, dotProduct, mul_comm]

lemma eC_mulVec {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) :
    eC (W.mulVec c) = ∑ j, (c j : ℂ) • eC (fun i => W i j) := by
  ext i
  simp [eC, Matrix.mulVec, dotProduct, mul_comm]

lemma projection_real {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (s p : Fin N → ℝ) (q : ℝ)
    (h : FiniteLadder.ProjectionClaim W s p q) :
    (columnsR W).starProjection (eR s) = eR p ∧ ‖eR p‖ ^ 2 = q := by
  rcases h with ⟨⟨c,hc⟩,ho,hn⟩
  have hp : eR p ∈ columnsR W := by
    rw [← hc, eR_mulVec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨?_, by rw [norm_sq_eR]; exact hn⟩
  apply (columnsR W).eq_starProjection_of_mem_of_inner_eq_zero hp
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      have hj : dotProduct (s-p) (fun i => W i j) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using ho (fun k => if k=j then 1 else 0)
      change inner ℝ (eR (s-p)) (eR (fun i => W i j)) = 0
      rw [inner_eR, hj]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [inner_smul_right,hx]

lemma projection_complex {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (s p : Fin N → ℝ) (q : ℝ)
    (h : FiniteLadder.ProjectionClaim W s p q) :
    (columnsC W).starProjection (eC s) = eC p ∧ ‖eC p‖ ^ 2 = q := by
  rcases h with ⟨⟨c,hc⟩,ho,hn⟩
  have hp : eC p ∈ columnsC W := by
    rw [← hc, eC_mulVec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨?_, by rw [norm_sq_eC]; exact hn⟩
  apply (columnsC W).eq_starProjection_of_mem_of_inner_eq_zero hp
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      have hj : dotProduct (s-p) (fun i => W i j) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using ho (fun k => if k=j then 1 else 0)
      have he : eC s - eC p = eC (s-p) := by ext i; simp [eC]
      rw [he]
      rw [inner_eC, hj]
      simp
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [inner_smul_right,hx]

theorem real_to_complex_projection {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (s p : Fin N → ℝ) (q : ℝ)
    (h : FiniteLadder.ProjectionClaim W s p q) :
    (columnsC W).starProjection (eC s) = complexify ((columnsR W).starProjection (eR s)) ∧
    ‖(columnsC W).starProjection (eC s)‖ ^ 2 = ‖(columnsR W).starProjection (eR s)‖ ^ 2 := by
  obtain ⟨hr,hnr⟩ := projection_real W s p q h
  obtain ⟨hc,hnc⟩ := projection_complex W s p q h
  rw [hr,hc]
  exact ⟨rfl,hnc.trans hnr.symm⟩

end C2Closure

import P03Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- Sonny. Fixed baseline and dimension lower bound before the search. -/
namespace P03
open scoped BigOperators Matrix

def baselineInverse : Matrix (Fin 10) (Fin 10) ℤ := ![
  ![6,0,0,0,0,0,0,0,0,0],
  ![-11,0,0,0,18,0,0,-9,0,2],
  ![-11,18,-9,2,0,0,0,0,0,0],
  ![6,0,0,0,-15,0,0,12,0,-3],
  ![12,-15,3,0,-15,18,-3,3,-3,0],
  ![6,-15,12,-3,0,0,0,0,0,0],
  ![-1,0,0,0,3,0,0,-3,0,1],
  ![-3,3,0,0,6,-6,0,-3,3,0],
  ![-3,6,-3,0,3,-6,3,0,0,0],
  ![-1,3,-3,1,0,0,0,0,0,0]]

theorem baseline_inverse : baselineInverse * evalMatrix baseline =
    (6 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by decide +kernel

theorem baseline_hits_of_six_ne_zero {K : Type*} [Field K] (h6 : (6 : K) ≠ 0) :
    Hits baseline K := by
  intro a _ hz
  have hi : baselineInverse.map (Int.castRingHom K) *
      (evalMatrix baseline).map (Int.castRingHom K) =
      (6 : K) • (1 : Matrix (Fin 10) (Fin 10) K) := by
    ext i j
    have h := congrArg (Int.castRingHom K)
      (congrFun (congrFun baseline_inverse i) j)
    simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using h
  have hv : ((evalMatrix baseline).map (Int.castRingHom K)).mulVec a = 0 := by
    funext r
    exact (value_eq_mulVec baseline a r).symm.trans (hz r)
  have h := congrArg (Matrix.mulVec (baselineInverse.map (Int.castRingHom K))) hv
  rw [Matrix.mulVec_mulVec, hi, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  funext i
  have hzero : (6 : K) * a i = 0 := by simpa using congrFun h i
  exact (mul_eq_zero.mp hzero).resolve_left h6

theorem baseline_hits {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ 5 ≤ p) : Hits baseline K := by
  have small : ∀ q : ℕ, 0 < q → q < 5 → (q : K) ≠ 0 := by
    intro q hq hlt hzero
    have hd := (CharP.cast_eq_zero_iff K p q).mp hzero
    rcases hp with rfl | hp
    · have : q = 0 := by simpa using hd
      omega
    · have := Nat.le_of_dvd hq hd
      omega
  have h2 : (2 : K) ≠ 0 := small 2 (by decide) (by decide)
  have h3 : (3 : K) ≠ 0 := small 3 (by decide) (by decide)
  apply baseline_hits_of_six_ne_zero
  have he : (6 : K) = 2 * 3 := by norm_num
  rw [he]
  exact mul_ne_zero h2 h3

theorem baseline_in_grid : InGrid baseline := by unfold InGrid; decide +kernel

noncomputable def embedCoeffs {k : ℕ} {K : Type*} [Field K]
    (s : Fin k → Fin 10) (v : Fin k → K) : Fin 10 → K :=
  fun j => ∑ i, if s i = j then v i else 0

theorem embedCoeffs_apply {k : ℕ} {K : Type*} [Field K]
    (s : Fin k → Fin 10) (hs : Function.Injective s) (v : Fin k → K) (i : Fin k) :
    embedCoeffs s v (s i) = v i := by
  classical
  simp [embedCoeffs, hs.eq_iff]

theorem embedCoeffs_sparse {k : ℕ} {K : Type*} [Field K]
    (s : Fin k → Fin 10) (v : Fin k → K) : sparse (embedCoeffs s v) k := by
  classical
  apply le_trans (Finset.card_le_card (show
      (Finset.univ.filter fun j => embedCoeffs s v j ≠ 0) ⊆
      Finset.univ.image s from ?_))
    (le_trans (Finset.card_image_le) (by simp))
  intro j hj
  by_contra hn
  have hne : ∀ i, s i ≠ j := by simpa using hn
  have hz : embedCoeffs s v j = 0 := by simp [embedCoeffs, hne]
  exact (Finset.mem_filter.mp hj).2 hz

theorem value_embedCoeffs {k : ℕ} {K : Type*} [Field K]
    (s : Fin k → Fin 10) (v : Fin k → K) (x y : K) :
    value (embedCoeffs s v) x y =
      ∑ i, v i * x ^ (monomials (s i)).1 * y ^ (monomials (s i)).2 := by
  classical
  simp only [value, P02.value, embedCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem selected_kernel_zero {k n : ℕ} {K : Type*} [Field K]
    (points : Fin n → Point) (hh : Hits points K)
    (s : Fin k → Fin 10) (hs : Function.Injective s) (hk : k ≤ 5)
    (v : Fin k → K)
    (hz : ∀ r, ∑ i, v i * ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2 = 0) : v = 0 := by
  have he := hh (embedCoeffs s v) (le_trans (embedCoeffs_sparse s v) hk)
    (fun r => (value_embedCoeffs s v _ _).trans (hz r))
  funext i
  have h := congrFun he (s i)
  simpa [embedCoeffs_apply s hs v i] using h

theorem hits_minimum_five {n : ℕ} {K : Type*} [Field K]
    (points : Fin n → Point) (hh : Hits points K) : 5 ≤ n := by
  let s : Fin 5 → Fin 10 := fun i => ⟨i.val, by omega⟩
  have hs : Function.Injective s := by
    intro a b h
    apply Fin.ext
    simpa [s] using congrArg (fun j : Fin 10 => j.val) h
  let M : Matrix (Fin n) (Fin 5) K := fun r i =>
    ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2
  have hi : Function.Injective M.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    apply selected_kernel_zero points hh s hs (by decide) v
    intro r
    have hr := congrFun hv r
    simpa [M, Matrix.mulVec, dotProduct, mul_assoc, mul_comm, mul_left_comm] using hr
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa using h

theorem selected_linear_injective {n k : ℕ} {K : Type*} [Field K]
    (points : Fin n → Point) (hh : Hits points K)
    (s : Fin k → Fin 10) (hs : Function.Injective s) (hk : k ≤ 5) :
    Function.Injective (Matrix.mulVecLin (fun r i =>
      ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  apply selected_kernel_zero points hh s hs hk v
  intro r
  have h := congrFun hv r
  simpa [Matrix.mulVec, dotProduct, mul_assoc, mul_comm, mul_left_comm] using h

theorem selected_row_nonzero {K : Type*} [Field K]
    (points : Fin 5 → Point) (hh : Hits points K)
    (s : Fin 5 → Fin 10) (hs : Function.Injective s) (r : Fin 5) :
    ∃ i, ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2 ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  let M : Matrix (Fin 5) (Fin 5) K := fun r i =>
    ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2
  have hi : Function.Injective M.mulVecLin := selected_linear_injective points hh s hs (by decide)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi (fun _ => (1 : K))
  have h := congrFun hv r
  have hz : M.mulVecLin v r = 0 := by
    change (∑ i, M r i * v i) = 0
    simp [M, hn]
  rw [hz] at h
  exact zero_ne_one h

theorem five_rows_x_ne_zero {K : Type*} [Field K]
    (points : Fin 5 → Point) (hh : Hits points K) (r : Fin 5) :
    ((points r).1 : K) ≠ 0 := by
  let s : Fin 5 → Fin 10 := ![2,4,5,7,8]
  have hs : Function.Injective s := by decide +kernel
  have hm : ∀ i, 0 < (monomials (s i)).1 := by decide +kernel
  intro hz
  obtain ⟨i, hi⟩ := selected_row_nonzero points hh s hs r
  exact hi (by simp [hz, zero_pow (Nat.ne_of_gt (hm i))])

theorem five_rows_y_ne_zero {K : Type*} [Field K]
    (points : Fin 5 → Point) (hh : Hits points K) (r : Fin 5) :
    ((points r).2 : K) ≠ 0 := by
  let s : Fin 5 → Fin 10 := ![1,3,4,6,7]
  have hs : Function.Injective s := by decide +kernel
  have hm : ∀ i, 0 < (monomials (s i)).2 := by decide +kernel
  intro hz
  obtain ⟨i, hi⟩ := selected_row_nonzero points hh s hs r
  exact hi (by simp [hz, zero_pow (Nat.ne_of_gt (hm i))])

theorem five_rows_positive {K : Type*} [Field K]
    (points : Fin 5 → Point) (hh : Hits points K) (r : Fin 5) :
    0 < (points r).1 ∧ 0 < (points r).2 := by
  constructor
  · have hn := five_rows_x_ne_zero points hh r
    by_contra h
    have hz : (points r).1 = 0 := by omega
    exact hn (by simp [hz])
  · have hn := five_rows_y_ne_zero points hh r
    by_contra h
    have hz : (points r).2 = 0 := by omega
    exact hn (by simp [hz])

theorem distinct_x_at_least_four {n : ℕ} {K : Type*} [Field K]
    (points : Fin n → Point) (hh : Hits points K) :
    4 ≤ (Finset.univ.image fun r => (points r).1).card := by
  classical
  let T : Finset ℕ := Finset.univ.image fun r => (points r).1
  let s : Fin 4 → Fin 10 := ![0,2,5,9]
  have hs : Function.Injective s := by decide +kernel
  have hm : ∀ i : Fin 4, monomials (s i) = (i.val, 0) := by decide +kernel
  let M : Matrix {x // x ∈ T} (Fin 4) K := fun x i => (x.val : K) ^ i.val
  have hi : Function.Injective M.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    apply selected_kernel_zero points hh s hs (by decide) v
    intro r
    let x : {x // x ∈ T} := ⟨(points r).1, by simp [T]⟩
    have h := congrFun hv x
    simpa [M, x, Matrix.mulVec, dotProduct, hm, mul_comm] using h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [T] using h

theorem distinct_y_at_least_four {n : ℕ} {K : Type*} [Field K]
    (points : Fin n → Point) (hh : Hits points K) :
    4 ≤ (Finset.univ.image fun r => (points r).2).card := by
  classical
  let T : Finset ℕ := Finset.univ.image fun r => (points r).2
  let s : Fin 4 → Fin 10 := ![0,1,3,6]
  have hs : Function.Injective s := by decide +kernel
  have hm : ∀ i : Fin 4, monomials (s i) = (0, i.val) := by decide +kernel
  let M : Matrix {y // y ∈ T} (Fin 4) K := fun y i => (y.val : K) ^ i.val
  have hi : Function.Injective M.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    apply selected_kernel_zero points hh s hs (by decide) v
    intro r
    let y : {y // y ∈ T} := ⟨(points r).2, by simp [T]⟩
    have h := congrFun hv y
    simpa [M, y, Matrix.mulVec, dotProduct, hm, mul_comm] using h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [T] using h

theorem five_rows_injective {K : Type*} [Field K]
    (points : Fin 5 → Point) (hh : Hits points K) : Function.Injective points := by
  classical
  let s : Fin 5 → Fin 10 := ![0,1,2,3,4]
  have hs : Function.Injective s := by decide +kernel
  let M : Matrix (Fin 5) (Fin 5) K := fun r i =>
    ((points r).1 : K) ^ (monomials (s i)).1 *
      ((points r).2 : K) ^ (monomials (s i)).2
  have hi : Function.Injective M.mulVecLin := selected_linear_injective points hh s hs (by decide)
  intro r t heq
  by_contra hne
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi (Pi.single r (1 : K))
  have hm : ∀ i, M r i = M t i := by intro i; simp [M, heq]
  have hsame : M.mulVecLin v r = M.mulVecLin v t := by
    change (∑ i, M r i * v i) = ∑ i, M t i * v i
    simp [hm]
  rw [hv] at hsame
  simpa [Pi.single_apply, hne, Ne.symm hne] using hsame

#print axioms baseline_hits
#print axioms hits_minimum_five
#print axioms five_rows_positive
#print axioms distinct_x_at_least_four
#print axioms distinct_y_at_least_four
#print axioms five_rows_injective
end P03

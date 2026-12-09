import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

                                                                                                   
noncomputable section
namespace JustExploringBarriers

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by simpa [abs_of_nonneg h0] using h1)
  have hh := (abs_le.mp h).2
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

def smallSpeed (b eps H gamma : ℝ) : ℝ := 1 + 40*b + (40*b*eps + 2*H)/gamma

theorem smallSpeed_pos {b eps H gamma : ℝ} (hb : 0 ≤ b) (he : 0 ≤ eps)
    (hH : 0 ≤ H) (hg : 0 < gamma) : 0 < smallSpeed b eps H gamma := by
  unfold smallSpeed
  positivity

theorem small_start_numeric {b eps H gamma : ℝ} (hb : 0 ≤ b) (he : 0 ≤ eps)
    (hH : 0 ≤ H) (hg : 0 < gamma) :
    Real.exp (20*b / smallSpeed b eps H gamma) *
      (eps + H / smallSpeed b eps H gamma) < eps + gamma := by
  let W := smallSpeed b eps H gamma
  have hW : 0 < W := smallSpeed_pos hb he hH hg
  have hN : 0 ≤ 40*b*eps+2*H := by positivity
  have hNdiv : 0 ≤ (40*b*eps+2*H)/gamma := div_nonneg hN hg.le
  have hbW : 40*b < W := by dsimp [W,smallSpeed]; linarith
  have hr : 40*b/W < 1 := (div_lt_one hW).mpr hbW
  have hx0 : 0 ≤ 20*b/W := by positivity
  have hx1 : 20*b/W ≤ 1 := by
    apply (div_le_iff₀ hW).mpr
    nlinarith
  have hexp : Real.exp (20*b/W) ≤ 1+40*b/W := by
    have h := exp_le_one_add_two_mul hx0 hx1
    convert h using 1 <;> ring
  have hHdiv : 0 ≤ H/W := div_nonneg hH hW.le
  have hmix : (1+40*b/W)*(H/W) ≤ 2*H/W := by
    calc
      (1+40*b/W)*(H/W) ≤ 2*(H/W) :=
        mul_le_mul_of_nonneg_right (by linarith : 1+40*b/W ≤ 2) hHdiv
      _ = 2*H/W := by ring
  have hNW : (40*b*eps+2*H)/W < gamma := by
    apply (div_lt_iff₀ hW).mpr
    have heq : gamma*W = gamma*(1+40*b)+(40*b*eps+2*H) := by
      dsimp [W,smallSpeed]
      field_simp
      <;> ring
    have hpos : 0 < gamma*(1+40*b) := by positivity
    nlinarith
  calc
    Real.exp (20*b/W)*(eps+H/W) ≤ (1+40*b/W)*(eps+H/W) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = eps + 40*b*eps/W + (1+40*b/W)*(H/W) := by ring
    _ ≤ eps + (40*b*eps+2*H)/W := by rw [add_div]; nlinarith
    _ < eps+gamma := by linarith

def reductionSpeed (b I H c : ℝ) : ℝ := 1 + 40*b + 24*Real.exp (20*I)*H/c

theorem reduction_numeric {b I H c : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H) (hc : 0 < c) :
    let W := reductionSpeed b I H c
    Real.exp (20*I+20*b/W)*H/W ≤ 2*Real.exp (20*I)*H/W ∧
      2*Real.exp (20*I)*H/W < c/12 := by
  dsimp only
  let W := reductionSpeed b I H c
  have hW : 0 < W := by dsimp [W,reductionSpeed]; positivity
  have hpos : 0 < Real.exp (20*I) := Real.exp_pos _
  have hterm : 0 ≤ 24*Real.exp (20*I)*H/c := by positivity
  have hbW : 40*b < W := by dsimp [W,reductionSpeed]; linarith
  have hx0 : 0 ≤ 20*b/W := by positivity
  have hx1 : 20*b/W ≤ 1 := by
    apply (div_le_iff₀ hW).mpr
    nlinarith
  have hxhalf : 20*b/W < 1/2 := by
    apply (div_lt_iff₀ hW).mpr
    nlinarith
  have hexp : Real.exp (20*b/W) ≤ 2 := by
    have h := exp_le_one_add_two_mul hx0 hx1
    linarith
  constructor
  · rw [Real.exp_add]
    have h := mul_le_mul_of_nonneg_left hexp hpos.le
    have hh := mul_le_mul_of_nonneg_right h hH
    exact div_le_div_of_nonneg_right (by nlinarith) hW.le
  · apply (div_lt_iff₀ hW).mpr
    have heq : c*W = c*(1+40*b)+24*Real.exp (20*I)*H := by
      dsimp [W,reductionSpeed]
      field_simp
      <;> ring
    have hrest : 0 < c*(1+40*b) := by positivity
    nlinarith

theorem reduction_zero_budget (b I c : ℝ) :
    let W := reductionSpeed b I 0 c
    Real.exp (20*I+20*b/W)*0/W = 0 ∧ 2*Real.exp (20*I)*0/W = 0 := by
  simp

end JustExploringBarriers
#print axioms JustExploringBarriers.exp_le_one_add_two_mul
#print axioms JustExploringBarriers.smallSpeed_pos
#print axioms JustExploringBarriers.small_start_numeric
#print axioms JustExploringBarriers.reduction_numeric
#print axioms JustExploringBarriers.reduction_zero_budget

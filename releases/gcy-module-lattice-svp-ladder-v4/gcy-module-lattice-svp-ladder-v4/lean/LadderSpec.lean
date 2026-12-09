/-
Zero-Mathlib Lean 4.34.1 soundness specification for GCY Module-Lattice SVP Ladder v1.
All theorems use pure constructive Nat arithmetic with [propext] only (no Classical.choice,
no Quot.sound, no sorryAx, no native_decide).
-/

namespace LadderSpec

/-- Scaling factor S = 2^32 matching SHIFT = 32 in ladder_verify.cpp. -/
def shiftScale : Nat := 4294967296

/--
If a candidate basis B has det(B)^2 = idx^2 * det(L)^2 with det(L)^2 > 0
and Bareiss elimination verifies det(B)^2 = det(L)^2, then the sublattice
index idx must equal 1 (B generates all of L, not a proper sublattice).
-/
theorem sublattice_index_eq_one_of_det_sq_eq
    (detB_sq detL_sq idx : Nat)
    (hpos : 0 < detL_sq)
    (hfac : detB_sq = idx * idx * detL_sq)
    (heq : detB_sq = detL_sq) : idx = 1 := by
  rw [heq] at hfac
  match idx with
  | 0 =>
    rw [Nat.zero_mul] at hfac
    exact absurd hfac (Nat.ne_of_gt hpos)
  | 1 => rfl
  | k + 2 =>
    have hk : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
    have h4 : 4 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hk hk
    have hm : 4 * detL_sq ≤ (k + 2) * (k + 2) * detL_sq := Nat.mul_le_mul_right detL_sq h4
    have h2 : detL_sq < 2 * detL_sq := by
      rw [Nat.two_mul]
      exact Nat.lt_add_of_pos_right hpos
    have h24 : 2 * detL_sq ≤ 4 * detL_sq := Nat.mul_le_mul_right detL_sq (by decide)
    have hlt : detL_sq < (k + 2) * (k + 2) * detL_sq :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2 h24) hm
    exact absurd hfac (Nat.ne_of_lt hlt)

/--
Any proper sublattice (index >= 2) strictly inflates det^2 by at least 4x.
-/
theorem proper_sublattice_det_sq_gt
    (detL_sq idx : Nat)
    (hpos : 0 < detL_sq)
    (hge : 2 ≤ idx) :
    detL_sq < idx * idx * detL_sq := by
  have h4 : 4 ≤ idx * idx := Nat.mul_le_mul hge hge
  have hm : 4 * detL_sq ≤ idx * idx * detL_sq := Nat.mul_le_mul_right detL_sq h4
  have h2 : detL_sq < 2 * detL_sq := by
    rw [Nat.two_mul]
    exact Nat.lt_add_of_pos_right hpos
  have h24 : 2 * detL_sq ≤ 4 * detL_sq := Nat.mul_le_mul_right detL_sq (by decide)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2 h24) hm

/--
Soundness of the two-step fixed-point lower-bound product in ladder_verify.cpp:
  sq = (d_lo * d_lo) / S
  add_lo = (sq * n_lo) / S
Given 0 <= d_lo <= d_true and 0 <= n_lo <= n_true, we have
  add_lo * S * S <= d_true * d_true * n_true.
-/
theorem scaled_interval_step_sound
    (S d_lo d_true n_lo n_true : Nat)
    (hd : d_lo ≤ d_true)
    (hn : n_lo ≤ n_true) :
    (((d_lo * d_lo) / S) * n_lo / S) * S * S ≤ d_true * d_true * n_true := by
  have h1 : (((d_lo * d_lo) / S) * n_lo / S) * S ≤ ((d_lo * d_lo) / S) * n_lo :=
    Nat.div_mul_le_self _ S
  have h2 : ((((d_lo * d_lo) / S) * n_lo / S) * S) * S ≤ (((d_lo * d_lo) / S) * n_lo) * S :=
    Nat.mul_le_mul_right S h1
  have h3 : (((d_lo * d_lo) / S) * n_lo) * S = (((d_lo * d_lo) / S) * S) * n_lo := by
    rw [Nat.mul_right_comm]
  have h4 : (((d_lo * d_lo) / S) * S) * n_lo ≤ (d_lo * d_lo) * n_lo :=
    Nat.mul_le_mul_right n_lo (Nat.div_mul_le_self (d_lo * d_lo) S)
  have h5 : (d_lo * d_lo) * n_lo ≤ (d_true * d_true) * n_true :=
    Nat.mul_le_mul (Nat.mul_le_mul hd hd) hn
  exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 h5)

/--
Additive interval pruning soundness:
If partial_lo <= S * true_norm_sq and S * R2 < partial_lo,
then R2 < true_norm_sq, so pruning the subtree is mathematically sound.
-/
theorem pruning_exclusion_sound
    (S R2 partial_lo true_norm_sq : Nat)
    (hle : partial_lo ≤ S * true_norm_sq)
    (hgt : S * R2 < partial_lo) :
    R2 < true_norm_sq := by
  have hmul : S * R2 < S * true_norm_sq := Nat.lt_of_lt_of_le hgt hle
  exact Decidable.byContradiction fun hnot =>
    Nat.not_le_of_lt hmul (Nat.mul_le_mul_left S (Nat.le_of_not_lt hnot))

/--
T3 (EXACT_LAMBDA1) soundness:
If a nonzero witness has squared norm N = r_low + 1, every nonzero lattice vector
has squared norm > r_low, and min_n2 <= N, then min_n2 = N.
-/
theorem t3_exact_lambda1_sound
    (r_low witness_n2 min_n2 : Nat)
    (hgap : witness_n2 = r_low + 1)
    (hlb : r_low < min_n2)
    (hub : min_n2 ≤ witness_n2) :
    min_n2 = witness_n2 := by
  have hsucc : r_low + 1 ≤ min_n2 := Nat.succ_le_of_lt hlb
  rw [← hgap] at hsucc
  exact Nat.le_antisymm hub hsucc

/--
T5 (T2+T1 gap) rational soundness:
If r_low < lam1_sq <= r_upper and 10^6 * r_upper <= gamma_milli^2 * r_low,
then lam1^2 is strictly bracketed by (r_low, (gamma_milli/1000)^2 * r_low].
-/
theorem gap_factor_rational_sound
    (r_low r_upper lam1_sq gamma_milli : Nat)
    (hlb : r_low < lam1_sq)
    (hub : lam1_sq ≤ r_upper)
    (hrat : 1000000 * r_upper ≤ gamma_milli * gamma_milli * r_low) :
    1000000 * r_low < 1000000 * lam1_sq ∧
    1000000 * lam1_sq ≤ gamma_milli * gamma_milli * r_low := by
  refine ⟨Nat.mul_lt_mul_of_pos_left hlb (by decide), ?_⟩
  have h1 : 1000000 * lam1_sq ≤ 1000000 * r_upper := Nat.mul_le_mul_left 1000000 hub
  exact Nat.le_trans h1 hrat

end LadderSpec

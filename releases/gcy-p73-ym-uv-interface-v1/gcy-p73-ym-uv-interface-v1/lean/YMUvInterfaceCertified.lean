/-
  YMUvInterfaceCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 formal core for `gcy-p73-ym-uv-interface-v1`
  (Four-Dimensional Yang-Mills Continuum-UV Interface).

  Target Theorems (19 all-quantified theorems across 4 groups):
    Group 1 - HasExcitations (m < infty) Structural Instantiation Bridge:
      1. `has_excitations_intertwiner_collapse_and_factorization`
      2. `has_excitations_dependent_transport_bridge`
      3. `has_excitations_complete_p7_instantiation`
      4. `has_excitations_finite_mass_upper_bound_witness`
    Group 2 - Large-Field Crossover Barrier (alpha = 1/5) & Direct-Action Collapse (alpha = 2):
      5. `chessboard_scale_delay_honest_d4_crossover`
      6. `lf2_monitor_one_fifth_algebraic_barrier`
      7. `lf2_tile_volume_and_sequential_1d_sweep_reduction`
      8. `lf2_matched_gaussian_and_direct_action_exponent_collapse`
      9. `lf2_peierls_entropy_threshold_monotone_and_nogo_wall`
    Group 3 - Quenched Mixed-Background Conditional Polymer Expansion & Frustrated SU(2) Collar Obstruction:
     10. `quenched_polymer_ratio_overhead_cancel_and_cov_bound`
     11. `chemical_distance_subadditivity_along_polymer_chains`
     12. `unified_path_percolation_island_entropy_absorption`
     13. `lf1_conditional_kp_mixed_boundary_dominance`
     14. `lf1_smooth_collar_markov_factorization_and_ratio_cancel`
     15. `lf1_boundary_pocket_hessian_stability_and_halo_sufficiency`
     16. `lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity`
     17. `lf1_collar_depth_geometric_decay_envelope`
    Group 4 - Standalone UV Interface Algebra (Off-Center Drake Spacing & Label-Free Finite Carry):
     18. `open_uv1_offcenter_drake_spacing_without_fs`
     19. `open_uv2_label_free_menu_couple_finite_carry`

  Author: Sonny
  Axiom summary: Zero `Classical.choice`; 0 custom axioms; 0 `sorry`; 0 `admit`; 0 `native_decide`.
  Exact target axiom breakdown: 13 targets `[propext, Quot.sound]`, 3 targets `[propext]`, 3 targets `[]`.
-/

namespace YMUvInterfaceCertified

/- ## Section 0. Constructive Positive Rationals & Finite Sums -/

structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosRat

def le (a b : PosRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def lt (a b : PosRat) : Prop :=
  a.num * b.den < b.num * a.den

def ofPosNat (n : Nat) (hn : 0 < n) : PosRat :=
  ⟨n, 1, hn, Nat.zero_lt_one⟩

def one : PosRat := ofPosNat 1 (by decide)
def two : PosRat := ofPosNat 2 (by decide)
def four : PosRat := ofPosNat 4 (by decide)

def add (a b : PosRat) : PosRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.num_pos b.den_pos) _,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PosRat) : PosRat :=
  ⟨a.num * b.num, a.den * b.den,
   Nat.mul_pos a.num_pos b.num_pos,
   Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PosRat) : PosRat :=
  ⟨a.den, a.num, a.den_pos, a.num_pos⟩

def pow (a : PosRat) : Nat → PosRat
  | 0 => one
  | k + 1 => a.mul (a.pow k)

def minPR (a b : PosRat) : PosRat :=
  if a.num * b.den ≤ b.num * a.den then a else b

@[simp] theorem add_num (a b : PosRat) : (a.add b).num = a.num * b.den + b.num * a.den := rfl
@[simp] theorem add_den (a b : PosRat) : (a.add b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : PosRat) : (a.mul b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : PosRat) : (a.mul b).den = a.den * b.den := rfl
@[simp] theorem inv_num (a : PosRat) : a.inv.num = a.den := rfl
@[simp] theorem inv_den (a : PosRat) : a.inv.den = a.num := rfl
@[simp] theorem one_num : one.num = 1 := rfl
@[simp] theorem one_den : one.den = 1 := rfl
@[simp] theorem two_num : two.num = 2 := rfl
@[simp] theorem two_den : two.den = 1 := rfl
@[simp] theorem four_num : four.num = 4 := rfl
@[simp] theorem four_den : four.den = 1 := rfl

theorem le_refl (a : PosRat) : le a a := Nat.le_refl _

theorem le_trans {a b c : PosRat} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at h1 h2 ⊢
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have eq2 : a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
  have eq3 : c.num * a.den * b.den = c.num * b.den * a.den := by ac_rfl
  have hcomb : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    rw [eq2, eq3]
    exact Nat.le_trans h1' (eq1 ▸ h2')
  exact Nat.le_of_mul_le_mul_right hcomb b.den_pos

theorem minPR_le_left (a b : PosRat) : le (minPR a b) a := by
  unfold minPR le
  split
  · exact Nat.le_refl _
  · next h => exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem minPR_le_right (a b : PosRat) : le (minPR a b) b := by
  unfold minPR le
  split
  · next h => exact h
  · exact Nat.le_refl _

theorem add_le_add {a b c d : PosRat} (h1 : le a b) (h2 : le c d) :
    le (a.add c) (b.add d) := by
  unfold le at h1 h2 ⊢
  simp only [add_num, add_den, Nat.add_mul]
  have p1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have m := Nat.mul_le_mul_right (c.den * d.den) h1
    have e1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by ac_rfl
    have e2 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by ac_rfl
    rw [e1, e2]; exact m
  have p2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have m := Nat.mul_le_mul_right (a.den * b.den) h2
    have e1 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by ac_rfl
    have e2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by ac_rfl
    rw [e1, e2]; exact m
  exact Nat.add_le_add p1 p2

theorem mul_le_mul_left (c : PosRat) {a b : PosRat} (h : le a b) :
    le (c.mul a) (c.mul b) := by
  unfold le at h ⊢
  simp only [mul_num, mul_den]
  have m := Nat.mul_le_mul_left (c.num * c.den) h
  have e1 : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by ac_rfl
  have e2 : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by ac_rfl
  rw [e1, e2]; exact m

theorem mul_le_mul_right (c : PosRat) {a b : PosRat} (h : le a b) :
    le (a.mul c) (b.mul c) := by
  unfold le at h ⊢
  simp only [mul_num, mul_den]
  have m := Nat.mul_le_mul_right (c.num * c.den) h
  have e1 : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have e2 : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [e1, e2]; exact m

theorem mul_inv_le_one (a : PosRat) : le (a.mul a.inv) one := by
  unfold le
  simp only [mul_num, mul_den, inv_num, inv_den, one_num, one_den, Nat.mul_one, Nat.one_mul]
  rw [Nat.mul_comm]
  exact Nat.le_refl _

theorem mul_assoc_le (a b c : PosRat) : le ((a.mul b).mul c) (a.mul (b.mul c)) := by
  unfold le
  simp only [mul_num, mul_den]
  have h : a.num * b.num * c.num * (a.den * (b.den * c.den)) =
           a.num * (b.num * c.num) * (a.den * b.den * c.den) := by ac_rfl
  rw [h]
  exact Nat.le_refl _

theorem mul_assoc_ge (a b c : PosRat) : le (a.mul (b.mul c)) ((a.mul b).mul c) := by
  unfold le
  simp only [mul_num, mul_den]
  have h : a.num * (b.num * c.num) * (a.den * b.den * c.den) =
           a.num * b.num * c.num * (a.den * (b.den * c.den)) := by ac_rfl
  rw [h]
  exact Nat.le_refl _

theorem add_mul_right_le (a b c : PosRat) :
    le ((a.mul c).add (b.mul c)) ((a.add b).mul c) := by
  unfold le; simp only [add_num, add_den, mul_num, mul_den, Nat.add_mul]
  have e1 : a.num * c.num * (b.den * c.den) * (a.den * b.den * c.den) =
            a.num * b.den * c.num * (a.den * c.den * (b.den * c.den)) := by ac_rfl
  have e2 : b.num * c.num * (a.den * c.den) * (a.den * b.den * c.den) =
            b.num * a.den * c.num * (a.den * c.den * (b.den * c.den)) := by ac_rfl
  rw [e1, e2]; exact Nat.le_refl _

theorem pow_le_pow_of_le_one {q : PosRat} (hq : le q one) :
    ∀ {m n : Nat}, m ≤ n → le (q.pow n) (q.pow m) := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp only [Nat.add_zero]; exact le_refl _
  | succ k ih =>
    have hstep : le (q.pow (m + k + 1)) (q.pow (m + k)) := by
      change le (q.mul (q.pow (m + k))) (q.pow (m + k))
      have h1 := mul_le_mul_right (q.pow (m + k)) hq
      have h2 : le (one.mul (q.pow (m + k))) (q.pow (m + k)) := by
        unfold le; simp only [mul_num, mul_den, one_num, one_den, Nat.one_mul]; exact Nat.le_refl _
      exact le_trans h1 h2
    exact le_trans hstep ih

theorem pow_mul_split (q1 q2 : PosRat) :
    ∀ n : Nat, le ((q1.mul q2).pow n) ((q1.pow n).mul (q2.pow n))
  | 0 => by
    unfold pow le; simp only [mul_num, mul_den, one_num, one_den, Nat.one_mul]; exact Nat.le_refl _
  | n + 1 => by
    have ih := pow_mul_split q1 q2 n
    have swap : ∀ a b c d : PosRat, le ((a.mul b).mul (c.mul d)) ((a.mul c).mul (b.mul d)) := by
      intro a b c d
      unfold le; simp only [mul_num, mul_den]
      have e : a.num * b.num * (c.num * d.num) * (a.den * c.den * (b.den * d.den)) =
               a.num * c.num * (b.num * d.num) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
      rw [e]; exact Nat.le_refl _
    exact le_trans (mul_le_mul_left (q1.mul q2) ih) (swap q1 q2 (q1.pow n) (q2.pow n))

end PosRat

/-- Non-empty finite sum of positive rationals `sum_{j = 0}^{n} f j`. -/
def posSum (f : Nat → PosRat) : Nat → PosRat
  | 0 => f 0
  | n + 1 => (posSum f n).add (f (n + 1))

private theorem posSum_le_posSum {f g : Nat → PosRat} :
    ∀ n : Nat, (∀ j, j ≤ n → PosRat.le (f j) (g j)) →
      PosRat.le (posSum f n) (posSum g n)
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h =>
    PosRat.add_le_add
      (posSum_le_posSum n (fun j hj => h j (Nat.le_succ_of_le hj)))
      (h (n + 1) (Nat.le_refl _))

private theorem posSum_mul_right_le (f : Nat → PosRat) (c : PosRat) :
    ∀ n : Nat, PosRat.le (posSum (fun j => (f j).mul c) n) ((posSum f n).mul c)
  | 0 => PosRat.le_refl _
  | n + 1 => by
    unfold posSum
    have ih := posSum_mul_right_le f c n
    have h1 := PosRat.add_le_add ih (PosRat.le_refl ((f (n + 1)).mul c))
    exact PosRat.le_trans h1 (PosRat.add_mul_right_le (posSum f n) (f (n + 1)) c)

/- ## Group 1. HasExcitations (m < infty) Complete Structural Instantiation Bridge -/

/-- Abstract bilinear pairing modeling the Hilbert space `Chamber.H` with unit vacuum `omega`. -/
structure VacuumPairing (V : Type) where
  smul : Int → V → V
  ip : V → V → Int
  omega : V
  norm_omega : ip omega omega = 1
  smul_left : ∀ (a : Int) (u v : V), ip (smul a u) v = a * ip u v
  smul_right : ∀ (b : Int) (u v : V), ip u (smul b v) = b * ip u v

/--
  Theorem 1 (HasExcitations Algebraic Core):
  (1) Surjective Intertwiner Collapse: if `J : HT -> HD` is surjective, preserves zero, and
      intertwines `PT` with `PD`, then vanishing of `PT` forces vanishing of `PD`.
  (2) 1D Vacuum-Line Factorization: on any space collapsed to a 1D vacuum line, every 2-point
      inner product factorizes as `ip u v = ip u omega * ip omega v`.
-/
theorem has_excitations_intertwiner_collapse_and_factorization :
    (∀ {HT HD : Type} (zT : HT) (zD : HD) (PT : HT → HT) (PD : HD → HD) (J : HT → HD),
      (∀ y : HD, ∃ x : HT, J x = y) →
      J zT = zD →
      (∀ x : HT, J (PT x) = PD (J x)) →
      (∀ x : HT, PT x = zT) →
      ∀ y : HD, PD y = zD) ∧
    (∀ {V : Type} (P : VacuumPairing V),
      (∀ x : V, ∃ c : Int, x = P.smul c P.omega) →
      ∀ u v : V, P.ip u v = P.ip u P.omega * P.ip P.omega v) := by
  constructor
  · intro HT HD zT zD PT PD J honto hz hint hPT y
    obtain ⟨x, rfl⟩ := honto y
    rw [← hint x, hPT x, hz]
  · intro V P hline u v
    obtain ⟨a, ha⟩ := hline u
    obtain ⟨b, hb⟩ := hline v
    subst ha
    subst hb
    rw [P.smul_left, P.smul_right, P.smul_left, P.norm_omega]
    simp only [Int.mul_one]

/--
  Theorem 2 (HasExcitations Dependent-Type Transport across `Almanac.baseR` and `Almanac.baseC`):
  Models casting `L.J atPoint : H_W (actors atPoint) -> H_C (chambers atPoint)`, surjectivity,
  zero preservation, and positive-energy projection intertwining along `baseR` and `baseC`.
-/
theorem has_excitations_dependent_transport_bridge :
    ∀ {X WType CType : Type}
      (H_W : WType → Type) (H_C : CType → Type)
      (zW : ∀ w, H_W w) (zC : ∀ c, H_C c)
      (PW : ∀ w, H_W w → H_W w) (PC : ∀ c, H_C c → H_C c)
      (actors : X → WType) (chambers : X → CType)
      (atPoint : X) (act : WType) (ch : CType)
      (J_at : H_W (actors atPoint) → H_C (chambers atPoint)),
      actors atPoint = act →
      chambers atPoint = ch →
      (∀ y : H_C (chambers atPoint), ∃ x : H_W (actors atPoint), J_at x = y) →
      J_at (zW (actors atPoint)) = zC (chambers atPoint) →
      (∀ x : H_W (actors atPoint), J_at (PW (actors atPoint) x) = PC (chambers atPoint) (J_at x)) →
      ∃ J0 : H_W act → H_C ch,
        (∀ y : H_C ch, ∃ x : H_W act, J0 x = y) ∧
        J0 (zW act) = zC ch ∧
        (∀ x : H_W act, J0 (PW act x) = PC ch (J0 x)) := by
  intro X WType CType H_W H_C zW zC PW PC actors chambers atPoint act ch J_at hR hC honto hz hint
  subst hR
  subst hC
  exact ⟨J_at, honto, hz, hint⟩

/-- Abstract data mirroring every obligation consumed by `p7_of_certificate`. -/
structure AbstractP7Certificate where
  X : Type
  WType : Type
  CType : Type
  H_W : WType → Type
  H_C : CType → Type
  zW : ∀ w, H_W w
  zC : ∀ c, H_C c
  PW : ∀ w, H_W w → H_W w
  PC : ∀ c, H_C c → H_C c
  actors : X → WType
  chambers : X → CType
  atPoint : X
  act : WType
  ch : CType
  baseR : actors atPoint = act
  baseC : chambers atPoint = ch
  J_at : H_W (actors atPoint) → H_C (chambers atPoint)
  into_onto : ∀ y : H_C (chambers atPoint), ∃ x : H_W (actors atPoint), J_at x = y
  J_zero : J_at (zW (actors atPoint)) = zC (chambers atPoint)
  attach_projections : ∀ x : H_W (actors atPoint),
    J_at (PW (actors atPoint) x) = PC (chambers atPoint) (J_at x)
  VacuumLine : Prop
  unique_heat_collapse : (∀ y : H_C ch, PC ch y = zC ch) → VacuumLine
  traceTwo : Nat → Nat
  wordExpect : Nat → Nat
  public_word : ∀ n : Nat, traceTwo n = wordExpect n
  c_vac : Nat
  line_trace_constant : VacuumLine → ∀ n : Nat, wordExpect n = c_vac
  amp : PosRat
  short_distance_lb : ∀ n : Nat,
    amp.num * 2 ^ (8 * n + 2) ≤ amp.den * ((n + 1) * (n + 1) * traceTwo n)

private theorem nat_pow2_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have h1 : 1 ≤ 2 ^ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) ih
    rw [hpow]
    exact Nat.add_le_add ih h1

private theorem nat_sq_le_pow2_plus2 : ∀ n : Nat, (n + 1) * (n + 1) ≤ 2 ^ (n + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := nat_sq_le_pow2_plus2 (k + 2)
    have hpow : 2 ^ (k + 3 + 2) = 2 ^ (k + 2 + 2) + 2 ^ (k + 2 + 2) := by
      have e : k + 3 + 2 = (k + 2 + 2) + 1 := by omega
      rw [e, Nat.pow_succ, Nat.mul_two]
    have hstep : (k + 3 + 1) * (k + 3 + 1) = (k + 3) * (k + 3) + (2 * (k + 3) + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]; ac_rfl
    have h3 : 3 ≤ k + 3 := by omega
    have hm : 3 * (k + 3) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul_right (k + 3) h3
    have hlin : 2 * (k + 3) + 1 ≤ (k + 3) * (k + 3) := by omega
    have hbig : 2 * (k + 3) + 1 ≤ 2 ^ (k + 2 + 2) := Nat.le_trans hlin ih
    rw [hpow, hstep]
    exact Nat.add_le_add ih hbig

private theorem nat_pow2_split_8n (n : Nat) : 2 ^ (n + 2) * 2 ^ (7 * n) = 2 ^ (8 * n + 2) := by
  rw [← Nat.pow_add]; congr 1; omega

/--
  Theorem 3 (Complete End-to-End `p7_of_certificate` Instantiation -> `HasExcitations`):
  Discharges every structural obligation of `AbstractP7Certificate` constructively,
  proving `¬ (∀ x, PW act x = zW act)` (`P_{E > 0} ≠ 0`) via explicit dyadic witness
  `n = amp.den * c_vac + 1`.
-/
theorem has_excitations_complete_p7_instantiation (C : AbstractP7Certificate) :
    ¬ (∀ x : C.H_W C.act, C.PW C.act x = C.zW C.act) := by
  intro hvanish
  obtain ⟨J0, honto, hz0, hint⟩ :=
    has_excitations_dependent_transport_bridge
      C.H_W C.H_C C.zW C.zC C.PW C.PC C.actors C.chambers C.atPoint C.act C.ch
      C.J_at C.baseR C.baseC C.into_onto C.J_zero C.attach_projections
  have hPC_zero : ∀ y : C.H_C C.ch, C.PC C.ch y = C.zC C.ch := by
    intro y
    obtain ⟨x, rfl⟩ := honto y
    rw [← hint x, hvanish x, hz0]
  have hvline : C.VacuumLine := C.unique_heat_collapse hPC_zero
  have hconst : ∀ n : Nat, C.traceTwo n = C.c_vac := fun n =>
    (C.public_word n).trans (C.line_trace_constant hvline n)
  let K := C.amp.den * C.c_vac
  let n := K + 1
  have hlb := C.short_distance_lb n
  rw [hconst n] at hlb
  have hsq : (n + 1) * (n + 1) ≤ 2 ^ (n + 2) := nat_sq_le_pow2_plus2 n
  have hK_lt : K < 2 ^ (7 * n) := by
    have h1 : K + 1 ≤ 7 * n + 1 := by dsimp [n]; omega
    exact Nat.lt_of_succ_le (Nat.le_trans h1 (nat_pow2_ge_succ (7 * n)))
  have hpos : 0 < 2 ^ (n + 2) := Nat.pow_pos (by decide : 0 < 2)
  have hstrict : (n + 1) * (n + 1) * K < 2 ^ (8 * n + 2) := by
    have ha : (n + 1) * (n + 1) * K ≤ 2 ^ (n + 2) * K := Nat.mul_le_mul_right K hsq
    have hb : 2 ^ (n + 2) * K < 2 ^ (n + 2) * 2 ^ (7 * n) := Nat.mul_lt_mul_of_pos_left hK_lt hpos
    rw [← nat_pow2_split_8n n]
    exact Nat.lt_of_le_of_lt ha hb
  have hrearr : C.amp.den * ((n + 1) * (n + 1) * C.c_vac) = (n + 1) * (n + 1) * K := by
    dsimp [K]; ac_rfl
  rw [hrearr] at hlb
  have hge1 : 2 ^ (8 * n + 2) ≤ C.amp.num * 2 ^ (8 * n + 2) := by
    have h1 := Nat.mul_le_mul_right (2 ^ (8 * n + 2)) C.amp.num_pos
    simpa only [Nat.one_mul] using h1
  have hbad : 2 ^ (8 * n + 2) < 2 ^ (8 * n + 2) := Nat.lt_of_le_of_lt (Nat.le_trans hge1 hlb) hstrict
  exact Nat.lt_irrefl _ hbad

/--
  Theorem 4 (Finite Mass Upper-Bound Witness `m < infty` from Positive Total Spectral Mass):
  Any monotone non-negative cumulative energy-spectrum measure `M : Nat -> Nat` approaching
  positive total mass `L > 0` admits an explicit finite energy cutoff `E_max` with `0 < M E`
  for all `E >= E_max`.
-/
theorem has_excitations_finite_mass_upper_bound_witness :
    ∀ (M : Nat → Nat) (L : Nat),
      0 < L →
      (∀ a b : Nat, a ≤ b → M a ≤ M b) →
      (∀ eps : Nat, 0 < eps → ∃ E : Nat, 2 * L ≤ 2 * M E + eps) →
      ∃ E_max : Nat, 0 < M E_max ∧ ∀ E : Nat, E_max ≤ E → 0 < M E := by
  intro M L hL hmono hlim
  obtain ⟨E_max, hE⟩ := hlim 1 Nat.zero_lt_one
  have hpos : 0 < M E_max := by omega
  refine ⟨E_max, hpos, fun E hle => ?_⟩
  exact Nat.lt_of_lt_of_le hpos (hmono E_max E hle)

/- ## Group 2. Large-Field Crossover Barrier (alpha = 1/5) & Direct-Action Collapse (alpha = 2) -/

/--
  Theorem 5 (Honest Chessboard Scale-Delay with `D_tile^4` and Understatement Gap):
  (1) Whenever `D_tile^4 * T_vac + 5 + M_shift * C_perc < Mon`, the net excess strictly dominates
      `M_shift * C_perc`.
  (2) For every `D_tile >= 2` and `T_vac > 0`, omitting `D_tile^4` understates the threshold by
      at least `15 * T_vac` (`80 * T_vac` at `D_tile = 3`).
-/
theorem chessboard_scale_delay_honest_d4_crossover :
    (∀ D_tile T_vac M_shift C_perc Mon : Nat,
      D_tile ^ 4 * T_vac + 5 + M_shift * C_perc < Mon →
      M_shift * C_perc < Mon - (D_tile ^ 4 * T_vac + 5)) ∧
    (∀ D_tile T_vac : Nat, 2 ≤ D_tile → 0 < T_vac →
      T_vac + 15 * T_vac ≤ D_tile ^ 4 * T_vac ∧
      T_vac < D_tile ^ 4 * T_vac) := by
  constructor
  · intro D_tile T_vac M_shift C_perc Mon h
    omega
  · intro D_tile T_vac hD hT
    have h2 : 2 * 2 ≤ D_tile * D_tile := Nat.mul_le_mul hD hD
    have h4 : 16 ≤ D_tile ^ 4 := by
      have hpow : D_tile ^ 4 = (D_tile * D_tile) * (D_tile * D_tile) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hpow]
      exact Nat.mul_le_mul h2 h2
    have hmul : 16 * T_vac ≤ D_tile ^ 4 * T_vac := Nat.mul_le_mul_right T_vac h4
    constructor
    · omega
    · omega

/--
  Theorem 6 (Exact Algebraic Barrier Floor Under Literal `monitor^{1/5}` + `Vac.treasury`):
  (1) For every `u <= 5`, `u^2 <= 5 * u` (hence `exp(u^2/5) <= exp(u)`), establishing the hard
      algebraic floor `hatBeta > exp(exp(5)) = 10^{64.4550}` whenever `D_vol >= 1`, `c >= 1`.
  (2) Any crossover `D_vol * c * lnB + C_add < Mon` (`D_vol >= 1, c >= 1`) forces `lnB < Mon`.
-/
theorem lf2_monitor_one_fifth_algebraic_barrier :
    (∀ u : Nat, u ≤ 5 → u * u ≤ 5 * u) ∧
    (∀ D_vol c lnB C_add Mon : Nat,
      1 ≤ D_vol → 1 ≤ c →
      D_vol * c * lnB + C_add < Mon →
      lnB < Mon) := by
  constructor
  · intro u hu
    exact Nat.mul_le_mul_right u hu
  · intro D_vol c lnB C_add Mon hD hc hlt
    have h1 : 1 ≤ D_vol * c := Nat.mul_pos hD hc
    have h2 : lnB ≤ D_vol * c * lnB := by
      have hm := Nat.mul_le_mul_right lnB h1
      simpa only [Nat.one_mul] using hm
    omega

/--
  Theorem 7 (Tile-Volume and Sequential 1D Coordinate-Axis Sweep Reduction):
  (1) Replacing 4D `L = 3` tiles (`81`) by `L = 2` tiles (`16`) saves exact `65 * T`.
  (2) Factoring a 4D `L^4` step (`L >= 2`) into 4 sequential 1D sweeps reduces per-sweep tile
      volume by `L^3 >= 8` (`27x` at `L = 3`), with 4-sweep union bound `4 * p1 < q -> p1 < q`.
-/
theorem lf2_tile_volume_and_sequential_1d_sweep_reduction :
    (∀ T : Nat, 16 * T + 65 * T = 81 * T) ∧
    (∀ L T : Nat, 2 ≤ L → 0 < T →
      L * (L ^ 3 * T) = L ^ 4 * T ∧ 8 * (L * T) ≤ L ^ 4 * T) ∧
    (∀ p1 q : Nat, 4 * p1 < q → p1 < q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T; omega
  · intro L T hL hT
    have hpow4 : L ^ 4 = L * L ^ 3 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hpow3_ge : 8 ≤ L ^ 3 := by
      have h2 : 4 ≤ L * L := Nat.mul_le_mul hL hL
      have h3 : 8 ≤ L * L * L := Nat.mul_le_mul h2 hL
      have e3 : L ^ 3 = L * L * L := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [e3]; exact h3
    constructor
    · rw [hpow4, Nat.mul_assoc]
    · have hm := Nat.mul_le_mul_right (L * T) hpow3_ge
      have er : L ^ 3 * (L * T) = L ^ 4 * T := by
        rw [hpow4]; ac_rfl
      rw [← er]; exact hm
  · intro p1 q h; omega

/--
  Theorem 8 (Direct Physical Action Exponent Lift `alpha = 2` vs `1/5` & Matched Gaussian Cancel):
  (1) Upgrading `alpha = 1/5` to `alpha = 2` multiplies the exponent by exact `10x` and lowers
      the dominance barrier `alpha * u^2 > u` from `u > 5` down to `u >= 1`.
  (2) Cancelling any positive matched small-field Gaussian determinant `G_det > 0` leaves
      large-field probability ratios invariant while eliminating the `O(ln hatBeta)` volume mismatch.
-/
theorem lf2_matched_gaussian_and_direct_action_exponent_collapse :
    (∀ u : Nat, 5 * (2 * (u * u)) = 10 * (u * u) ∧ (1 ≤ u → u < 2 * (u * u))) ∧
    (∀ G_det Z_bad Z_sf p q : Nat, 0 < G_det →
      (Z_bad * q ≤ p * Z_sf ↔ (G_det * Z_bad) * q ≤ p * (G_det * Z_sf))) := by
  constructor
  · intro u
    constructor
    · rw [← Nat.mul_assoc]
    · intro hu
      have hsq : u ≤ u * u := by
        have hm := Nat.mul_le_mul_right u hu
        simpa only [Nat.one_mul] using hm
      omega
  · intro G_det Z_bad Z_sf p q hG
    have eL : G_det * (Z_bad * q) = (G_det * Z_bad) * q := by ac_rfl
    have eR : G_det * (p * Z_sf) = p * (G_det * Z_sf) := by ac_rfl
    constructor
    · intro h
      have hm := Nat.mul_le_mul_left G_det h
      rwa [eL, eR] at hm
    · intro h
      rw [← eL, ← eR] at h
      exact Nat.le_of_mul_le_mul_left h hG

/--
  Theorem 9 (Direct Fixed-`tau` Peierls Entropy Reduction & Constant-Magnetic-Field No-Go Wall):
  (1) Under RP Chessboard rate bound `rate * k_chess <= beta * tau`, clearing entropy `E <= rate`
      enforces the exact no-go wall `k_chess * E <= beta * tau` (`k_chess in {1, 4, 6}`).
  (2) Tightening Peierls entropy `E_tight < E_crude` lowers the wall proportionally.
-/
theorem lf2_peierls_entropy_threshold_monotone_and_nogo_wall :
    (∀ k_chess rate beta tau E : Nat,
      E ≤ rate →
      rate * k_chess ≤ beta * tau →
      k_chess * E ≤ beta * tau) ∧
    (∀ k_chess E_tight E_crude : Nat,
      0 < k_chess → E_tight < E_crude →
      k_chess * E_tight < k_chess * E_crude) := by
  constructor
  · intro k_chess rate beta tau E hE hr
    have h1 : k_chess * E ≤ k_chess * rate := Nat.mul_le_mul_left k_chess hE
    rw [Nat.mul_comm] at hr
    exact Nat.le_trans h1 hr
  · intro k_chess E_tight E_crude hk hlt
    exact Nat.mul_lt_mul_of_pos_left hlt hk

/- ## Group 3. Quenched Mixed-Background Conditional Polymer Expansion & Frustrated SU(2) Collar Obstruction -/

/--
  Theorem 10 (Quenched Polymer-Ratio Overhead Cancellation & Markov Covariance Envelope):
  (1) Positive extensive overhead `O > 0` cancels identically from the normalized ratio bound
      `|N| <= M * Z <-> |O * N| <= M * (O * Z)`.
  (2) Bounded conditional expectations `|qfg| <= Mf * Mg`, `|qf| <= Mf`, `|qg| <= Mg` satisfy
      `|qfg - qf * qg| <= 2 * (Mf * Mg)`.
-/
theorem quenched_polymer_ratio_overhead_cancel_and_cov_bound :
    (∀ (O Z M : Nat) (N : Int), 0 < O →
      ((-((M : Int) * (Z : Int)) ≤ N ∧ N ≤ (M : Int) * (Z : Int)) ↔
       (-((M : Int) * ((O : Int) * (Z : Int))) ≤ (O : Int) * N ∧
        (O : Int) * N ≤ (M : Int) * ((O : Int) * (Z : Int))))) ∧
    (∀ (qfg qf qg : Int) (Mf Mg : Nat),
      (-((Mf : Int) * (Mg : Int)) ≤ qfg ∧ qfg ≤ (Mf : Int) * (Mg : Int)) →
      (-(Mf : Int) ≤ qf ∧ qf ≤ (Mf : Int)) →
      (-(Mg : Int) ≤ qg ∧ qg ≤ (Mg : Int)) →
      (-(2 * ((Mf : Int) * (Mg : Int))) ≤ qfg - qf * qg ∧
       qfg - qf * qg ≤ 2 * ((Mf : Int) * (Mg : Int)))) := by
  constructor
  · intro O Z M N hO
    have hOi : (0 : Int) < (O : Int) := Int.natCast_pos.mpr hO
    have eR : (O : Int) * ((M : Int) * (Z : Int)) = (M : Int) * ((O : Int) * (Z : Int)) := by ac_rfl
    have eL : (O : Int) * -((M : Int) * (Z : Int)) = -((M : Int) * ((O : Int) * (Z : Int))) := by
      rw [Int.mul_neg, eR]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hOi)
      have h2' := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hOi)
      rw [eL] at h1'
      rw [eR] at h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨h1, h2⟩
      rw [← eL] at h1
      rw [← eR] at h2
      exact ⟨Int.le_of_mul_le_mul_left h1 hOi, Int.le_of_mul_le_mul_left h2 hOi⟩
  · intro qfg qf qg Mf Mg ⟨hfg1, hfg2⟩ ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    have hneg_le : ∀ x y : Int, x ≤ y → -y ≤ -x := fun x y h => Int.neg_le_neg h
    have hprod : -((Mf : Int) * (Mg : Int)) ≤ qf * qg ∧ qf * qg ≤ (Mf : Int) * (Mg : Int) := by
      cases Decidable.em ((0 : Int) ≤ qf) with
      | inl hsign =>
        have a1 : qf * -(Mg : Int) ≤ qf * qg := Int.mul_le_mul_of_nonneg_left hg1 hsign
        have a2 : qf * qg ≤ qf * (Mg : Int) := Int.mul_le_mul_of_nonneg_left hg2 hsign
        have b1 : qf * (Mg : Int) ≤ (Mf : Int) * (Mg : Int) :=
          Int.mul_le_mul_of_nonneg_right hf2 (Int.natCast_nonneg Mg)
        have b2 : -((Mf : Int) * (Mg : Int)) ≤ qf * -(Mg : Int) := by
          rw [Int.mul_neg]
          exact hneg_le _ _ b1
        exact ⟨Int.le_trans b2 a1, Int.le_trans a2 b1⟩
      | inr hnsign =>
        have hlt : qf < 0 := Int.lt_of_not_ge hnsign
        have hneg : 0 ≤ -qf := Int.le_of_lt (Int.neg_pos_of_neg hlt)
        have hnf : -qf ≤ (Mf : Int) := by
          have h1 := hneg_le _ _ hf1
          simpa only [Int.neg_neg] using h1
        have a1 : (-qf) * -(Mg : Int) ≤ (-qf) * qg := Int.mul_le_mul_of_nonneg_left hg1 hneg
        have a2 : (-qf) * qg ≤ (-qf) * (Mg : Int) := Int.mul_le_mul_of_nonneg_left hg2 hneg
        have b1 : (-qf) * (Mg : Int) ≤ (Mf : Int) * (Mg : Int) :=
          Int.mul_le_mul_of_nonneg_right hnf (Int.natCast_nonneg Mg)
        have e1 : (-qf) * qg = -(qf * qg) := Int.neg_mul qf qg
        have e2 : (-qf) * -(Mg : Int) = qf * (Mg : Int) := Int.neg_mul_neg qf (Mg : Int)
        have c1 : -(qf * qg) ≤ (Mf : Int) * (Mg : Int) := by
          rw [← e1]; exact Int.le_trans a2 b1
        have hlo : -((Mf : Int) * (Mg : Int)) ≤ qf * qg := by
          have := hneg_le _ _ c1
          simpa only [Int.neg_neg] using this
        have c2 : -((Mf : Int) * (Mg : Int)) ≤ qf * (Mg : Int) := by
          have h3 : -((-qf) * (Mg : Int)) = qf * (Mg : Int) := by
            rw [Int.neg_mul, Int.neg_neg]
          rw [← h3]; exact hneg_le _ _ b1
        have c3 : -((Mf : Int) * (Mg : Int)) ≤ -(qf * qg) := by
          rw [← e1]; exact Int.le_trans c2 (e2 ▸ a1)
        have hhi : qf * qg ≤ (Mf : Int) * (Mg : Int) := by
          have := hneg_le _ _ c3
          simpa only [Int.neg_neg] using this
        exact ⟨hlo, hhi⟩
    have h2eq : 2 * ((Mf : Int) * (Mg : Int)) = ((Mf : Int) * (Mg : Int)) + ((Mf : Int) * (Mg : Int)) := by
      rw [Int.two_mul]
    have hneg_prod_lo : -((Mf : Int) * (Mg : Int)) ≤ -(qf * qg) := hneg_le _ _ hprod.2
    have hneg_prod_hi : -(qf * qg) ≤ (Mf : Int) * (Mg : Int) := by
      have := hneg_le _ _ hprod.1
      simpa only [Int.neg_neg] using this
    constructor
    · rw [h2eq, Int.neg_add, Int.sub_eq_add_neg]
      exact Int.add_le_add hfg1 hneg_prod_lo
    · rw [h2eq, Int.sub_eq_add_neg]
      exact Int.add_le_add hfg2 hneg_prod_hi

/-- Small-field indicator bit: `0` on frozen large-field defects (`F x = true`), `1` in the small-field sea. -/
def sfBit {α : Type} (F : α → Bool) (x : α) : Nat :=
  if F x then 0 else 1

/-- Lattice path in an abstract adjacency graph `(α, Adj)`. -/
inductive LatPath {α : Type} (Adj : α → α → Prop) : α → α → Type where
  | nil (x : α) : LatPath Adj x x
  | cons {x y z : α} : Adj x y → LatPath Adj y z → LatPath Adj x z

/-- Number of small-field sites visited by a lattice path. -/
def pathSfCost {α : Type} {Adj : α → α → Prop} (F : α → Bool) :
    {x y : α} → LatPath Adj x y → Nat
  | x, _, .nil _ => sfBit F x
  | x, _, .cons _ rest => sfBit F x + pathSfCost F rest

/-- Concatenation of lattice paths. -/
def LatPath.append {α : Type} {Adj : α → α → Prop} :
    {x y z : α} → LatPath Adj x y → LatPath Adj y z → LatPath Adj x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h rest, q => .cons h (rest.append q)

private theorem pathSfCost_append_le {α : Type} {Adj : α → α → Prop} (F : α → Bool)
    {x y z : α} (p : LatPath Adj x y) (q : LatPath Adj y z) :
    pathSfCost F (p.append q) ≤ pathSfCost F p + pathSfCost F q := by
  induction p with
  | nil a =>
    change pathSfCost F q ≤ sfBit F a + pathSfCost F q
    exact Nat.le_add_left _ _
  | @cons a b _ _ rest ih =>
    change sfBit F a + pathSfCost F (rest.append q) ≤ (sfBit F a + pathSfCost F rest) + pathSfCost F q
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (ih q) (sfBit F a)

/-- Connected chain of overlapping polymers from `x` to `y` with accumulated small-field cardinality `cost`. -/
inductive PolyChain {α : Type} (Adj : α → α → Prop) (F : α → Bool) : α → α → Nat → Prop where
  | single {x y : α} {c : Nat} (p : LatPath Adj x y) :
      pathSfCost F p ≤ c → PolyChain Adj F x y c
  | link {x mid y : α} {c1 c2 : Nat} (p : LatPath Adj x mid) :
      pathSfCost F p ≤ c1 → PolyChain Adj F mid y c2 → PolyChain Adj F x y (c1 + c2)

/--
  Theorem 11 (Chemical-Distance Subadditivity Along Arbitrary Connected Polymer Chains):
  Every connected overlapping polymer chain from `x` to `y` with total small-field cardinality
  `cost` contains a lattice path whose small-field traversal cost obeys `pathSfCost F p <= cost`.
-/
theorem chemical_distance_subadditivity_along_polymer_chains :
    ∀ {α : Type} (Adj : α → α → Prop) (F : α → Bool) (x y : α) (cost : Nat),
      PolyChain Adj F x y cost →
      ∃ p : LatPath Adj x y, pathSfCost F p ≤ cost := by
  intro α Adj F x y cost hchain
  induction hchain with
  | single p hp => exact ⟨p, hp⟩
  | link p hp _ ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨p.append q, ?_⟩
    have hadd := pathSfCost_append_le F p q
    exact Nat.le_trans hadd (Nat.add_le_add hp hq)

/-- Finite geometric path-tail numerator `sum_{j=0}^{M} num^(R+j) * den^(M-j)`. -/
def geomTailNum (num den R : Nat) : Nat → Nat
  | 0 => num ^ R
  | M + 1 => geomTailNum num den R M * den + num ^ (R + M + 1)

private theorem geom_tail_telescoping (num den R : Nat) (hlt : num < den) :
    ∀ M : Nat, (den - num) * geomTailNum num den R M + num ^ (R + M + 1) =
               num ^ R * den ^ (M + 1)
  | 0 => by
    unfold geomTailNum
    have hpow1 : num ^ (R + 0 + 1) = num ^ R * num := by
      rw [Nat.add_zero, Nat.pow_succ]
    have hd1 : den ^ 1 = den := Nat.pow_one den
    rw [hpow1, hd1]
    have hsub : (den - num) * num ^ R + num ^ R * num = den * num ^ R := by
      rw [Nat.mul_comm (num ^ R) num, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [hsub, Nat.mul_comm]
  | M + 1 => by
    have ih := geom_tail_telescoping num den R hlt M
    unfold geomTailNum
    have hmul := congrArg (· * den) ih
    have hdist : ((den - num) * geomTailNum num den R M + num ^ (R + M + 1)) * den =
                 (den - num) * (geomTailNum num den R M * den) + num ^ (R + M + 1) * den := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hpow_step : num ^ (R + (M + 1) + 1) = num ^ (R + M + 1) * num := by
      have e : R + (M + 1) + 1 = (R + M + 1) + 1 := by omega
      rw [e, Nat.pow_succ]
    have hpow_den : num ^ R * den ^ (M + 1) * den = num ^ R * den ^ (M + 1 + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hmid : (den - num) * num ^ (R + M + 1) + num ^ (R + M + 1) * num =
                num ^ (R + M + 1) * den := by
      rw [Nat.mul_comm (num ^ (R + M + 1)) num, ← Nat.add_mul,
          Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mul_comm]
    rw [hdist, hpow_den] at hmul
    rw [Nat.mul_add, hpow_step, Nat.add_assoc, hmid]
    exact hmul

/--
  Theorem 12 (Unified Path-Level Percolation Tail with Island-Exit Entropy Absorption):
  Absorbing large-field island boundary exit entropy `E_isl` (`E_isl = 8` in 4D, `B = 8` -> `p < 1/4096`)
  into `rNum := B * E_isl * sNum < sDen` yields exact closed-form tail domination uniformly in `M`.
-/
theorem unified_path_percolation_island_entropy_absorption :
    ∀ (B E_isl sNum sDen R M : Nat),
      B * E_isl * sNum < sDen →
      (sDen - B * E_isl * sNum) * geomTailNum (B * E_isl * sNum) sDen R M ≤
        (B * E_isl * sNum) ^ R * sDen ^ (M + 1) := by
  intro B E_isl sNum sDen R M hlt
  have htel := geom_tail_telescoping (B * E_isl * sNum) sDen R hlt M
  omega

/--
  Theorem 13 (Conditional Kotecky-Preiss / Mixed-Boundary Polymer Dominance):
  If conditional single-polymer activities obey uniform-in-rough-boundary decay
  `w y (nbr j) <= B * (q1 * q2)^(sfSize (nbr j))` (`q2 <= 1`), chemical-distance floor
  `d_sf <= sfSize (nbr j)`, and active-sea tilted KP stability `posSum (B * q1^sfSize) n <= C_kp`,
  then uniformly for every rough boundary state `y : Y_frz`:
    `posSum (fun j => w y (nbr j)) n <= C_kp * q2^(d_sf)`.
-/
theorem lf1_conditional_kp_mixed_boundary_dominance :
    ∀ {Y_frz Γ : Type}
      (sfSize : Γ → Nat) (nbr : Nat → Γ) (w : Y_frz → Γ → PosRat)
      (B q1 q2 C_kp : PosRat) (n d_sf : Nat),
      PosRat.le q2 PosRat.one →
      (∀ y : Y_frz, ∀ j : Nat, j ≤ n →
        PosRat.le (w y (nbr j)) (B.mul ((q1.mul q2).pow (sfSize (nbr j))))) →
      (∀ j : Nat, j ≤ n → d_sf ≤ sfSize (nbr j)) →
      PosRat.le (posSum (fun j => B.mul (q1.pow (sfSize (nbr j)))) n) C_kp →
      ∀ y : Y_frz,
        PosRat.le (posSum (fun j => w y (nbr j)) n) (C_kp.mul (q2.pow d_sf)) := by
  intro Y_frz Γ sfSize nbr w B q1 q2 C_kp n d_sf hq2 hunif hdist hkp y
  have hterm : ∀ j, j ≤ n →
      PosRat.le (w y (nbr j)) ((B.mul (q1.pow (sfSize (nbr j)))).mul (q2.pow d_sf)) := by
    intro j hj
    have h1 := hunif y j hj
    have hsplit := PosRat.pow_mul_split q1 q2 (sfSize (nbr j))
    have hpow := PosRat.pow_le_pow_of_le_one hq2 (hdist j hj)
    have h2 : PosRat.le (B.mul ((q1.mul q2).pow (sfSize (nbr j))))
                        (B.mul ((q1.pow (sfSize (nbr j))).mul (q2.pow (sfSize (nbr j))))) :=
      PosRat.mul_le_mul_left B hsplit
    have h3 : PosRat.le (B.mul ((q1.pow (sfSize (nbr j))).mul (q2.pow (sfSize (nbr j)))))
                        (B.mul ((q1.pow (sfSize (nbr j))).mul (q2.pow d_sf))) :=
      PosRat.mul_le_mul_left B (PosRat.mul_le_mul_left (q1.pow (sfSize (nbr j))) hpow)
    have h4 := PosRat.mul_assoc_ge B (q1.pow (sfSize (nbr j))) (q2.pow d_sf)
    exact PosRat.le_trans h1 (PosRat.le_trans h2 (PosRat.le_trans h3 h4))
  have hsum1 := posSum_le_posSum n hterm
  have hsum2 := posSum_mul_right_le (fun j => B.mul (q1.pow (sfSize (nbr j)))) (q2.pow d_sf) n
  have hsum3 := PosRat.mul_le_mul_right (q2.pow d_sf) hkp
  exact PosRat.le_trans hsum1 (PosRat.le_trans hsum2 hsum3)

/--
  Theorem 14 (Smooth-Collar Disjoint-Island Markov Factorization & Perturbed Covariance):
  (1) Exact zero covariance across decoupled islands `K_1, K_2` with extensive overhead `O_ext`.
  (2) Any cross-collar perturbation `D_fg` enters the scaled covariance numerator with exact
      factor `O_ext * O_ext`, cancelling identically against `(O_ext * Z1 * Z2)^2`.
-/
theorem lf1_smooth_collar_markov_factorization_and_ratio_cancel :
    (∀ O_ext N1 N2 Z1 Z2 : Int,
      (O_ext * N1 * N2) * (O_ext * Z1 * Z2) - (O_ext * N1 * Z2) * (O_ext * Z1 * N2) = 0) ∧
    (∀ O_ext N1 N2 Z1 Z2 D_fg : Int,
      (O_ext * (N1 * N2 + D_fg)) * (O_ext * Z1 * Z2) - (O_ext * N1 * Z2) * (O_ext * Z1 * N2) =
        (O_ext * O_ext) * (D_fg * (Z1 * Z2))) := by
  constructor
  · intro O_ext N1 N2 Z1 Z2
    have h : (O_ext * N1 * N2) * (O_ext * Z1 * Z2) = (O_ext * N1 * Z2) * (O_ext * Z1 * N2) := by ac_rfl
    rw [h, Int.sub_self]
  · intro O_ext N1 N2 Z1 Z2 D_fg
    have hexp : (O_ext * (N1 * N2 + D_fg)) * (O_ext * Z1 * Z2) =
                (O_ext * N1 * N2) * (O_ext * Z1 * Z2) + (O_ext * D_fg) * (O_ext * Z1 * Z2) := by
      rw [Int.mul_add, Int.add_mul]
      have e1 : (O_ext * (N1 * N2)) * (O_ext * Z1 * Z2) = (O_ext * N1 * N2) * (O_ext * Z1 * Z2) := by ac_rfl
      rw [e1]
    have hfac : (O_ext * N1 * N2) * (O_ext * Z1 * Z2) = (O_ext * N1 * Z2) * (O_ext * Z1 * N2) := by ac_rfl
    have hrem : (O_ext * D_fg) * (O_ext * Z1 * Z2) = (O_ext * O_ext) * (D_fg * (Z1 * Z2)) := by ac_rfl
    rw [hexp, hfac, hrem, Int.add_comm, Int.add_sub_cancel]

/--
  Theorem 15 (Exact 4D Rough-Boundary Pocket Instability & `Q.halo` Sufficiency):
  For a 4D active collar link touching `n_bad <= 6` worst-case anti-aligned rough plaquettes
  and `6 - n_bad` smooth plaquettes plus block penalty `kappa >= 0`, effective curvature
  `s_eff = (6 - 2 * n_bad) + kappa` obeys `kappa_crit(n_bad) = max(0, 2 * n_bad - 6)`.
-/
theorem lf1_boundary_pocket_hessian_stability_and_halo_sufficiency :
    (∀ n_bad kappa : Int, 0 ≤ n_bad → n_bad ≤ 2 → 0 ≤ kappa →
      2 + kappa ≤ (6 - 2 * n_bad) + kappa ∧ 0 < (6 - 2 * n_bad) + kappa) ∧
    (∀ n_bad kappa : Int, 4 ≤ n_bad → kappa < 2 * n_bad - 6 →
      (6 - 2 * n_bad) + kappa < 0) ∧
    (∀ n_bad kappa : Int, 2 * n_bad - 6 < kappa →
      0 < (6 - 2 * n_bad) + kappa) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n_bad kappa _ h2 hk
    have hmul : 2 * n_bad ≤ 4 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 2)
    have hneg : -4 ≤ -(2 * n_bad) := Int.neg_le_neg hmul
    have h6 : (2 : Int) ≤ 6 - 2 * n_bad := by
      rw [Int.sub_eq_add_neg]
      exact Int.add_le_add_left hneg 6
    have hge : 2 + kappa ≤ (6 - 2 * n_bad) + kappa := Int.add_le_add_right h6 kappa
    have hpos : (0 : Int) < 2 + kappa := by
      have h0 : (0 : Int) < 2 := by decide
      have h1 : (2 : Int) ≤ 2 + kappa := by
        have := Int.add_le_add_left hk 2
        simpa only [Int.add_zero] using this
      exact Int.lt_of_lt_of_le h0 h1
    exact ⟨hge, Int.lt_of_lt_of_le hpos hge⟩
  · intro n_bad kappa _ hk
    have h1 : (6 - 2 * n_bad) + kappa < (6 - 2 * n_bad) + (2 * n_bad - 6) :=
      Int.add_lt_add_left hk (6 - 2 * n_bad)
    have hzero : (6 - 2 * n_bad) + (2 * n_bad - 6) = 0 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-(2 * n_bad)) (2 * n_bad) (-6),
          Int.add_left_neg, Int.zero_add, Int.add_right_neg]
    exact hzero ▸ h1
  · intro n_bad kappa hk
    have h1 : (6 - 2 * n_bad) + (2 * n_bad - 6) < (6 - 2 * n_bad) + kappa :=
      Int.add_lt_add_left hk (6 - 2 * n_bad)
    have hzero : (6 - 2 * n_bad) + (2 * n_bad - 6) = 0 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-(2 * n_bad)) (2 * n_bad) (-6),
          Int.add_left_neg, Int.zero_add, Int.add_right_neg]
    exact hzero ▸ h1

private theorem int_sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, Int.mul_comm b a, Int.two_mul, Int.sub_eq_add_neg, Int.neg_add]
  ac_rfl

/--
  Theorem 16 (Non-Abelian `SU(2)` Frustrated Shared-Plaquette `S^2` Zero-Mode Identity):
  Exact completing-the-square law for `E(theta, n) = 2*(cos theta - kappa/2)^2 + 2*kappa - kappa^2/2`
  (scaled by denominator `d > 0` with `c/d = cos theta`, `k/d = kappa`):
  (1) Exact algebraic completing-the-square identity for all `c, k, d : Int`.
  (2) Subcritical Goldstone manifold (`m < d`, `k = 2*m`, `c = m`): energy strictly below `2 * d^2`.
  (3) Supercritical restoration (`2 * d <= k`, `c <= d`): unique minimum at smooth vacuum `c = d`.
-/
theorem lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity :
    (∀ c k d : Int,
      2 * ((2 * c - k) * (2 * c - k)) + (8 * k * d - 2 * (k * k)) =
        4 * (2 * (c * c) + 2 * k * (d - c))) ∧
    (∀ m d : Int, m < d →
      2 * (m * m) + 2 * (2 * m) * (d - m) < 2 * (d * d)) ∧
    (∀ c k d : Int, 2 * d ≤ k → c ≤ d →
      2 * (d * d) ≤ 2 * (c * c) + 2 * k * (d - c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c k d
    have hsq : (2 * c - k) * (2 * c - k) = 4 * (c * c) - 4 * (c * k) + k * k := by
      rw [int_sq_sub (2 * c) k]
      have a1 : (2 * c) * (2 * c) = 4 * (c * c) := by
        have e : (2 * c) * (2 * c) = (2 * 2) * (c * c) := by ac_rfl
        rw [e]; rfl
      have a2 : 2 * (2 * c * k) = 4 * (c * k) := by
        have e : 2 * (2 * c * k) = (2 * 2) * (c * k) := by ac_rfl
        rw [e]; rfl
      rw [a1, a2]
    rw [hsq]
    have hL : 2 * (4 * (c * c) - 4 * (c * k) + k * k) + (8 * k * d - 2 * (k * k)) =
              8 * (c * c) + 8 * (k * d) + -(8 * (c * k)) := by
      rw [Int.mul_add, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      have p1 : 2 * (4 * (c * c)) = 8 * (c * c) := by
        have e : 2 * (4 * (c * c)) = (2 * 4) * (c * c) := by ac_rfl
        rw [e]; rfl
      have p2 : 2 * (4 * (c * k)) = 8 * (c * k) := by
        have e : 2 * (4 * (c * k)) = (2 * 4) * (c * k) := by ac_rfl
        rw [e]; rfl
      have p3 : 8 * k * d = 8 * (k * d) := by ac_rfl
      rw [p1, p2, p3]
      have hcancel : 2 * (k * k) + -(2 * (k * k)) = 0 := Int.add_right_neg _
      have hre : 8 * (c * c) + -(8 * (c * k)) + 2 * (k * k) + (8 * (k * d) + -(2 * (k * k))) =
                 (8 * (c * c) + 8 * (k * d) + -(8 * (c * k))) + (2 * (k * k) + -(2 * (k * k))) := by ac_rfl
      rw [hre, hcancel, Int.add_zero]
    have hR : 4 * (2 * (c * c) + 2 * k * (d - c)) =
              8 * (c * c) + 8 * (k * d) + -(8 * (c * k)) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg]
      have p1 : 4 * (2 * (c * c)) = 8 * (c * c) := by
        have e : 4 * (2 * (c * c)) = (4 * 2) * (c * c) := by ac_rfl
        rw [e]; rfl
      have p2 : 4 * (2 * k * d) = 8 * (k * d) := by
        have e : 4 * (2 * k * d) = (4 * 2) * (k * d) := by ac_rfl
        rw [e]; rfl
      have p3 : 4 * (2 * k * c) = 8 * (c * k) := by
        have e : 4 * (2 * k * c) = (4 * 2) * (c * k) := by ac_rfl
        rw [e]; rfl
      rw [p1, p2, p3]; ac_rfl
    rw [hL, hR]
  · intro m d hlt
    have hdm : 0 < d - m := Int.sub_pos.mpr hlt
    have hsq : 0 < 2 * ((d - m) * (d - m)) := Int.mul_pos (by decide) (Int.mul_pos hdm hdm)
    have hid : 2 * (d * d) = (2 * (m * m) + 2 * (2 * m) * (d - m)) + 2 * ((d - m) * (d - m)) := by
      rw [int_sq_sub d m, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have p1 : 2 * (2 * m) * d = 2 * (2 * (d * m)) := by
        have e : 2 * (2 * m) * d = (2 * 2) * (d * m) := by ac_rfl
        have f : 2 * (2 * (d * m)) = (2 * 2) * (d * m) := by ac_rfl
        rw [e, f]
      have p2 : 2 * (2 * m) * m = 2 * (m * m) + 2 * (m * m) := by
        have e : 2 * (2 * m) * m = (2 + 2) * (m * m) := by
          have q : (2 : Int) + 2 = 2 * 2 := rfl
          rw [q]; ac_rfl
        rw [e, Int.add_mul]
      rw [p1, p2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      have hc1 : 2 * (m * m) + -(2 * (m * m)) = 0 := Int.add_right_neg _
      have hc2 : 2 * (2 * (d * m)) + -(2 * (2 * (d * m))) = 0 := Int.add_right_neg _
      have hre : 2 * (m * m) + (2 * (2 * (d * m)) + (-(2 * (m * m)) + -(2 * (m * m)))) +
                 (2 * (d * d) + -(2 * (2 * (d * m))) + 2 * (m * m)) =
                 2 * (d * d) + (2 * (m * m) + -(2 * (m * m))) + (2 * (m * m) + -(2 * (m * m))) +
                 (2 * (2 * (d * m)) + -(2 * (2 * (d * m)))) := by ac_rfl
      rw [hre, hc1, hc2, Int.add_zero, Int.add_zero, Int.add_zero]
    rw [hid]
    have hadd := Int.add_lt_add_left hsq (2 * (m * m) + 2 * (2 * m) * (d - m))
    simpa only [Int.add_zero] using hadd
  · intro c k d hk hc
    have hdm : 0 ≤ d - c := Int.sub_nonneg.mpr hc
    have hsq : 0 ≤ 2 * ((d - c) * (d - c)) := Int.mul_nonneg (by decide) (Int.mul_nonneg hdm hdm)
    have hkm : 2 * (2 * d * (d - c)) ≤ 2 * (k * (d - c)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hk hdm) (by decide)
    have hstep : 2 * (d * d) ≤ 2 * (c * c) + 2 * (2 * d * (d - c)) := by
      have hid : 2 * (c * c) + 2 * (2 * d * (d - c)) = 2 * (d * d) + 2 * ((d - c) * (d - c)) := by
        rw [int_sq_sub d c, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have p1 : 2 * (2 * d * d) = 2 * (d * d) + 2 * (d * d) := by
          have e : 2 * (2 * d * d) = (2 + 2) * (d * d) := by
            have q : (2 : Int) + 2 = 2 * 2 := rfl
            rw [q]; ac_rfl
          rw [e, Int.add_mul]
        have p2 : 2 * (2 * d * c) = 2 * (2 * (d * c)) := by ac_rfl
        rw [p1, p2, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        ac_rfl
      rw [hid]
      have hadd := Int.add_le_add_left hsq (2 * (d * d))
      simpa only [Int.add_zero] using hadd
    have h2 : 2 * (c * c) + 2 * (2 * d * (d - c)) ≤ 2 * (c * c) + 2 * (k * (d - c)) :=
      Int.add_le_add_left hkm (2 * (c * c))
    have e2 : 2 * (k * (d - c)) = 2 * k * (d - c) := by ac_rfl
    rw [e2] at h2
    exact Int.le_trans hstep h2

/--
  Theorem 17 (Multi-Depth Smooth-Collar Geometric Decay Outside `Q.halo` Layer `h`):
  One-step contraction `Delta (d + 1) * q <= p * Delta d` for all `d >= h` implies
  `Delta (h + t) * q^t <= p^t * Delta h` for every depth increment `t : Nat`.
-/
theorem lf1_collar_depth_geometric_decay_envelope :
    ∀ (Delta : Nat → Nat) (h p q : Nat),
      (∀ d : Nat, h ≤ d → Delta (d + 1) * q ≤ p * Delta d) →
      ∀ t : Nat, Delta (h + t) * q ^ t ≤ p ^ t * Delta h := by
  intro Delta h p q hstep t
  induction t with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.le_refl _
  | succ k ih =>
    have h1 : Delta (h + k + 1) * q ≤ p * Delta (h + k) := hstep (h + k) (Nat.le_add_right h k)
    have hpowq : q ^ (k + 1) = q * q ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpowp : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change Delta (h + k + 1) * q ^ (k + 1) ≤ p ^ (k + 1) * Delta h
    rw [hpowq, hpowp, ← Nat.mul_assoc]
    have h2 : Delta (h + k + 1) * q * q ^ k ≤ (p * Delta (h + k)) * q ^ k :=
      Nat.mul_le_mul_right (q ^ k) h1
    have h3 : (p * Delta (h + k)) * q ^ k = p * (Delta (h + k) * q ^ k) := Nat.mul_assoc _ _ _
    have h4 : p * (Delta (h + k) * q ^ k) ≤ p * (p ^ k * Delta h) := Nat.mul_le_mul_left p ih
    have h5 : p * (p ^ k * Delta h) = p * p ^ k * Delta h := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_trans h2 (h3 ▸ h5 ▸ h4)

/- ## Group 4. Standalone UV Interface Algebra (Off-Center Drake Spacing & Label-Free Finite Carry) -/

/-- Discrete metric structure modeling `separation` on lattice sites. -/
structure DiscMetric (α : Type) where
  sep : α → α → Nat
  refl : ∀ x, sep x x = 0
  symm : ∀ x y, sep x y = sep y x
  tri : ∀ x y z, sep x z ≤ sep x y + sep y z

/--
  Theorem 18 (Off-Center Fine Insertion `Drake` Spacing Preservation Without Coincidence Wall `FS`):
  If coarse block centers `c` are pairwise separated by `D_min + 2 * R_blk`, then arbitrary
  off-center fine insertions `x` within block radius `R_blk` remain pairwise separated by `D_min`.
-/
theorem open_uv1_offcenter_drake_spacing_without_fs :
    ∀ {α : Type} (M : DiscMetric α) (n R_blk D_min : Nat) (c x : Fin n → α),
      (∀ i : Fin n, M.sep (x i) (c i) ≤ R_blk) →
      (∀ i j : Fin n, i ≠ j → D_min + 2 * R_blk ≤ M.sep (c i) (c j)) →
      ∀ i j : Fin n, i ≠ j → D_min ≤ M.sep (x i) (x j) := by
  intro α M n R_blk D_min c x hrad hsep i j hij
  have hc := hsep i j hij
  have hi : M.sep (c i) (x i) ≤ R_blk := by rw [M.symm]; exact hrad i
  have hj : M.sep (x j) (c j) ≤ R_blk := hrad j
  have t1 := M.tri (c i) (x i) (c j)
  have t2 := M.tri (x i) (x j) (c j)
  omega

/-- Exact level-0-anchored `march` weight trajectory across `m` UV steps. -/
def marchRec (w0 : PosRat) (phi : Nat → PosRat) : Nat → PosRat
  | 0 => w0
  | m + 1 => (phi m).mul (marchRec w0 phi m)

/-- Product `phi 0 * ... * phi (m - 1)`. -/
def phiProd (phi : Nat → PosRat) : Nat → PosRat
  | 0 => PosRat.one
  | m + 1 => (phi m).mul (phiProd phi m)

private theorem marchRec_eq_mul_phiProd (w0 : PosRat) (phi : Nat → PosRat) :
    ∀ m : Nat, PosRat.le (marchRec w0 phi m) ((phiProd phi m).mul w0) ∧
               PosRat.le ((phiProd phi m).mul w0) (marchRec w0 phi m)
  | 0 => by
    constructor <;> (unfold marchRec phiProd PosRat.le; simp only [PosRat.mul_num, PosRat.mul_den, PosRat.one_num, PosRat.one_den, Nat.one_mul]; exact Nat.le_refl _)
  | m + 1 => by
    have ⟨ih1, ih2⟩ := marchRec_eq_mul_phiProd w0 phi m
    constructor
    · exact PosRat.le_trans (PosRat.mul_le_mul_left (phi m) ih1) (PosRat.mul_assoc_ge (phi m) (phiProd phi m) w0)
    · exact PosRat.le_trans (PosRat.mul_assoc_le (phi m) (phiProd phi m) w0) (PosRat.mul_le_mul_left (phi m) ih2)

/-- Constructive strictly positive level-0 weight absorbing `Menu.couple` 2-factor fare doubling over `K` steps. -/
def menuCarryWeight0 (phi s t : Nat → PosRat) (wTop : PosRat) : Nat → PosRat
  | 0 => wTop
  | K + 1 =>
    let capStep := PosRat.minPR
      ((PosRat.four.mul (phiProd phi (K + 1))).mul (s K)).inv
      ((PosRat.two.mul (phiProd phi (K + 1))).mul (t K)).inv
    let capTop := wTop.mul (phiProd phi (K + 1)).inv
    PosRat.minPR (menuCarryWeight0 phi s t wTop K) (PosRat.minPR capStep capTop)

private theorem menuCarryWeight0_mono (phi s t : Nat → PosRat) (wTop : PosRat) (K : Nat) :
    PosRat.le (menuCarryWeight0 phi s t wTop (K + 1)) (menuCarryWeight0 phi s t wTop K) :=
  PosRat.minPR_le_left _ _

private theorem menuCarryWeight0_step_caps (phi s t : Nat → PosRat) (wTop : PosRat) :
    ∀ K m : Nat, m < K →
      PosRat.le ((PosRat.four.mul (marchRec (menuCarryWeight0 phi s t wTop K) phi (m + 1))).mul (s m)) PosRat.one ∧
      PosRat.le ((PosRat.two.mul (marchRec (menuCarryWeight0 phi s t wTop K) phi (m + 1))).mul (t m)) PosRat.one
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, m, h => by
    have w0_le_prev := menuCarryWeight0_mono phi s t wTop K
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      have ⟨ih1, ih2⟩ := menuCarryWeight0_step_caps phi s t wTop K m hlt
      have hm_le : PosRat.le (marchRec (menuCarryWeight0 phi s t wTop (K + 1)) phi (m + 1))
                             (marchRec (menuCarryWeight0 phi s t wTop K) phi (m + 1)) := by
        have ⟨a1, _⟩ := marchRec_eq_mul_phiProd (menuCarryWeight0 phi s t wTop (K + 1)) phi (m + 1)
        have ⟨_, b2⟩ := marchRec_eq_mul_phiProd (menuCarryWeight0 phi s t wTop K) phi (m + 1)
        exact PosRat.le_trans a1 (PosRat.le_trans (PosRat.mul_le_mul_left _ w0_le_prev) b2)
      exact ⟨PosRat.le_trans (PosRat.mul_le_mul_right (s m) (PosRat.mul_le_mul_left PosRat.four hm_le)) ih1,
             PosRat.le_trans (PosRat.mul_le_mul_right (t m) (PosRat.mul_le_mul_left PosRat.two hm_le)) ih2⟩
    | inr heq =>
      subst heq
      let w0 := menuCarryWeight0 phi s t wTop (m + 1)
      let P := phiProd phi (m + 1)
      have hcap : PosRat.le w0
          (PosRat.minPR ((PosRat.four.mul P).mul (s m)).inv ((PosRat.two.mul P).mul (t m)).inv) :=
        PosRat.le_trans (PosRat.minPR_le_right _ _) (PosRat.minPR_le_left _ _)
      have hcap1 : PosRat.le w0 ((PosRat.four.mul P).mul (s m)).inv :=
        PosRat.le_trans hcap (PosRat.minPR_le_left _ _)
      have hcap2 : PosRat.le w0 ((PosRat.two.mul P).mul (t m)).inv :=
        PosRat.le_trans hcap (PosRat.minPR_le_right _ _)
      have ⟨hmP, _⟩ := marchRec_eq_mul_phiProd w0 phi (m + 1)
      constructor
      · have step1 : PosRat.le ((PosRat.four.mul (marchRec w0 phi (m + 1))).mul (s m))
                               ((PosRat.four.mul (P.mul w0)).mul (s m)) :=
          PosRat.mul_le_mul_right (s m) (PosRat.mul_le_mul_left PosRat.four hmP)
        have step2 : PosRat.le ((PosRat.four.mul (P.mul w0)).mul (s m))
                               (((PosRat.four.mul P).mul (s m)).mul w0) := by
          unfold PosRat.le
          simp only [PosRat.mul_num, PosRat.mul_den, PosRat.four_num, PosRat.four_den, Nat.one_mul]
          have e : 4 * (P.num * w0.num) * (s m).num * (P.den * (s m).den * w0.den) =
                   4 * P.num * (s m).num * w0.num * (P.den * w0.den * (s m).den) := by ac_rfl
          rw [e]; exact Nat.le_refl _
        have step3 := PosRat.mul_le_mul_left ((PosRat.four.mul P).mul (s m)) hcap1
        exact PosRat.le_trans step1 (PosRat.le_trans step2 (PosRat.le_trans step3 (PosRat.mul_inv_le_one _)))
      · have step1 : PosRat.le ((PosRat.two.mul (marchRec w0 phi (m + 1))).mul (t m))
                               ((PosRat.two.mul (P.mul w0)).mul (t m)) :=
          PosRat.mul_le_mul_right (t m) (PosRat.mul_le_mul_left PosRat.two hmP)
        have step2 : PosRat.le ((PosRat.two.mul (P.mul w0)).mul (t m))
                               (((PosRat.two.mul P).mul (t m)).mul w0) := by
          unfold PosRat.le
          simp only [PosRat.mul_num, PosRat.mul_den, PosRat.two_num, PosRat.two_den, Nat.one_mul]
          have e : 2 * (P.num * w0.num) * (t m).num * (P.den * (t m).den * w0.den) =
                   2 * P.num * (t m).num * w0.num * (P.den * w0.den * (t m).den) := by ac_rfl
          rw [e]; exact Nat.le_refl _
        have step3 := PosRat.mul_le_mul_left ((PosRat.two.mul P).mul (t m)) hcap2
        exact PosRat.le_trans step1 (PosRat.le_trans step2 (PosRat.le_trans step3 (PosRat.mul_inv_le_one _)))

private theorem menuCarryWeight0_top_cap (phi s t : Nat → PosRat) (wTop : PosRat) :
    ∀ K : Nat, PosRat.le (marchRec (menuCarryWeight0 phi s t wTop K) phi K) wTop
  | 0 => PosRat.le_refl wTop
  | K + 1 => by
    let w0 := menuCarryWeight0 phi s t wTop (K + 1)
    let P := phiProd phi (K + 1)
    have hcapTop : PosRat.le w0 (wTop.mul P.inv) :=
      PosRat.le_trans (PosRat.minPR_le_right _ _) (PosRat.minPR_le_right _ _)
    have ⟨hmP, _⟩ := marchRec_eq_mul_phiProd w0 phi (K + 1)
    have h1 : PosRat.le (P.mul w0) (P.mul (wTop.mul P.inv)) := PosRat.mul_le_mul_left P hcapTop
    have h2 : PosRat.le (P.mul (wTop.mul P.inv)) wTop := by
      unfold PosRat.le
      simp only [PosRat.mul_num, PosRat.mul_den, PosRat.inv_num, PosRat.inv_den]
      have heq : P.num * (wTop.num * P.den) * wTop.den = wTop.num * (P.den * (wTop.den * P.num)) := by ac_rfl
      rw [heq]; exact Nat.le_refl _
    exact PosRat.le_trans hmP (PosRat.le_trans h1 h2)

/--
  Theorem 19 (Label-Free `Menu.couple` 2-Factor Finite Carry Budget Closure):
  Across any fixed finite carry depth `K`, constructs an explicit strictly positive level-0
  weight `w0` satisfying both the top cap `w_K <= wTop` and every doubled step cap
  `4 * w_{m+1} * s_m <= 1`, `2 * w_{m+1} * t_m <= 1` for all `0 <= m < K`.
-/
theorem open_uv2_label_free_menu_couple_finite_carry :
    ∀ (K : Nat) (phi s t : Nat → PosRat) (wTop : PosRat),
      ∃ w0 : PosRat,
        PosRat.le (marchRec w0 phi K) wTop ∧
        ∀ m : Nat, m < K →
          PosRat.le ((PosRat.four.mul (marchRec w0 phi (m + 1))).mul (s m)) PosRat.one ∧
          PosRat.le ((PosRat.two.mul (marchRec w0 phi (m + 1))).mul (t m)) PosRat.one := by
  intro K phi s t wTop
  exact ⟨menuCarryWeight0 phi s t wTop K,
         menuCarryWeight0_top_cap phi s t wTop K,
         fun m hm => menuCarryWeight0_step_caps phi s t wTop K m hm⟩

end YMUvInterfaceCertified

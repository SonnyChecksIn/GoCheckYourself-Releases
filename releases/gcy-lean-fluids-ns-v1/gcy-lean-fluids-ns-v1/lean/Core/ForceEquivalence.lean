import ForceBridge
noncomputable section
open Set
open scoped ContDiff
namespace ForceBridge
open JustCheckin

theorem directional_smooth {f : Velocity} (hf : Smooth f) (v : SpaceTime) :
    Smooth (directional v f) := by
  exact (hf.fderivWithin unique_domain (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem word_smooth {f : Velocity} (hf : Smooth f) (vs : List SpaceTime) :
    Smooth (wordDeriv vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact directional_smooth ih v

theorem closure_interior_domain : closure (interior domain) = domain := by
  simp [domain, interior_prod_eq, closure_prod_eq]

theorem word_swap {f : Velocity} (hf : Smooth f) (v w : SpaceTime)
    (vs : List SpaceTime) :
    EqOn (wordDeriv (v :: w :: vs) f) (wordDeriv (w :: v :: vs) f) domain := by
  intro z hz
  have hg := word_smooth hf vs
  have hs := (hg z hz).isSymmSndFDerivWithinAt (by simp)
    unique_domain (by rwa [closure_interior_domain]) hz
  have he := hs.iteratedFDerivWithin_cons (v := v) (w := w) unique_domain hz
  have h1 := word_jet hg [v,w] z hz
  have h2 := word_jet hg [w,v] z hz
  rw [show wordDeriv (v :: w :: vs) f = wordDeriv [v,w] (wordDeriv vs f) by rfl,
    show wordDeriv (w :: v :: vs) f = wordDeriv [w,v] (wordDeriv vs f) by rfl,
    h1,h2]
  convert he using 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl

theorem word_perm {f : Velocity} (hf : Smooth f) {a b : List SpaceTime}
    (hp : a.Perm b) : EqOn (wordDeriv a f) (wordDeriv b f) domain := by
  induction hp with
  | nil => intro z hz; rfl
  | cons v hp ih =>
    intro z hz
    exact congrArg (fun L : SpaceTime →L[ℝ] Space => L v) (fderivWithin_congr' ih hz)
  | swap v w vs => exact word_swap hf w v vs
  | trans h1 h2 ih1 ih2 => exact fun z hz => (ih1 hz).trans (ih2 hz)

def basisDirection (i : Fin 4) : SpaceTime :=
  if h : i.val < 3 then spatialDirection ⟨i.val,h⟩ else timeDirection

def canonicalWord (l : List (Fin 4)) : List (Fin 4) :=
  List.replicate (l.count 0) 0 ++ List.replicate (l.count 1) 1 ++
  List.replicate (l.count 2) 2 ++ List.replicate (l.count 3) 3

theorem canonical_perm (l : List (Fin 4)) : l.Perm (canonicalWord l) := by
  apply List.perm_iff_count.mpr
  intro a
  fin_cases a <;> simp [canonicalWord, List.count_replicate]

theorem canonical_mixed (l : List (Fin 4)) :
    (canonicalWord l).map basisDirection =
      mixedWord (fun j => l.count ⟨j.val, by omega⟩) (l.count 3) := by
  simp [canonicalWord, mixedWord, basisDirection]


def coefficient (i : Fin 4) (z : SpaceTime) : ℝ :=
  if h : i.val < 3 then z.1 ⟨i.val,h⟩ else z.2

theorem basis_sum (z : SpaceTime) :
    (∑ i : Fin 4, coefficient i z • basisDirection i) = z := by
  ext j
  · fin_cases j <;> simp [Fin.sum_univ_four, coefficient, basisDirection, spatialDirection,
      timeDirection]
  · simp [Fin.sum_univ_four, coefficient, basisDirection, spatialDirection, timeDirection]

theorem coefficient_norm (i : Fin 4) (z : SpaceTime) : ‖coefficient i z‖ ≤ ‖z‖ := by
  unfold coefficient
  split_ifs with h
  · exact (PiLp.norm_apply_le z.1 ⟨i.val,h⟩).trans (norm_fst_le z)
  · exact norm_snd_le z

theorem multilinear_bound {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => SpaceTime) Space)
    (B : (Fin n → Fin 4) → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hb : ∀ r, ‖M (fun i => basisDirection (r i))‖ ≤ B r) :
    ‖M‖ ≤ ∑ r, B r := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun r _ => hB r))
  intro v
  have he : M v = ∑ r : Fin n → Fin 4,
      (∏ i, coefficient (r i) (v i)) • M (fun i => basisDirection (r i)) := by
    calc
      M v = M (fun i => ∑ j : Fin 4, coefficient j (v i) • basisDirection j) := by
        congr 1; funext i; exact (basis_sum (v i)).symm
      _ = _ := by rw [M.map_sum]; simp_rw [M.map_smul_univ]
  rw [he]
  calc
    ‖∑ r : Fin n → Fin 4, (∏ i, coefficient (r i) (v i)) •
        M (fun i => basisDirection (r i))‖ ≤
        ∑ r : Fin n → Fin 4, ‖(∏ i, coefficient (r i) (v i)) •
          M (fun i => basisDirection (r i))‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin n → Fin 4, (∏ i, ‖v i‖) * B r := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul, norm_prod]
      apply mul_le_mul _ (hb r) (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => coefficient_norm (r i) (v i))
    _ = (∑ r, B r) * ∏ i, ‖v i‖ := by rw [← Finset.mul_sum]; ring

theorem indexed_word_jet {f : Velocity} (hf : Smooth f) {n : ℕ}
    (r : Fin n → Fin 4) (z : SpaceTime) (hz : z ∈ domain) :
    wordDeriv ((List.ofFn r).map basisDirection) f z =
      iteratedFDerivWithin ℝ n f domain z (fun i => basisDirection (r i)) := by
  have h := word_jet hf (List.ofFn (fun i => basisDirection (r i))) z hz
  simp only [List.map_ofFn]
  generalize hl : List.ofFn (fun i => basisDirection (r i)) = l at h
  have hlen : l.length = n := by rw [← hl]; exact List.length_ofFn
  have hget (i : Fin l.length) : l.get i = basisDirection (r (Fin.cast hlen i)) := by
    subst l; simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl
  change wordDeriv (List.ofFn (fun i => basisDirection (r i))) f z = _
  rw [hl]
  clear hl
  cases hlen
  have he : l.get = (fun i => basisDirection (r i)) := by
    funext i; exact hget i
  rw [he] at h
  exact h

theorem printed_to_comparator {f : Velocity} (hf : Statement.ForceAdmissible f) :
    NavierStokes.Comparator.ForceConditionPeriodic (Function.curry f) := by
  refine ⟨⟨hf.force_smooth⟩, ?_, ?_⟩
  · intro t ht x j
    exact hf.force_periodic (x,t) ⟨mem_univ _,ht⟩ j
  · intro n K
    let N : ℝ := max K 0
    let α (r : Fin n → Fin 4) (j : Fin 3) : ℕ :=
      (List.ofFn r).count ⟨j.val, by omega⟩
    let m (r : Fin n → Fin 4) : ℕ := (List.ofFn r).count 3
    choose C hC hb using fun r : Fin n → Fin 4 => hf.force_decay (α r) (m r) N (le_max_right _ _)
    refine ⟨∑ r, C r, ?_⟩
    intro x t ht
    let z : SpaceTime := (x,t)
    have hz : z ∈ domain := ⟨mem_univ _,ht⟩
    let W : ℝ := (1 + |t|) ^ (-N)
    have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
    have hsC : 0 ≤ ∑ r, C r := Finset.sum_nonneg (fun r _ => (hC r).le)
    have hcoeff (r : Fin n → Fin 4) :
        ‖iteratedFDerivWithin ℝ n f domain z (fun i => basisDirection (r i))‖ ≤ C r * W := by
      have hp := word_perm hf.force_smooth ((canonical_perm (List.ofFn r)).map basisDirection)
      have he : wordDeriv ((List.ofFn r).map basisDirection) f z =
          Statement.mixedPartial (α r) (m r) f z := by
        rw [hp hz, canonical_mixed, mixed_word]
      rw [← indexed_word_jet hf.force_smooth r z hz, he]
      exact hb r z hz
    have hnorm : ‖iteratedFDerivWithin ℝ n f domain z‖ ≤ (∑ r, C r) * W := by
      have h := multilinear_bound (iteratedFDerivWithin ℝ n f domain z)
        (fun r => C r * W) (fun r => mul_nonneg (hC r).le hW) hcoeff
      simpa only [← Finset.sum_mul] using h
    calc
      ‖iteratedFDerivWithin ℝ n (Function.uncurry (Function.curry f))
          (univ ×ˢ Ici 0) (x,t)‖ ≤ (∑ r, C r) * (1 + |t|) ^ (-N) := hnorm
      _ ≤ (∑ r, C r) * (1 + |t|) ^ (-K) := by
        apply mul_le_mul_of_nonneg_left _ hsC
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (neg_le_neg (le_max_left _ _))
      _ = (∑ r, C r) / (1 + t) ^ K := by
        rw [abs_of_nonneg ht, Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem forcing_iff (f : Velocity) :
    Statement.ForceAdmissible f ↔
      NavierStokes.Comparator.ForceConditionPeriodic (Function.curry f) :=
  ⟨printed_to_comparator, comparator_to_printed⟩
end ForceBridge
#print axioms ForceBridge.forcing_iff









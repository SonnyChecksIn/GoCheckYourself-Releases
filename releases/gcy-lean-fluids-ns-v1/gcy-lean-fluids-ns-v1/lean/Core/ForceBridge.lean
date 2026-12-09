import JustCheckin.Statement
import NavierStokes.ComparatorDefinitions

noncomputable section
open Set
open scoped ContDiff
namespace ForceBridge
open JustCheckin

theorem unique_domain : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

def directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime) (f : SpaceTime → E) (z : SpaceTime) : E :=
  fderivWithin ℝ f domain z v

def wordDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List SpaceTime → (SpaceTime → E) → SpaceTime → E
  | [], f => f
  | v :: vs, f => directional v (wordDeriv vs f)

                                                                              
                                                                                          
theorem word_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (vs : List SpaceTime)
    (z : SpaceTime) (hz : z ∈ domain) :
    wordDeriv vs f z = iteratedFDerivWithin ℝ vs.length f domain z vs.get := by
  induction vs generalizing z with
  | nil => simp [wordDeriv]
  | cons v vs ih =>
    change fderivWithin ℝ (wordDeriv vs f) domain z v = _
    have he : EqOn (wordDeriv vs f)
        (fun y => iteratedFDerivWithin ℝ vs.length f domain y vs.get) domain :=
      fun y hy => ih y hy
    rw [fderivWithin_congr' he hz]
    have hc := hf.differentiableOn_iteratedFDerivWithin
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl vs.length) unique_domain z hz
    rw [fderivWithin_continuousMultilinear_apply_const_apply (unique_domain z hz) hc vs.get v]
    change ((fderivWithin ℝ (iteratedFDerivWithin ℝ vs.length f domain) domain z) v) vs.get =
      iteratedFDerivWithin ℝ (vs.length + 1) f domain z (v :: vs).get
    rw [iteratedFDerivWithin_succ_apply_left]
    congr 1

theorem word_append (a b : List SpaceTime) (f : Velocity) :
    wordDeriv (a ++ b) f = wordDeriv a (wordDeriv b f) := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append, wordDeriv, ih]

theorem word_replicate (n : ℕ) (v : SpaceTime) (f : Velocity) :
    wordDeriv (List.replicate n v) f = (directional v)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wordDeriv, ih, Function.iterate_succ_apply']

def mixedWord (α : Fin 3 → ℕ) (m : ℕ) : List SpaceTime :=
  List.replicate (α 0) (spatialDirection 0) ++
  List.replicate (α 1) (spatialDirection 1) ++
  List.replicate (α 2) (spatialDirection 2) ++ List.replicate m timeDirection

theorem mixed_word (α : Fin 3 → ℕ) (m : ℕ) (f : Velocity) :
    wordDeriv (mixedWord α m) f = Statement.mixedPartial α m f := by
  simp only [mixedWord, word_append, word_replicate]
  rfl

theorem mixed_norm_le {f : Velocity} (hf : Smooth f)
    (α : Fin 3 → ℕ) (m : ℕ) (z : SpaceTime) (hz : z ∈ domain) :
    ‖Statement.mixedPartial α m f z‖ ≤
      ‖iteratedFDerivWithin ℝ (mixedWord α m).length f domain z‖ := by
  rw [← mixed_word, word_jet hf _ z hz]
  have hn : ∀ v ∈ mixedWord α m, ‖v‖ = 1 := by
    intro v hv
    simp only [mixedWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ((h | h) | h) | h <;> rcases h with ⟨_,rfl⟩ <;>
      simp [spatialDirection, timeDirection]
  have hp : ∏ k : Fin (mixedWord α m).length, ‖(mixedWord α m).get k‖ = 1 := by
    apply Finset.prod_eq_one
    intro k _
    exact hn _ (List.get_mem _ _)
  simpa only [hp, mul_one] using
    (iteratedFDerivWithin ℝ (mixedWord α m).length f domain z).le_opNorm (mixedWord α m).get

theorem comparator_to_printed {f : Velocity}
    (hf : NavierStokes.Comparator.ForceConditionPeriodic (Function.curry f)) :
    Statement.ForceAdmissible f := by
  refine ⟨hf.smooth, ?_, ?_⟩
  · intro z hz j
    exact hf.isOnePeriodic z.2 hz.2 z.1 j
  · intro α m N hN
    obtain ⟨C,hC⟩ := hf.decay (mixedWord α m).length N
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    intro z hz
    have ht : 0 ≤ z.2 := hz.2
    have he : C / (1 + z.2) ^ N = C * (1 + |z.2|) ^ (-N) := by
      rw [abs_of_nonneg ht, Real.rpow_neg (by positivity), div_eq_mul_inv]
    calc
      ‖Statement.mixedPartial α m f z‖ ≤
          ‖iteratedFDerivWithin ℝ (mixedWord α m).length f domain z‖ :=
        mixed_norm_le hf.smooth α m z hz
      _ ≤ C / (1 + z.2) ^ N := hC z.1 z.2 ht
      _ = C * (1 + |z.2|) ^ (-N) := he
      _ ≤ (max C 0 + 1) * (1 + |z.2|) ^ (-N) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        exact (le_max_left C 0).trans (by linarith)
end ForceBridge
#print axioms ForceBridge.comparator_to_printed


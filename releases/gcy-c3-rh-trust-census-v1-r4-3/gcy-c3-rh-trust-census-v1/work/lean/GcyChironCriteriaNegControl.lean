import RHCriteriaOnGRH

-- Planted negative control: identical to GcyChironCriteriaPosControl with hRH removed.
theorem planted_criteria_drop_RH {n : ℕ} (hn : 0 < n) :
    0 < LeanClassics.FCRH.RiemannHypothesis.lambda n := by
  exact LeanClassics.FCRH.RiemannHypothesis.li_criterion.1 (by assumption) n hn

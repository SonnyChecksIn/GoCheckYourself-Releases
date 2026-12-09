import RHCriteriaOnGRH

-- Positive control: supplying RiemannHypothesis compiles cleanly.
theorem positive_criteria_with_RH (hRH : _root_.RiemannHypothesis) {n : ℕ} (hn : 0 < n) :
    0 < LeanClassics.FCRH.RiemannHypothesis.lambda n := by
  exact LeanClassics.FCRH.RiemannHypothesis.li_criterion.1 (by assumption) n hn

import SchoenfeldRH

-- Planted negative control: drop RiemannHypothesis hypothesis, must fail compile (exit 1).
theorem planted_suth_drop_RH : SchoenfeldRH.SchoenfeldBoundStrict := by
  exact SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis (by assumption)

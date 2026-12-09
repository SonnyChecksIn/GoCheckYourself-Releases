import RobinLagariasOnGRH

-- Planted negative control: require Robin's criterion without supplying RiemannHypothesis.
theorem planted_robin_drop_RH {n : ℕ} (hn : n > 5040) :
    ArithmeticFunction.sigma 1 n < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  exact LeanClassics.FCRH.RiemannHypothesis.robin_criterion.1 (by assumption) n hn

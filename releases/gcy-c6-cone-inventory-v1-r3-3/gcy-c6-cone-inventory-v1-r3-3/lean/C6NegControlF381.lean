import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

namespace C6NegControlF381

/-- Planted dimension-mismatch negative control: applying `open_eqdim` from `ℝ`
(dimension 1) to `ℝ × ℝ` (dimension 2) via `x ↦ (x, 0)` on `Set.Ioo (-1 : ℝ) 1`
must fail strictly on the dimension equality (`Module.finrank ℝ ℝ = Module.finrank ℝ (ℝ × ℝ)`,
`NEG_CONTROL_RC=1`). -/
theorem false_invariance_dim_mismatch :
    IsOpen ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Ioo (-1 : ℝ) 1) := by
  refine OAI.GeometricTopology.InvarianceOfDomain.open_eqdim (X := ℝ) (J := ℝ × ℝ)
    (W := Set.Ioo (-1 : ℝ) 1) rfl ?_ ?_ isOpen_Ioo
  · exact (continuous_id.prodMk continuous_const).continuousOn
  · intro x _ y _ hxy
    exact congrArg Prod.fst hxy

end C6NegControlF381

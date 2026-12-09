import Mathlib.Geometry.Manifold.PoincareConjecture
import OAI.GeometricTopology.SphereRecognition.SmoothSphere

namespace GcyFreedmanWrapper

open scoped Manifold ContDiff ContinuousMap

/-- Pure-Mathlib statement of Freedman's 1982 topological 4D Poincaré conjecture
in the smooth category (universe 0: `M : Type`, zero `OAI.*` symbols in type). -/
def GcySmoothTopPoincareFour : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem gcy_smooth_top_poincare_4 : GcySmoothTopPoincareFour := by
  intro M _ _ _ _ _ heq
  exact OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy heq

theorem second_countable_of_compact_chart
    (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] :
    SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M

#print ContinuousMap.HomotopyEquiv
#print Homeomorph
#print axioms GcyFreedmanWrapper.gcy_smooth_top_poincare_4
#print axioms GcyFreedmanWrapper.second_countable_of_compact_chart

end GcyFreedmanWrapper

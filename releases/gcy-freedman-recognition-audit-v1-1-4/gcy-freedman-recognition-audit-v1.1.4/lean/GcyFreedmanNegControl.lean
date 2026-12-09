import Mathlib.Geometry.Manifold.PoincareConjecture
import OAI.GeometricTopology.SphereRecognition.SmoothSphere

namespace GcyFreedmanNegControl

open scoped Manifold ContDiff ContinuousMap

/-- Planted negative control: falsely strengthens conclusion from homeomorphic (`≃ₜ`)
to diffeomorphic (`≃ₘ⟮𝓡 4, 𝓡 4⟯`). Must FAIL to compile against `homeomorphic_of_homotopy`. -/
def FalseSmoothPoincareFour : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem false_smooth_poincare_4 : FalseSmoothPoincareFour := by
  intro M _ _ _ _ _ heq
  exact OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy heq

end GcyFreedmanNegControl

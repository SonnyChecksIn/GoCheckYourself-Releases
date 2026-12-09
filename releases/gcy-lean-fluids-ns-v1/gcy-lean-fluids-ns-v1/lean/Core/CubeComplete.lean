import CoefficientTransport
import CubeIntegralEstimate
import CubeSliceAssembly

noncomputable section
open Set
open scoped ContDiff
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement SmoothingTargetsAttempt

theorem actual_quadratic_estimate : ActualQuadraticEstimate := by
  intro ν τ u q hν hτ hu hq hup hqp hdiv hNS N t ht
  have hslab : Icc ((τ+1)/2) (((τ+1)/2)+t) ⊆ Ioo τ 1 := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
  exact actual_weighted_integral_estimate hu hq hup hqp hdiv hNS hν ht.1 hslab N

theorem nonzero_gevrey_slice : NonzeroGevreySlice :=
  nonzeroGevreySlice_of_actualQuadraticEstimate actual_quadratic_estimate

#check nonzero_gevrey_slice
#print axioms actual_quadratic_estimate
#print axioms nonzero_gevrey_slice
end ForcedBreakdownCube

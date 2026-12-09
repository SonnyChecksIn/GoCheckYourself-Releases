import WeightedConvolution

noncomputable section
namespace ForcedBreakdown

theorem scalar_convolution_summable {G : Type*} [AddCommGroup G]
    (f : G → ℝ) (hf : Summable f) (h0 : ∀ p, 0 ≤ f p) (k : G) :
    Summable (fun p => f p*f (k-p)) := by
  have hp : Summable (fun pq : G × G => f pq.1*f pq.2) := hf.mul_of_nonneg hf h0 h0
  have hi : Function.Injective (fun p : G => (p,k-p)) := by
    intro p q h; exact congrArg Prod.fst h
  have hh := hp.comp_injective hi
  change Summable (fun p => f p*f (k-p)) at hh
  exact hh

#print axioms scalar_convolution_summable
end ForcedBreakdown

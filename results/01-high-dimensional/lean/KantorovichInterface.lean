import PotentialStatic

open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Kantorovich

/-- Compact criterion. The cost index in the potential bound can
be chosen pointwise. No monotonicity of the cost sequence is required. -/
def CompactDual (Z : Type) [TopologicalSpace Z] [MeasurableSpace Z] : Prop :=
  ∀ μ ν : Measure Z, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
  ∀ (A : ℝ) (c : ℕ → Z × Z → ℝ),
    (∀ n, Continuous (c n)) → (∀ n z, 0 ≤ c n z) →
    (∀ f g : Z → ℝ, Continuous f → Continuous g →
      (∀ x y : Z, ∃ n, f y - g x ≤ c n (x,y)) →
      (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A) →
    ∃ π : Measure (Z × Z), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      ∀ n, (∫ z, c n z ∂π) ≤ A

end ConvexMix.Kantorovich

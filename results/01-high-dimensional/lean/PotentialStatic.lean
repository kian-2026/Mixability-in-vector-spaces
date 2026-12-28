import SteinDual

/-!
The static quadratic duality principle. The sign convention assigns the
potential f to the terminal measure and g to the initial measure.
-/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

def StaticDual : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν → MemLp id 2 μ → MemLp id 2 ν →
    ∀ A : ℝ, (∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → Continuous g →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M ∧ |g x| ≤ M) →
      (∀ x y, f y - g x ≤ ‖x-y‖^2) →
      (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A) →
    transportSq μ ν ≤ (↑A : EReal)

end ConvexMix.Stein

import SteinDual
import ScheduleGaussian

/-! A weak velocity estimate on an arbitrary representation of the interpolating law. -/
open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- At a fixed interpolation time each coordinate of the velocity has the
correct action on smooth bounded tests and the total cost has the improved bound. -/
def SpeedWitness {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (XG : Ω → E × E) (l s : ℝ) : Prop :=
  ∃ v : Fin d → Ω → ℝ, (∀ i, MemLp (v i) 2 ρ) ∧
    (∀ i, ∀ f : E → ℝ, BoundedTest f →
      (∫ ω, ⟪tangent s (XG ω), axis i⟫ * f (path s (XG ω)) ∂ρ) =
        ∫ ω, v i ω * f (path s (XG ω)) ∂ρ) ∧
    (∑ i, ∫ ω, (v i ω)^2 ∂ρ) ≤ (d:ℝ)/l * (Schedule.Gaussian.speed l s)^2

end ConvexMix.Stein

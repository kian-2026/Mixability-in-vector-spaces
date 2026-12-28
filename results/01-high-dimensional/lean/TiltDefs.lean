import DensityContrast

open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath

variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- All moment, marginal, and displacement constraints on a coupling 
realizing the prescribed vector shift. -/
def TiltFeasible (μ : Measure X) (Y : X → E) (α κ A : ℝ) (w : E) (π : Measure (X × X)) : Prop :=
  IsProbabilityMeasure π ∧ π.fst = μ ∧
  Band μ (1-α*‖w‖) (1+α*‖w‖) π.snd ∧
  Contrast μ π.snd ((κ*‖w‖)^2) ∧
  (∫ x, Y x ∂π.snd) = w ∧
  (∫ z, ‖Y z.1 - Y z.2‖^2 ∂π) ≤ A*‖w‖^2

end ConvexMix.DensityPath

import LemmaFive
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Stein Schedule.Gaussian ConvexMix.Group

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A weak approximation by isotropic laws admitting the quantitative
Stein input. The matrix fields need not converge with the laws. -/
def SteinLimit (μ : Measure E) : Prop :=
  ∃ (hμ : IsProbabilityMeasure μ) (ν : ℕ → ProbabilityMeasure E),
    Tendsto ν atTop (𝓝 (⟨μ,hμ⟩ : ProbabilityMeasure E)) ∧
    ∀ i, Geometry.Iso (ν i : Measure E) id ∧ MemLp id 2 (ν i : Measure E) ∧
      SteinInput (ν i : Measure E)

end ConvexMix


import SteinWeakPositive
import ShiftScores

/-!
# Equation (11) for the uniform law itself

The regular Stein matrices have a common weak limit. The limiting field
has all the positive trace bounds, is positive semidefinite almost surely,
and gives integration by parts for all C¹ scalar tests.
-/

open MeasureTheory Set Matrix Filter
open scoped RealInnerProductSpace Topology Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

namespace ConvexMix
open Stein Stein.Field
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- Closedness of the quantitative matrix estimates under weak convergence
when the limiting measure has compact support. -/
theorem PositiveStein.of_weak {μ : Measure E} [IsProbabilityMeasure μ] {ν : ℕ → ProbabilityMeasure E}
    (hc : IsCompact μ.support) (hν : Converges ν μ)
    (hp : ∀ n, PositiveStein (ν n : Measure E)) : PositiveStein μ := by
  choose T hm hs hi ht using hp
  have hy (n : ℕ) := (hs n).mono fun _ hx => hx.isHermitian
  have hone (n : ℕ) : (∫ x, trace (T n x ^ 2) ∂(ν n : Measure E)) ≤ 2*(d:ℝ) := by
    simpa only [one_mul,mul_one,sq,trace_one,Fintype.card_fin] using ht n 1 PosSemidef.one
  obtain ⟨U,h⟩ := exists_matrix hν hm hy hone
  exact ⟨U,h.mem,h.positive hs,
    fun v => h.identity hc hν v (fun n => hi n v),
    fun H hH => h.transfer hν hy hH (fun n => ht n H hH)⟩

theorem positive_stein_of_density {μ : Measure E} (ha : KLS.admissibleMeasure μ)
    (h : KLS.HasSmoothBoundedConvexDensity μ) : PositiveStein μ := by
  have := ha.isProb
  obtain ⟨ν,hν,hreg⟩ := positive_stein_approx ha h
  exact PositiveStein.of_weak (ν := ν) h.isCompact_support hν (fun n => (hreg n).2)

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem positive_stein (hi : Geometry.Iso K.uniform (K.white L)) :
    PositiveStein (K.uniform.map (K.white L)) :=
  positive_stein_of_density (K.kls_admissible L hi) (K.white_smooth_density L)

theorem stein_input (hi : Geometry.Iso K.uniform (K.white L)) :
    SteinInput (K.uniform.map (K.white L)) := (K.positive_stein L hi).input

end Body
end ConvexMix

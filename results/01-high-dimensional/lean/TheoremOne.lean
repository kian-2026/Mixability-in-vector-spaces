import KLSBridge
import PotentialApprox
import Kantorovich

/-!
# Principal endpoints

The Gaussian approximation, including its transport duality, is a theorem.
The sufficient asymptotic statements take only a geometric isoperimetric
estimate. There is no assumption about sampling, prices or couplings.
-/
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-- Independent normalized sums with compact support. -/
theorem gaussian_estimate : GaussianEstimate :=
  Stein.gaussian_from_dual (Stein.StaticDual.smooth Kantorovich.static_dual)

/-- Optional geometric input stated using the exact KLS boundary convention.
This is a Cheeger inequality, distinct from the KLS14 Poincaré endpoint. -/
def LogCheeger : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ ν : Measure (KLS.Space d),
    KLS.admissibleMeasure ν →
      (ENNReal.ofReal (c * Real.sqrt (Real.log d)))⁻¹ ≤ KLS.cheegerConstant ν

theorem LogCheeger.on_bodies (h : LogCheeger) : BoundaryEstimate := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c,hc,fun d hd K L hi => ?_⟩
  have hp := Real.log_pos (show 1 < (d : ℝ) by exact_mod_cast (show 1 < d by omega))
  exact K.growth_of_cheeger L (by positivity) (hh d hd _ (K.kls_admissible L hi))

namespace Body
open ConvexMix.Price

/-- Proposition 1, with the same error bound at every coordinate. -/
theorem lemmaA (hi : BoundaryEstimate) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ k : ℕ, d ≤ k → k ≤ 2*d+1 →
      ∀ ν : Measure K.K, IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∃ P : Measure (Fin k → K.K), IsProbabilityMeasure P ∧
        P.real (success K.coords k)ᶜ ≤ A / (d:ℝ)^6 ∧
        ∀ i : Fin k, Close K.uniform (A*(d:ℝ)^(-(1/8:ℝ))) (P.map (fun z => z i)) ν :=
  candidate_law hi.functional gaussian_estimate ha hb

/-- Theorem 1. Density between two positive constants with the uniform centroid. -/
theorem theorem1 (hi : BoundaryEstimate) {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  prescribed_threshold hi.functional gaussian_estimate ha ha' hb

/-- The universal positive count is sharp, by the simplex. -/
theorem theorem1_sharp (hi : BoundaryEstimate) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, 0 < n →
      ((∀ K : Body d, K.Balanced n K.uniform) ↔ d+1 ≤ n) :=
  sharp_threshold hi.functional gaussian_estimate

/-- Corollary 1, including the equality case. -/
theorem corollary1 (hi : BoundaryEstimate)
    {a b c : ℝ} (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ f : K.K → ℝ, Integrable f K.uniform → Feasible K.uniform K.coords n f →
        c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) ∧
          ((∫ x, f x ∂ν) = 0 ↔ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) :=
  strict_price_threshold hi.functional gaussian_estimate hc hca ha hb
end Body
end ConvexMix

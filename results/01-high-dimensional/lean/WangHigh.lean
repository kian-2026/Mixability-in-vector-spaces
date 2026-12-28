import KLS.FullVerification
import TheoremOne
import KLSDensity
import UniformVolume

/-!
# Complete mixability in sufficiently high dimension

The geometric input is discharged by KLS.klsConjecture from
HongruZhao/KLS500, revision c1a50992a81456849996deef2971d4a0b3190bdd.
No explicit dimension threshold is asserted.
-/
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-- Cheeger growth on all whitenings, via the density formulation of KLS. -/
theorem boundary_verified : BoundaryEstimate :=
  boundary_of_kls KLS.klsConjecture

namespace Body
open ConvexMix.Price

/-- Proposition 1, with the same error bound at every coordinate. -/
theorem lemmaA_verified {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ k : ℕ, d ≤ k → k ≤ 2*d+1 →
      ∀ ν : Measure K.K, IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∃ P : Measure (Fin k → K.K), IsProbabilityMeasure P ∧
        P.real (success K.coords k)ᶜ ≤ A / (d:ℝ)^6 ∧
        ∀ i : Fin k, Close K.uniform (A*(d:ℝ)^(-(1/8:ℝ))) (P.map (fun z => z i)) ν :=
  lemmaA boundary_verified ha hb

/-- Theorem 1. Density between two positive constants with the uniform centroid. -/
theorem theorem1_verified {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  theorem1 boundary_verified ha ha' hb

/-- The universal positive count is sharp, by the simplex. -/
theorem theorem1_sharp_verified :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, 0 < n →
      ((∀ K : Body d, K.Balanced n K.uniform) ↔ d+1 ≤ n) :=
  theorem1_sharp boundary_verified

/-- Corollary 1, including the equality case. -/
theorem corollary1_verified
    {a b c : ℝ} (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ f : K.K → ℝ, Integrable f K.uniform → Feasible K.uniform K.coords n f →
        c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) ∧
          ((∫ x, f x ∂ν) = 0 ↔ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) :=
  corollary1 boundary_verified hc hca ha hb

/-- Uniform marginals, with a single threshold for all bodies and all counts.
The random vectors are coordinate-space valued. Each law is the pushforward
of the normalized volume on the body by inclusion. -/
theorem wang_high_dimensional :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
        IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
          P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
        ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid := by
  obtain ⟨D, hD⟩ := theorem1_sharp_verified
  exact ⟨D, fun d hd K n hn => ((hD d hd n (by omega)).mpr hn K).uniform_realization⟩

end Body
end ConvexMix

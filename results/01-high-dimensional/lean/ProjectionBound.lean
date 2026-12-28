import LowEndpoints
import WangHigh

/-!
# Consequences of Theorem 1 by projection

The same threshold D obtained from Theorem 1 suffices, without modification,
for the large-count conclusion in all dimensions.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

/-- Version of Theorem 1 for every dimension and all sufficiently large counts. -/
theorem theorem1_projection_verified {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d : ℕ, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ max (d+1) (D+1), K.Balanced n ν := by
  obtain ⟨D,hD⟩ := theorem1_verified ha ha' hb
  refine ⟨D,?_⟩
  intro d K ν hν hc hband n hn
  exact lower_dimensional_counts_band ha.le (zero_le_one.trans hb)
    (fun e he Q ρ hp hg h => hD e he Q ρ hp hg h (e+1) le_rfl) hn K ν hν hc hband

theorem uniform_endpoints_verified :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, K.Balanced (d+1) K.uniform := by
  obtain ⟨D,hD⟩ := theorem1_verified (a := 1) (b := 1) one_pos le_rfl le_rfl
  exact ⟨D,fun d hd K => hD d hd K K.uniform K.prob K.center
    (fun _ _ => by simp) (d+1) le_rfl⟩

theorem threshold_isLeast_verified (d : ℕ) :
    IsLeast (countThresholds d) (mixabilityThreshold d) := by
  obtain ⟨D,hD⟩ := uniform_endpoints_verified
  exact threshold_isLeast_of_endpoints hD d

/-- The least threshold lies between d+1 and max(d+1,D+1), so equals d+1
in all dimensions at or above D. -/
theorem threshold_bounds_verified :
    ∃ D : ℕ, (∀ d : ℕ, d+1 ≤ mixabilityThreshold d ∧
      mixabilityThreshold d ≤ max (d+1) (D+1)) ∧
      (∀ d ≥ D, mixabilityThreshold d = d+1) := by
  obtain ⟨D,hD⟩ := uniform_endpoints_verified
  exact ⟨D,threshold_bounds_of_endpoints hD,fun _ hd => threshold_eq_of_endpoints hD hd⟩

/-- The leftover open cases are the critical counts in finitely many dimensions. -/
theorem finite_endpoint_reduction_verified :
    ∃ D : ℕ, (∀ d ≥ D, ∀ K : Body d, K.Balanced (d+1) K.uniform) ∧
      ((∀ d ≥ 2, d < D → ∀ K : Body d, K.Balanced (d+1) K.uniform) ↔
       (∀ d ≥ 1, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform)) := by
  obtain ⟨D,hD⟩ := uniform_endpoints_verified
  exact ⟨D,hD,finite_endpoint_reduction hD⟩

end ConvexMix.Body

import Threshold9000
import Threshold14000
import HighVerified

/-! Endpoints in terms of the least positive count and Wang's
ambient-vector formulation. The threshold in dimension is only sufficient. -/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ}

/-- The explicit thresholds, with no analytic input left to supply. -/
theorem theorem2_verified (K : Body d) (hd : 9000 ≤ d) (hn : d+1 ≤ n) :
    K.Wang n := K.wang9000_verified hd hn

theorem sharp_threshold_verified (hd : 9000 ≤ d) :
    IsLeast (countThresholds d) (d+1) := by
  rw [← threshold9000 hd]
  exact threshold_isLeast_verified d

theorem explicit_threshold_bounds (d : ℕ) :
    d+1 ≤ mixabilityThreshold d ∧ mixabilityThreshold d ≤ max (d+1) 9001 := by
  exact threshold_bounds_of_endpoints (D := 9000)
    (fun _ he Q => Q.theorem2_9000_verified he le_rfl) d

/-- A count of at least 9001 works uniformly in all dimensions up to n-1
and no larger dimension can have this universal count. -/
theorem universal_count_iff (hn : 9001 ≤ n) :
    (∀ Q : Body d, Q.Wang n) ↔ d+1 ≤ n := by
  refine ⟨wang_lower (by omega),fun hc Q => Q.allDimensions9000 ?_⟩
  exact max_le hc hn

/-- A lower-dimensional counterexample to any prescribed count is
in particular confined to n ≤ 9000 and d ≤ 8999. -/
theorem counterexample_range (K : Body d) (hd : 1 ≤ d)
    (hn : d+1 ≤ n) (h : ¬ K.Wang n) :
    d ≤ 8999 ∧ n ≤ 9000 ∧ 2 ≤ n := by
  have : ¬ 9001 ≤ n := fun hx => h ((universal_count_iff hx).mpr hn K)
  omega

open MeasureTheory Set in
/-- A uniform explicit threshold for Lemma 4. Only the lower bound on
the count m of partner positions is necessary. -/
theorem replacement9000 (K : Body d) {m : ℕ} (hd : 9000 ≤ d) (hm : d ≤ m) :
    ∀ β : Measure K.K, IsFiniteMeasure β → β ≪ K.uniform →
      Integrable (fun x => (K.atRay m x)⁻¹) β →
      ∃ (R : Measure (Row K.coords (m+1))) (γ : Measure K.K),
        IsFiniteMeasure R ∧ R.real univ = (↑(m+1 : ℕ) : ℝ) * β.real univ ∧
        IsFiniteMeasure γ ∧ γ.real univ = m * β.real univ ∧
        ∀ s, MeasurableSet s → marg R s = β.real s + γ.real s ∧
          γ.real s ≤ 2*(m:ℝ)*(∫ x, (K.atRay m x)⁻¹ ∂β)*K.uniform.real s :=
  K.numerical_repair (Or.inl ⟨hd,rfl⟩) (verified_volumeGap14 (by omega)) hm

end ConvexMix.Body

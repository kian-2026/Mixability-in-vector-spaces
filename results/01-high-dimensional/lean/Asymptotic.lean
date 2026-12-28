import Restoration
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace Body
variable {r M c a b C : ℝ}

/-- Reduced hypotheses at the original sample level. In particular this
statement asks neither for an already repaired law nor for a total bound
on the probability that the sum fails to balance. -/
def Data (a b r M c C : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ K : Body d, K.RayInput r M c ∧
    ∀ k, d ≤ k → k ≤ 2*d+1 → GroupedSampler K.coords k K.uniform a b C

theorem inputs_of_data (ha : a ≤ 1) (hb : 1 ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (hc : 0 < c) (hC : 0 < C) (h : Data a b r M c C) :
    Inputs a b (blockConstant C) (momentConstant r M c) := by
  have hA := blockConstant_pos hC
  have hs := (rate_zero (blockConstant C)).eventually_le_const (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [h,hs,eventually_group_log,eventually_ge_atTop 9000] with d h₁ h₂ h₃ hd
  have blocks (K : Body d) (k : ℕ) (hk : d ≤ k) (hk' : k ≤ 2*d+1) :
      BlockEstimate K.coords k K.uniform a b (blockConstant C) :=
    blockEstimate_of_grouped hC (by omega) hk h₃ K.reg ((h₁ K).2 k hk hk')
  intro K k hk hk'
  refine ⟨blocks K k (by omega) hk',?_⟩
  cases k with
  | zero => omega
  | succ m =>
    exact restore hd (by omega) (by omega) hr hM hc (h₁ K).1 ha hb hA h₂
      (fun Q => blocks Q m (by omega) (by omega))

theorem prescribed_of_data (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hr : 0 < r) (hM : 0 ≤ M) (hc : 0 < c) (hC : 0 < C) (h : Data a b r M c C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  prescribed ha (ha'.trans hb) (blockConstant_pos hC) (by unfold momentConstant; positivity)
    (inputs_of_data ha' hb hr hM hc hC h)

theorem wang_of_data (hr : 0 < r) (hM : 0 ≤ M) (hc : 0 < c) (hC : 0 < C)
    (h : Data 1 1 r M c C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform :=
  wang_of_inputs (blockConstant_pos hC) (by unfold momentConstant; positivity)
    (inputs_of_data le_rfl le_rfl hr hM hc hC h)
end Body
end ConvexMix

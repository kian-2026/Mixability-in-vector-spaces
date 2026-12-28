import Asymptotic
import CapInput
import Bisection
import CrossMoves

/-!
# Reduction to local sampling, discharged in Assembly and Complete

The inverse moment below is unconditional. The two final theorems require
the common probability space in LocalSampler for every body and short
count, with a constant independent of the shape and dimension.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Group
variable {a b C : ℝ}

/-- Uniform second moment of the inverse depth of every reflected point.
Here 9000 is a sufficient bound for this lemma alone. -/
theorem depth_unconditional {d m : ℕ} (K : Body d) (hd : 9000 ≤ d) (hm : d ≤ m) :
    (∀ᵐ i ∂K.uniform, 0 < K.atRay m i) ∧
    Integrable (fun i => (K.atRay m i)⁻¹) K.uniform ∧
    Integrable (fun i => (K.atRay m i)⁻¹ ^ 2) K.uniform ∧
    (∫ i, (K.atRay m i)⁻¹ ^ 2 ∂K.uniform) ≤ momentConstant (1/128) 4 (1/8) :=
  all_depths hd hm (by norm_num) (by norm_num) (by norm_num)
    (K.ray_input hd (BM.all_volumes d))

theorem repair_of_blocks {d m : ℕ} (K : Body d) (hd : 9000 ≤ d)
    (hm : d ≤ m) (hu : m ≤ 2*d) (ha : a ≤ 1) (hb : 1 ≤ b)
    (hC : 0 < C) (hs : rate C d ≤ 1/4)
    (h : ∀ Q : Body d, BlockEstimate Q.coords m Q.uniform a b C) :
    Partners K.coords (m+1) K.uniform (momentConstant (1/128) 4 (1/8)) :=
  restore hd hm hu (by norm_num) (by norm_num) (by norm_num)
    (K.ray_input hd (BM.all_volumes d)) ha hb hC hs h

def Sampling (a b C : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ K : Body d, ∀ k, d ≤ k → k ≤ 2*d+1 → K.LocalSampler k a b C

theorem sampling_data (hC : 0 < C) (h : Sampling a b C) :
    Data a b (1/128) 4 (1/8) (groupFactor (pairFactor C)) := by
  have hp : 0 < pairFactor C := by linarith [le_pairFactor hC]
  filter_upwards [h, eventually_ge_atTop 9000] with d hs hd
  intro K
  refine ⟨K.ray_input hd (BM.all_volumes d), ?_⟩
  intro k hl hu
  exact fresh_to_grouped hp (by omega) (fresh_of_local (by omega) hC (hs K k hl hu))

/-- The same prescribed law in every position, including n = d+1. -/
theorem prescribed_asymptotic (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hC : 0 < C) (h : Sampling a b C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  prescribed_of_data ha ha' hb (by norm_num) (by norm_num) (by norm_num)
    (groupFactor_pos (by linarith [le_pairFactor hC])) (sampling_data hC h)

theorem wang_asymptotic (hC : 0 < C) (h : Sampling 1 1 C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform :=
  wang_of_data (by norm_num) (by norm_num) (by norm_num)
    (groupFactor_pos (by linarith [le_pairFactor hC])) (sampling_data hC h)
end ConvexMix.Body

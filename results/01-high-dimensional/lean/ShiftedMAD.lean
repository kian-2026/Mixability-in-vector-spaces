import MedianRatio
import MedianMAD

/-!
# The two-sided absolute deviation estimate
The bound is uniform over all centers, with both tail assumptions checked
for linear projections in WhiteMAD.
-/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Tail

theorem shifted_mad {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hc : LC μ f) (hn : LC μ (fun x => - f x))
    (h0 : surv μ f 0 = 1/2) (hn0 : surv μ (fun x => - f x) 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (t : ℝ) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2 ≤ 9/4 * (∫ x, |f x - t| ∂μ)^2 := by
  refine median_mad hc hn h0 hn0 hm hi hb (median_ratio hc h0 hm hi) ?_ t
  simpa only [neg_neg] using median_ratio hn hn0 hm.neg hi.neg

end ConvexMix.Tail

namespace ConvexMix.Tail

/-- The sharper factor used by the first kernel in Lemma 6. -/
theorem shifted_mad1482 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hc : LC μ f) (hn : LC μ (fun x => - f x))
    (h0 : surv μ f 0 = 1/2) (hn0 : surv μ (fun x => - f x) 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (t : ℝ) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2 ≤ 1.482^2 * (∫ x, |f x - t| ∂μ)^2 := by
  apply median_mad_of_bound hc hn h0 hn0 hm hi hb (sq_nonneg 1.482) _ t
  intro a b ea eb
  have ha : 0 ≤ a := ea.symm ▸ integral_nonneg fun _ => le_max_right _ _
  have hb' : 0 ≤ b := eb.symm ▸ integral_nonneg fun _ => le_max_right _ _
  have hl : 0.386 ≤ 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
  have h₁ : 0.386 * a ≤ b := by
    refine (mul_le_mul_of_nonneg_right hl ha).trans ?_
    rw [ea,eb]
    exact median_ratio_sharp hc h0 hm hi
  have h₂ : 0.386 * b ≤ a := by
    refine (mul_le_mul_of_nonneg_right hl hb').trans ?_
    rw [ea,eb]
    simpa only [neg_neg] using median_ratio_sharp hn hn0 hm.neg hi.neg
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), sq_nonneg (a+b)]

end ConvexMix.Tail

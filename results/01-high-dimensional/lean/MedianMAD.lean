import MedianMoment

/-!
# Absolute deviation from an arbitrary point

The signed indicators of the two strict half-lines balance. They certify
that zero minimizes the absolute loss. The gap in the variance estimate
factors as (3a-b)(3b-a)/4, where a,b are the one-sided means.
-/
open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Tail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ}

/-- No continuity, density or integrability beyond the first moment
is needed for optimality of this median. -/
theorem median_minimizes (h0 : surv μ f 0 = 1/2) (hn0 : surv μ (fun x => - f x) 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) (t : ℝ) :
    (∫ x, |f x| ∂μ) ≤ ∫ x, |f x - t| ∂μ := by
  let P := {x | 0 < f x}
  let N := {x | 0 < -f x}
  have hp : MeasurableSet P := measurableSet_lt measurable_const hm
  have hn : MeasurableSet N := measurableSet_lt measurable_const hm.neg
  have hP : μ.real P = 1/2 := h0
  have hN : μ.real N = 1/2 := hn0
  have hpi := (integrable_const (μ := μ) t).indicator hp
  have hni := (integrable_const (μ := μ) t).indicator hn
  have hle (x : X) :
      |f x| + (N.indicator (fun _ => t) x - P.indicator (fun _ => t) x) ≤ |f x - t| := by
    rcases lt_trichotomy (f x) 0 with h|h|h
    · rw [Set.indicator_of_mem (show x ∈ N from neg_pos.mpr h),
        Set.indicator_of_notMem (show x ∉ P from not_lt.mpr h.le),abs_of_neg h]
      linarith [neg_le_abs (f x - t)]
    · simp [N,P,h]
    · rw [Set.indicator_of_mem (show x ∈ P from h),
        Set.indicator_of_notMem (show x ∉ N from not_lt.mpr (neg_nonpos.mpr h.le)),abs_of_pos h]
      linarith [le_abs_self (f x - t)]
  have hsub : Integrable
      (fun x => N.indicator (fun _ => t) x - P.indicator (fun _ => t) x) μ := hni.sub hpi
  have hs := integral_mono (f := fun x =>
    |f x| + (N.indicator (fun _ => t) x - P.indicator (fun _ => t) x))
    (g := fun x => |f x - t|) (hi.abs.add hsub) (hi.sub (integrable_const _)).abs hle
  rw [integral_add hi.abs hsub,integral_sub hni hpi,integral_indicator_const _ hn,
    integral_indicator_const _ hp,hP,hN,sub_self,add_zero] at hs
  exact hs

theorem median_mad_of_bound (hc : LC μ f) (hn : LC μ (fun x => - f x))
    (h0 : surv μ f 0 = 1/2) (hn0 : surv μ (fun x => - f x) 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ a b : ℝ, a = (∫ x, max (f x) 0 ∂μ) → b = (∫ x, max (-f x) 0 ∂μ) →
      4 * a^2 + 4 * b^2 - (a - b)^2 ≤ C * (a + b)^2) (t : ℝ) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2 ≤ C * (∫ x, |f x - t| ∂μ)^2 := by
  let p := fun x => max (f x) 0
  let q := fun x => max (-f x) 0
  have hp : Integrable p μ := hi.sup (integrable_const _)
  have hq : Integrable q μ := hi.neg.sup (integrable_const _)
  have hp₂ := (median_moment_integrable hc h0 hm hi).1
  have hq₂ := (median_moment_integrable hn hn0 hm.neg hi.neg).1
  have ep := median_moment hc h0 hm hi (M := M)
    (fun x => (le_abs_self (f x)).trans (hb x))
  have eq := median_moment hn hn0 hm.neg hi.neg (M := M)
    (fun x => (neg_le_abs (f x)).trans (hb x))
  have hside (x : X) : f x = p x - q x ∧ |f x| = p x + q x ∧
      f x ^ 2 = p x ^ 2 + q x ^ 2 := by
    rcases le_total 0 (f x) with hx|hx
    · simp [p,q,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]
    · simp [p,q,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx]
  have h1 : (∫ x, f x ∂μ) = (∫ x, p x ∂μ) - (∫ x, q x ∂μ) :=
    (integral_congr_ae (Eventually.of_forall fun x => (hside x).1)).trans (integral_sub hp hq)
  have h2 : (∫ x, f x ^ 2 ∂μ) = (∫ x, p x ^ 2 ∂μ) + (∫ x, q x ^ 2 ∂μ) :=
    (integral_congr_ae (Eventually.of_forall fun x => (hside x).2.2)).trans (integral_add hp₂ hq₂)
  have h3 : (∫ x, |f x| ∂μ) = (∫ x, p x ∂μ) + (∫ x, q x ∂μ) :=
    (integral_congr_ae (Eventually.of_forall fun x => (hside x).2.1)).trans (integral_add hp hq)
  have h4 := pow_le_pow_left₀ (integral_nonneg (μ := μ) (f := fun x => |f x|)
    (fun x => abs_nonneg _)) (median_minimizes h0 hn0 hm hi t) 2
  rw [h3] at h4
  rw [h1,h2]
  dsimp only [p,q] at h4 ⊢
  linarith only [ep,eq,mul_le_mul_of_nonneg_left h4 hC, hs _ _ rfl rfl]

theorem median_mad (hc : LC μ f) (hn : LC μ (fun x => - f x))
    (h0 : surv μ f 0 = 1/2) (hn0 : surv μ (fun x => - f x) 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (ha : (∫ x, max (f x) 0 ∂μ) ≤ 3 * (∫ x, max (-f x) 0 ∂μ))
    (hb' : (∫ x, max (-f x) 0 ∂μ) ≤ 3 * (∫ x, max (f x) 0 ∂μ)) (t : ℝ) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2 ≤ 9/4 * (∫ x, |f x - t| ∂μ)^2 := by
  apply median_mad_of_bound hc hn h0 hn0 hm hi hb (by norm_num : (0:ℝ) ≤ 9/4) _ t
  rintro a b rfl rfl
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb')]

end ConvexMix.Tail

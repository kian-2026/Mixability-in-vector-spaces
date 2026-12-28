import Survival
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp comparison of one-sided first moments at the median

For a variable centered at a median let F(t) be the expected positive part
of its translate by t. The four-point inequality for its right tail gives
P(X > -t) F(0) ≤ F(t)/2. The increments of F are bounded by the same
tail probability times the length of a step. Backward iteration on
equal subdivisions yields a sharp exponential bound without densities.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Tail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ}

private def hingeMean (μ : Measure X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (f x + t) 0 ∂μ

private theorem hinge_int (hi : Integrable f μ) (t : ℝ) :
    Integrable (fun x => max (f x + t) 0) μ :=
  (hi.add (integrable_const t)).sup (integrable_const 0)

private theorem hinge_layer (hi : Integrable f μ) (t : ℝ) :
    hingeMean μ f t = ∫ s in Ioi (0:ℝ), surv μ f (-t+s) := by
  unfold hingeMean
  rw [(hinge_int hi t).integral_eq_integral_meas_lt
    (Eventually.of_forall fun _ => le_max_right _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hsp : 0 < s := hs
  have he : {x | s < max (f x + t) 0} = {x | -t + s < f x} := by
    ext x
    simp only [mem_ofPred_eq,lt_max_iff,not_lt.mpr hsp.le,or_false]
    constructor <;> intro h <;> linarith
  rw [he]
  rfl

private theorem hinge_tail (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hi : Integrable f μ) (hp : 0 < hingeMean μ f 0) {t : ℝ} (ht : 0 ≤ t) :
    surv μ f (-t) * hingeMean μ f 0 ≤ hingeMean μ f t * (1/2) := by
  have hm : hingeMean μ f 0 ≤ hingeMean μ f t := by
    apply integral_mono (hinge_int hi 0) (hinge_int hi t)
    exact fun x => max_le_max (by linarith) le_rfl
  have hI : Integrable (fun s => surv μ f (-t+s))
      (volume.restrict (Ioi (0:ℝ))) := by
    by_contra bad
    exact (hp.trans_le hm).ne' ((hinge_layer hi t).trans (integral_undef bad))
  rw [hinge_layer hi 0,hinge_layer hi t, ← integral_const_mul, ← integral_mul_const]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (hI.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa only [neg_zero,h0] using hc (-t) 0 s (by linarith) (le_of_lt hs)

private theorem hinge_increment (hm : Measurable f) (hi : Integrable f μ)
    (t h : ℝ) :
    hingeMean μ f t - hingeMean μ f (t-h) ≤ surv μ f (-t) * h := by
  have hs : MeasurableSet {x | -t < f x} := measurableSet_lt measurable_const hm
  unfold hingeMean surv
  rw [← integral_sub (hinge_int hi t) (hinge_int hi (t-h)),
    ← smul_eq_mul, ← integral_indicator_const h hs]
  refine integral_mono ((hinge_int hi t).sub (hinge_int hi (t-h)))
    ((integrable_const h).indicator hs) fun x => ?_
  change max (f x + t) 0 - max (f x + (t-h)) 0 ≤
    {x | -t < f x}.indicator (fun _ => h) x
  by_cases he : -t < f x
  · rw [indicator_of_mem (show x ∈ {x | -t < f x} from he),
      max_eq_left (by linarith : 0 ≤ f x + t)]
    linarith [le_max_left (f x + (t-h)) 0]
  · rw [indicator_of_notMem (show x ∉ {x | -t < f x} from he),
      max_eq_right (by linarith : f x + t ≤ 0)]
    linarith [le_max_right (f x + (t-h)) 0]

/-- The mean of the positive part at displacement 2F(0) log 2 is at
most twice its undisplaced value. -/
private theorem hinge_double (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) (hp : 0 < hingeMean μ f 0) :
    hingeMean μ f (2 * hingeMean μ f 0 * Real.log 2) ≤ 2 * hingeMean μ f 0 := by
  let P := hingeMean μ f 0
  let T := 2 * P * Real.log 2
  have step : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ k : ℕ,
      (1-a)^k * hingeMean μ f (k * (2 * P * a)) ≤ P := by
    intro a ha ha' k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      let h := 2 * P * a
      let t := ((k+1 : ℕ) : ℝ) * h
      have ht : 0 ≤ t := by
        unfold t h P
        positivity
      have ht' : t - h = k * (2 * P * a) := by
        unfold t h
        push_cast
        ring
      have hd := hinge_increment hm hi t h
      rw [ht'] at hd
      have hx : surv μ f (-t) * h ≤ hingeMean μ f t * a := by
        unfold h P
        linarith only [mul_le_mul_of_nonneg_right (hinge_tail hc h0 hi hp ht) ha]
      have he : (1-a) * hingeMean μ f t ≤ hingeMean μ f (k * (2 * P * a)) := by
        linarith only [hd,hx]
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr ha') _)).trans ih
  have H : Real.exp (-Real.log 2) * hingeMean μ f T ≤ P := by
    apply le_of_tendsto ((Real.tendsto_one_add_div_pow_exp (-Real.log 2)).mul_const _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have ha : 0 ≤ Real.log 2 / (n:ℝ) := div_nonneg
      (Real.log_nonneg (by norm_num)) hn0.le
    have ha' : Real.log 2 / (n:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hn0]
      linarith [Real.log_two_lt_d9]
    have Hn := step (Real.log 2 / (n:ℝ)) ha ha' n
    have he : (n:ℝ) * (2 * P * (Real.log 2 / n)) = T := by
      unfold T
      field_simp
    rw [he] at Hn
    simpa only [neg_div,sub_eq_add_neg] using Hn
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at H
  change hingeMean μ f T ≤ 2 * P
  linarith only [H]

/-- The sharp first-moment ratio. Only the right survival function
is required to satisfy the four-point inequality. -/
theorem median_ratio_sharp (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) :
    (2 * Real.log 2 - 1) * (∫ x, max (f x) 0 ∂μ) ≤ ∫ x, max (-f x) 0 ∂μ := by
  let P := hingeMean μ f 0
  let N := ∫ x, max (-f x) 0 ∂μ
  have hp0 : P = ∫ x, max (f x) 0 ∂μ := by simp [P,hingeMean]
  rw [← hp0]
  have hpn : 0 ≤ P := integral_nonneg fun _ => le_max_right _ _
  rcases hpn.eq_or_lt with hp|hp
  · rw [← hp,mul_zero]
    exact integral_nonneg fun _ => le_max_right _ _
  have hPN : (∫ x, f x ∂μ) = P - N := by
    rw [hp0]
    unfold N
    rw [← integral_sub (show Integrable (fun x => max (f x) 0) μ from
      hi.sup (integrable_const 0)) (show Integrable (fun x => max (-f x) 0) μ from
      hi.neg.sup (integrable_const 0))]
    exact integral_congr_ae (Eventually.of_forall fun x => (posPart_sub_negPart (f x)).symm)
  let T := 2 * P * Real.log 2
  have HT : P - N + T ≤ 2 * P := by
    have ht : (∫ x, f x + T ∂μ) ≤ hingeMean μ f T :=
      integral_mono (hi.add (integrable_const T)) (hinge_int hi T)
        fun _ => le_max_left _ _
    rw [integral_add hi (integrable_const T),hPN,integral_const,
      probReal_univ, one_smul] at ht
    exact ht.trans (hinge_double hc h0 hm hi hp)
  unfold T at HT
  change (2 * Real.log 2 - 1) * P ≤ N
  linarith only [HT]

/-- A convenient rational weakening of the sharp ratio. -/
theorem median_ratio (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) :
    (∫ x, max (f x) 0 ∂μ) ≤ 3 * (∫ x, max (-f x) 0 ∂μ) := by
  have ht : (1:ℝ)/3 ≤ 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
  have hi' : 0 ≤ ∫ x, max (f x) 0 ∂μ := integral_nonneg fun _ => le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right ht hi', median_ratio_sharp hc h0 hm hi]

end ConvexMix.Tail

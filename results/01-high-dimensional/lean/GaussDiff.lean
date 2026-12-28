import GaussClock

/-! Differentiation under the reparametrized expectation with integrable
local bounds, including continuity at both endpoints. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
open Schedule.Gaussian

variable {d : ℕ} {l : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem clock_mem (hl : 2000 ≤ l) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    clock l t ∈ Icc (0:ℝ) 1 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [←h,clock_zero]; exact ⟨le_rfl,zero_le_one⟩
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h',clock_one hl]; exact ⟨zero_le_one,le_rfl⟩
  exact Ioo_subset_Icc_self (clock_inside hl ⟨h,h'⟩)

theorem clock_cont (hl : 2000 ≤ l) : Continuous (clock l) :=
  continuous_iff_continuousAt.mpr (fun x => (clock_deriv hl x).hasDerivAt.continuousAt)

theorem moving_cont (hl : 2000 ≤ l) (F : Potential d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (moving F l t) := by
  have h : Continuous (path (d := d) t) := by unfold path; fun_prop
  exact F.cont.comp_continuous (continuous_const.prodMk h) (fun _ => ⟨clock_mem hl ht,mem_univ _⟩)

theorem moving_mean_cont (hl : 2000 ≤ l) (F : Potential d) :
    ContinuousOn (fun t => ∫ p, moving F l t p ∂μ.prod ν) (Icc (0:ℝ) 1) := by
  obtain ⟨B,_,hB,_⟩ := F.bounded
  apply continuousOn_of_dominated (bound := fun _ => B)
    (fun t ht => (moving_cont hl F ht).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun p => hB _ (clock_mem hl ht) (path t p))
    (integrable_const _)
  filter_upwards with p
  have h : Continuous (fun t => (clock l t,path t p)) :=
    (clock_cont hl).prodMk (by unfold path scale; fun_prop)
  exact F.cont.comp h.continuousOn (fun t ht => ⟨clock_mem hl ht,mem_univ _⟩)

theorem movingD_cont (hl : 2000 ≤ l) (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Continuous (movingD F l t) := by
  have h : Continuous (path (d := d) t) := by unfold path; fun_prop
  have h' : Continuous (tangent (d := d) t) := by unfold tangent; fun_prop
  apply (continuous_const.mul ((F.dt_cont _ (clock_inside hl ht)).comp h)).add
  exact continuous_finsetSum _ fun i _ => (h'.inner continuous_const).mul
    ((F.test _ (clock_inside hl ht) i).1.continuous.comp h)

theorem movingD_norm (F : Potential d) {t : ℝ}
    {B M : ℝ} (hb : ∀ x, ‖F.dt (clock l t) x‖ ≤ B ∧ ∀ i, ‖F.dx (clock l t) i x‖ ≤ B)
    (hr : ‖clockRate l t‖ ≤ M) (hM : ‖t / scale t‖ ≤ M) (p : E × E) :
    ‖movingD F l t p‖ ≤ M*B + ∑ _i : Fin d, (‖p.2‖ + M * ‖p.1‖) * B := by
  have htan : ‖tangent t p‖ ≤ ‖p.2‖ + M * ‖p.1‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add (mul_le_mul hr (hb _).1 (norm_nonneg _) ((norm_nonneg _).trans hr))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,Real.norm_eq_abs (⟪_,_⟫)]
  have hu : ‖axis i‖ = 1 := by simp [axis]
  have hh := abs_real_inner_le_norm (tangent t p) (axis i)
  rw [hu,mul_one] at hh
  exact mul_le_mul (hh.trans htan) ((hb _).2 i) (norm_nonneg _)
    ((norm_nonneg _).trans htan)

theorem moving_mean_deriv (hl : 2000 ≤ l) (hm : MemLp id 2 μ) (hn : MemLp id 2 ν)
    (F : Potential d) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ p, moving F l s p ∂μ.prod ν)
      (∫ p, movingD F l t p ∂μ.prod ν) t := by
  obtain ⟨B,_,hφ,hb⟩ := F.bounded
  let M := ‖t / scale t‖ + ‖clockRate l t‖ + 1
  have hc : ContinuousAt (fun r => ‖r / scale r‖) t :=
    (continuousAt_id.div (show ContinuousAt scale t by unfold scale; fun_prop)
      (scale_pos ht).ne').norm
  have hloc : ∀ᶠ r in 𝓝 t, ‖r / scale r‖ < M :=
    hc.eventually_lt continuousAt_const (by unfold M; linarith [norm_nonneg (clockRate l t)])
  have hrate : ∀ᶠ r in 𝓝 t, ‖clockRate l r‖ < M :=
    (show ContinuousAt (fun r => ‖clockRate l r‖) t from
      ((speed_cont hl).div_const _).norm.continuousAt).eventually_lt continuousAt_const
        (by unfold M; linarith [norm_nonneg (t / scale t)])
  let S := Ioo (0:ℝ) 1 ∩ {r | ‖r / scale r‖ < M ∧ ‖clockRate l r‖ < M}
  have hS : S ∈ 𝓝 t := inter_mem (isOpen_Ioo.mem_nhds ht) (hloc.and hrate)
  have hi : Integrable (fun p : E × E => M*B + ∑ _i : Fin d, (‖p.2‖ + M * ‖p.1‖) * B)
      (μ.prod ν) := by
    have h1 : Integrable (fun p => ‖p.1‖) (μ.prod ν) :=
      ((hm.integrable (by norm_num)).norm.comp_fst ν)
    have h2 : Integrable (fun p => ‖p.2‖) (μ.prod ν) :=
      ((hn.integrable (by norm_num)).norm.comp_snd μ)
    exact (integrable_const _).add (integrable_finsetSum _ fun _ _ =>
      (h2.add (h1.const_mul M)).mul_const B)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := moving F l) (F' := movingD F l) hS ?_ ?_
    (movingD_cont hl F ht).aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [hS] with r hr
    exact (moving_cont hl F (Ioo_subset_Icc_self hr.1)).aestronglyMeasurable
  · exact Integrable.of_bound (moving_cont hl F (Ioo_subset_Icc_self ht)).aestronglyMeasurable B
      (Eventually.of_forall fun p => hφ _ (Ioo_subset_Icc_self (clock_inside hl ht)) (path t p))
  · filter_upwards with p
    exact fun r hr => movingD_norm F (hb _ (clock_inside hl hr.1)) hr.2.2.le hr.2.1.le p
  · filter_upwards with p
    exact fun r hr => moving_deriv hl F hr.1 p

end ConvexMix.Stein

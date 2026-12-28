import WhiteVolume
import Survival
import Mathlib.Analysis.LocallyConvex.Separation

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix
namespace Tail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ}

/-- A positive variable with log-concave survival has decreasing mean residual life. -/
theorem residual (hp : ∀ x, 0 < f x) (hc : LC μ f) (hi : Integrable f μ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, max (f x - t) 0 ∂μ) ≤ surv μ f t * (∫ x, f x ∂μ) := by
  have hf : 0 ≤ f := fun x => (hp x).le
  have he : surv μ f 0 = 1 := by
    simp [surv,hp,Measure.real_def]
  have hE : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hf hi]
    have : Function.support f = univ := eq_univ_of_forall fun x => (hp x).ne'
    rw [this,measure_univ]
    exact one_pos
  have hg : Integrable (fun x => max (f x - t) 0) μ := by
    refine hi.mono' ((hi.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ ht) (hf x)
  have layer : (∫ s in Ioi (0:ℝ), surv μ f s) = ∫ x, f x ∂μ :=
    (hi.integral_eq_integral_meas_lt (Eventually.of_forall hf)).symm
  have hs : Integrable (surv μ f) (volume.restrict (Ioi (0:ℝ))) := by
    by_contra hbad
    exact hE.ne' (layer.symm.trans (integral_undef hbad))
  rw [hg.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _),
    ← layer, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    (hs.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
  have heq : {x | s < max (f x - t) 0} = {x | t + s < f x} := by
    have hsp : 0 < s := hs'
    ext x
    simp [not_lt.mpr hsp.le,lt_sub_iff_add_lt,add_comm]
  have h := hc 0 t s ht (le_of_lt hs')
  rw [he,one_mul,zero_add,mul_comm (surv μ f s)] at h
  change μ.real {x | s < max (f x - t) 0} ≤ _
  rw [heq]
  exact h

private theorem triangle_area {z M : ℝ} (hz : 0 ≤ z) (hb : z ≤ M) :
    (∫ t in Ioc (0:ℝ) M, max (z - max t 0) 0) = z^2 / 2 := by
  calc
    _ = ∫ t in Ioc (0:ℝ) z, max (z - max t 0) 0 := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
        (Ioc_subset_Ioc_right hb) (Eventually.of_forall fun t ht => ?_)
      have h : z < t := not_le.mp fun h => ht.2 ⟨ht.1.1,h⟩
      rw [max_eq_left ht.1.1.le,max_eq_right (sub_nonpos.mpr h.le)]
    _ = ∫ t in Ioc (0:ℝ) z, z-t := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      change max (z - max t 0) 0 = z - t
      rw [max_eq_left ht.1.le,max_eq_left (sub_nonneg.mpr ht.2)]
    _ = z^2 / 2 := by
      have hid : Continuous (fun x : ℝ => x) := continuous_id
      rw [← intervalIntegral.integral_of_le hz,intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) (hid.intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_id,smul_eq_mul]
      ring

/-- Integrate the residual bound and use the area under a linear triangle. -/
theorem second_le_twice_mean_sq (hp : ∀ x, 0 < f x) (hc : LC μ f)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, f x ≤ M) :
    (∫ x, f x ^ 2 ∂μ) ≤ 2 * (∫ x, f x ∂μ)^2 := by
  let H : X → ℝ → ℝ := fun x t => max (f x - max t 0) 0
  let ν := (volume : Measure ℝ).restrict (Ioc 0 M)
  have : IsFiniteMeasure ν := by
    unfold ν
    infer_instance
  have hH : Integrable (Function.uncurry H) (μ.prod ν) := by
    refine (integrable_const M).mono' (by unfold H Function.uncurry; fun_prop)
      (Eventually.of_forall fun p => ?_)
    change ‖max (f p.1 - max p.2 0) 0‖ ≤ M
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (le_max_right _ _)).trans (hb p.1))
      ((hp p.1).le.trans (hb p.1))
  have hE : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi]
    have : Function.support f = univ := eq_univ_of_forall fun x => (hp x).ne'
    rw [this,measure_univ]
    exact one_pos
  have layer : (∫ s in Ioi (0:ℝ), surv μ f s) = ∫ x, f x ∂μ :=
    (hi.integral_eq_integral_meas_lt (Eventually.of_forall fun x => (hp x).le)).symm
  have hs : Integrable (surv μ f) (volume.restrict (Ioi (0:ℝ))) := by
    by_contra hbad
    exact hE.ne' (layer.symm.trans (integral_undef hbad))
  have hsub : ν ≤ volume.restrict (Ioi (0:ℝ)) := Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  have harea (x) : (∫ t, H x t ∂ν) = f x ^ 2 / 2 := triangle_area (hp x).le (hb x)
  have bound : (∫ x, f x ^ 2 ∂μ) / 2 ≤ (∫ x, f x ∂μ)^2 := by
    calc
      _ = ∫ t, ∫ x, H x t ∂μ ∂ν := by
        rw [← integral_integral_swap hH]
        simp_rw [harea]
        rw [integral_div]
      _ ≤ ∫ t, surv μ f t * (∫ x, f x ∂μ) ∂ν := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun t => integral_nonneg fun x => le_max_right _ _)
          ((hs.mono_measure hsub).mul_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp only [H,max_eq_left ht.1.le]
        exact residual hp hc hi ht.1.le
      _ ≤ ∫ t in Ioi (0:ℝ), surv μ f t * (∫ x, f x ∂μ) := by
        exact setIntegral_mono_set (hs.mul_const _)
          (Eventually.of_forall fun _ => mul_nonneg measureReal_nonneg hE.le)
          (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)
      _ = _ := by rw [integral_mul_const,layer,sq]
  linarith

omit [IsProbabilityMeasure μ] in
theorem LC.translate (hc : LC μ f) (a : ℝ) : LC μ (fun x => f x + a) := by
  have h (t : ℝ) : surv μ (fun x => f x + a) t = surv μ f (t-a) := by
    simp only [surv,sub_lt_iff_lt_add]
  intro u v t huv ht
  rw [h,h,h,h,add_sub_right_comm v,add_sub_right_comm u]
  exact hc _ _ _ (sub_le_sub_right huv a) ht

/-- The distance from the mean to a strict support bound is at least one
standard deviation. Compactness here only supplies integrability and an upper bound. -/
theorem lower_support [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (hc : LC μ f) (hf : Continuous f) (h0 : (∫ x, f x ∂μ) = 0)
    (h2 : (∫ x, f x ^ 2 ∂μ) = 1) {a : ℝ} (hp : ∀ x, 0 < f x + a) : 1 ≤ a := by
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => f x ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Continuous (fun x => f x + a) := hf.add continuous_const
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image ht.continuousOn
  have h := second_le_twice_mean_sq hp (hc.translate a) ht.measurable
    (hi.add (integrable_const _)) (M := M) (fun x => hM ⟨x,mem_univ x,rfl⟩)
  have hm : (∫ x, f x + a ∂μ) = a := by
    rw [integral_add hi (integrable_const _),h0,integral_const]
    simp [Measure.real_def]
  have hpos : 0 ≤ a := hm ▸ integral_nonneg (μ := μ) (f := fun x => f x + a)
    (fun x => (hp x).le)
  have hsq : (∫ x, (f x + a)^2 ∂μ) = 1 + a^2 := by
    have he (x : X) : (f x + a)^2 = f x ^ 2 + ((2*a)*f x + a^2) := by ring
    simp_rw [he]
    have hig : Integrable (fun x => 2*a*f x + a^2) μ :=
      (hi.const_mul _).add (integrable_const _)
    rw [integral_add hi2 hig,
      integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,h0,h2]
    simp [Measure.real_def]
  rw [hm,hsq] at h
  nlinarith

end Tail

namespace Body
variable {d : ℕ} (K : Body d)
local notation "E" => (EuclideanSpace ℝ (Fin d))
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- A strictly separating projection of a point in the open unit ball
would contradict the one-dimensional support bound. -/
theorem white_ball (iso : Geometry.Iso K.uniform (K.white L))
    (hlc : ∀ v : E, Tail.LC K.uniform (fun i => ⟪K.white L i,v⟫)) :
    ball (0 : E) 1 ⊆ K.imageBody L := by
  intro p hp
  by_contra h
  obtain ⟨w,b,hp',hw⟩ := geometric_hahn_banach_point_closed
    (K.imageBody_convex L) (K.imageBody_compact L).isClosed h
  let u := (InnerProductSpace.toDual ℝ E).symm w
  have hu (x : E) : ⟪x,u⟫ = w x := by
    rw [real_inner_comm]
    simp [u,InnerProductSpace.toDual_symm_apply]
  have hs (x : K.K) : ⟪p,u⟫ < ⟪K.white L x,u⟫ := by
    rw [hu,hu]
    exact hp'.trans (hw _ ⟨x.val,x.property,rfl⟩)
  have hn : u ≠ 0 := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure K.uniform
    intro hz
    simpa [hz] using hs x
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,(norm_pos_iff.mpr hn).ne']
  have hpos (x : K.K) : 0 < ⟪K.white L x,v⟫ + -⟪p,v⟫ := by
    rw [← sub_eq_add_neg,sub_pos,real_inner_smul_right,real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (hs x) (inv_pos.mpr (norm_pos_iff.mpr hn))
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (fun i => ⟪K.white L i,v⟫) :=
    (L.continuous.comp (continuous_subtype_val.sub continuous_const)).inner continuous_const
  have hmin := Tail.lower_support (hlc v) hc (iso v hv).1 (iso v hv).2 hpos
  have hb : -⟪p,v⟫ ≤ ‖p‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm p v)
  rw [hv,mul_one] at hb
  exact (not_le.mpr (mem_ball_zero_iff.mp hp)) (hmin.trans hb)

end Body
end ConvexMix

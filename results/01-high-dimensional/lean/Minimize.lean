import Bodies
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.FiniteDimension
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace Body
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)
local notation "D" => ((Fin d → ℝ) →L[ℝ] ℝ)

/-- Every level set of a nonzero linear functional is Lebesgue-null. -/
theorem plane_null (y : V) {w : D} (hw : w ≠ 0) (a : ℝ) :
    volume {z : V | w (z-y) = a} = 0 := by
  by_cases he : ∃ z, w (z-y) = a
  · obtain ⟨z,hz⟩ := he
    let S : AffineSubspace ℝ V := AffineSubspace.mk' z w.toLinearMap.ker
    have hn : S ≠ ⊤ := by
      intro ht
      apply hw
      ext v
      have h : v+z ∈ S := ht.symm ▸ AffineSubspace.mem_top ℝ V _
      have h' := AffineSubspace.mem_mk'.mp h
      simpa [vsub_eq_sub,LinearMap.mem_ker] using h'
    apply measure_mono_null _ (Measure.addHaar_affineSubspace volume S hn)
    intro p hp
    apply AffineSubspace.mem_mk'.mpr
    change w (p-z) = 0
    rw [show p-z = (p-y)-(z-y) by abel, map_sub, hz, show w (p-y) = a from hp, sub_self]
  · have hh : {z : V | w (z-y) = a} = ∅ := eq_empty_of_forall_notMem (fun z h => he ⟨z,h⟩)
    rw [hh,measure_empty]

/-- The hinge functional, with an extra intercept for the recession function. -/
def cost (K : Body d) (y : V) (a : ℝ) (w : D) :=
  ∫ z in K.K, max (a-w (z-y)) 0 ∂volume

theorem cost_continuous (K : Body d) (y : V) (a : ℝ) :
    Continuous (cost K y a) := by
  let : ProperSpace D := FiniteDimensional.proper_real _
  apply continuous_parametric_integral_of_continuous (f := fun (w : D) (z : V) =>
    max (a-w (z-y)) 0) _ K.compact
  exact (continuous_const.sub (continuous_fst.clm_apply
    (continuous_snd.sub continuous_const))).max continuous_const

theorem cost_integrable (K : Body d) (y : V) (a : ℝ) (w : D) :
    Integrable (fun z => max (a-w (z-y)) 0) (volume.restrict K.K) :=
  (continuous_const.sub (w.continuous.comp
    (continuous_id.sub continuous_const)) |>.max continuous_const).continuousOn.integrableOn_compact K.compact

theorem cost_pos (K : Body d) (y : V) (w : D) (hw : w ≠ 0)
    (h : 0 < volume (K.K ∩ {z | w (z-y) ≤ 0})) :
    0 < cost K y 0 w := by
  rw [cost, integral_pos_iff_support_of_nonneg (f := fun z : V => max (0-w (z-y)) 0) (fun _ => le_max_right _ _)
    (cost_integrable K y 0 w)]
  apply lt_of_lt_of_le h
  rw [Measure.restrict_apply' K.compact.measurableSet]
  apply measure_mono_ae
  have hz : ∀ᵐ z ∂volume, w (z-y) ≠ 0 := by
    rw [ae_iff]
    simpa using plane_null y hw 0
  filter_upwards [hz] with z hn
  intro hmem
  obtain ⟨hk, hz'⟩ := hmem
  exact ⟨(lt_max_of_lt_left (sub_pos.mpr (lt_of_le_of_ne hz' hn))).ne',hk⟩

theorem cost_scale (K : Body d) (y : V) (w : D) (t : ℝ) (ht : 0 ≤ t) :
    cost K y 0 (t • w) = t * cost K y 0 w := by
  unfold cost
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht, mul_zero, mul_sub]

theorem min_cost (K : Body d) (y : V)
    (h : ∀ w : D, 0 < volume (K.K ∩ {z | w (z-y) ≤ 0})) :
    ∃ w : D, ∀ v, cost K y 1 w ≤ cost K y 1 v := by
  let : ProperSpace D := FiniteDimensional.proper_real _
  by_cases he : (Metric.sphere (0 : D) 1).Nonempty
  · obtain ⟨u,hu,hu'⟩ := (isCompact_sphere (0:D) 1).exists_isMinOn he
      (cost_continuous K y 0).continuousOn
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have a := cost_pos K y u (by intro e; simp [e] at hu1) (h u)
    have h0 : 0 ≤ cost K y 1 0 := integral_nonneg (fun _ => le_max_right _ _)
    let R := cost K y 1 0 / cost K y 0 u
    have hr : 0 ≤ R := div_nonneg h0 a.le
    have hor : (0 : D) ∈ Metric.closedBall (0 : D) R := Metric.mem_closedBall_self hr
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:D) R).exists_isMinOn ⟨0,hor⟩
      (cost_continuous K y 1).continuousOn
    refine ⟨w,fun v => ?_⟩
    by_cases hv : v ∈ Metric.closedBall (0:D) R
    · exact hw hv
    have hv' : R < ‖v‖ := by simpa [Metric.mem_closedBall] using hv
    have hn := lt_of_le_of_lt hr hv'
    have hv₁ : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : D) 1 := by
      simp [norm_smul,hn.ne']
    have hv₂ := mul_le_mul_of_nonneg_left (hu' hv₁) hn.le
    rw [← cost_scale K y (‖v‖⁻¹ • v) _ hn.le, smul_inv_smul₀ hn.ne'] at hv₂
    apply (hw hor).trans
    apply ((div_lt_iff₀ a).mp hv').le.trans
    apply hv₂.trans
    apply integral_mono (cost_integrable K y 0 v) (cost_integrable K y 1 v)
    intro z
    exact max_le_max (sub_le_sub (by norm_num : (0:ℝ) ≤ 1) le_rfl) le_rfl
  · refine ⟨0, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [hv]
    · have hn := norm_pos_iff.mpr hv
      exact (he ⟨‖v‖⁻¹ • v, by
        simp [norm_smul,hn.ne']⟩).elim
end Body
end ConvexMix

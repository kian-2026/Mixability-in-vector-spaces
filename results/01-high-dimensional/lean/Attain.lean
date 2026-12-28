import GaugeLaw
import Cut
import Mathlib.Analysis.InnerProductSpace.Dual
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open scoped RealInnerProductSpace
namespace Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => (EuclideanSpace ℝ (Fin d))

theorem cap_meas (y : V) (v : Plane d) : MeasurableSet (K.cap y v) :=
  measurableSet_le (v.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const))
    measurable_const

theorem plane_ae (y : V) {w : Plane d} (hw : w ≠ 0) :
    ∀ᵐ z ∂K.uniform, w (z.val-y) ≠ 0 := by
  rw [ae_iff]
  simp only [not_not,uniform,Measure.smul_apply,smul_eq_mul,
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply]
  have h := measure_mono_null (μ := volume)
    (show Subtype.val '' {z : K.K | w (z.val-y) = 0} ⊆ {v : V | w (v-y) = 0} by
      rintro _ ⟨z,hz,rfl⟩;exact hz) (plane_null y hw 0)
  rw [h,mul_zero]

theorem cap_cont (y : V) {w : Plane d} (hw : w ≠ 0) :
    ContinuousAt (fun v => K.uniform.real (K.cap y v)) w := by
  let f := fun v : Plane d => (K.cap y v).indicator (1 : K.K → ℝ)
  have he : (fun v => K.uniform.real (K.cap y v)) =
      fun v => ∫ z, f v z ∂K.uniform := funext fun v =>
    (integral_indicator_one (K.cap_meas y v)).symm
  rw [he]
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · exact Eventually.of_forall fun v =>
      ((integrable_const (1:ℝ)).indicator (K.cap_meas y v)).aestronglyMeasurable
  · exact Eventually.of_forall fun v => Eventually.of_forall fun z => by
      by_cases h : z ∈ K.cap y v <;> simp [f,h]
  · exact integrable_const _
  filter_upwards [K.plane_ae y hw] with z hz
  have hv : Continuous (fun v : Plane d => v (z.val-y)) := continuous_id.clm_apply continuous_const
  rcases lt_or_gt_of_ne hz with hn|hp
  · have hh : ∀ᶠ v in 𝓝 w, f v z = 1 :=
      ((hv.tendsto w).eventually (gt_mem_nhds hn)).mono fun v h =>
        indicator_of_mem (show z ∈ K.cap y v from (show v (z.val-y) < 0 from h).le) _
    exact (continuousAt_const (y := (1:ℝ))).congr (EventuallyEq.symm hh)
  · have hh : ∀ᶠ v in 𝓝 w, f v z = 0 :=
      ((hv.tendsto w).eventually (lt_mem_nhds hp)).mono fun v h =>
        indicator_of_notMem (show z ∉ K.cap y v from not_le.mpr (show 0 < v (z.val-y) from h)) _
    exact (continuousAt_const (y := (0:ℝ))).congr (EventuallyEq.symm hh)

theorem attain (hd : 0 < d) (y : V) :
    ∃ w : Plane d, w ≠ 0 ∧ K.uniform.real (K.cap y w) ≤ K.depth y := by
  let : ProperSpace (Plane d) := FiniteDimensional.proper_real _
  have hs (v : Plane d) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Plane d) 1 := by
    simp [norm_smul,(norm_pos_iff.mpr hv).ne']
  let v : Plane d := ContinuousLinearMap.proj ⟨0,hd⟩
  have hv : v ≠ 0 := by
    intro h
    have hu := DFunLike.congr_fun h (fun _ => (1:ℝ))
    exact one_ne_zero (show (1:ℝ) = 0 from hu)
  have hn : ∀ z ∈ Metric.sphere (0 : Plane d) 1, z ≠ 0 := by
    rintro _ h rfl
    simp at h
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere (0:Plane d) 1).exists_isMinOn
    ⟨_,hs v hv⟩ (f := fun w => K.uniform.real (K.cap y w))
    (fun z hz => (K.cap_cont y (hn z hz)).continuousWithinAt)
  refine ⟨w, hn w hw,le_ciInf ?_⟩
  intro z
  by_cases he : z = 0
  · refine measureReal_mono ?_
    intro i _
    change z _ ≤ 0
    simp [he]
  have heq : K.cap y (‖z‖⁻¹ • z) = K.cap y z := by
    ext i
    change ‖z‖⁻¹ * z (i.val-y) ≤ 0 ↔ z (i.val-y) ≤ 0
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr he),mul_zero]
  rw [← heq]
  exact hmin (hs z he)
end Body
end ConvexMix

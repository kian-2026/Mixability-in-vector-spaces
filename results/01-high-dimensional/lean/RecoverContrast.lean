import DensityContrast
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Recovering the bounded density and its exact quadratic cost

The measure band bounds the Radon–Nikodym derivative almost everywhere.
The contrast estimate on continuous functions then extends to all of
L² by density. Testing at the density increment itself loses no constant.
-/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Continuous tests detect the entire squared L² norm. -/
private theorem recover_energy {g : X → ℝ} {G : ℝ} (hg : MemLp g 2 μ) (hG : 0 ≤ G)
    (h : ∀ f : C(X,ℝ), (∫ x, g x * f x ∂μ)^2 ≤ G * ∫ x, f x^2 ∂μ) :
    (∫ x, g x^2 ∂μ) ≤ G := by
  let v := hg.toLp g
  let T := ContinuousMap.toLp 2 μ ℝ (E := ℝ)
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
  have hh : ⟪v,v⟫^2 ≤ G * ⟪v,v⟫ := by
    refine hd.induction_on (p := fun u => ⟪v,u⟫^2 ≤ G * ⟪u,u⟫) v
      (isClosed_le ((continuous_const.inner continuous_id).pow 2)
        (continuous_const.mul (continuous_id.inner continuous_id))) ?_
    intro f
    have hf : (T f : X → ℝ) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
    have ha : ⟪v,T f⟫ = ∫ x, g x * f x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      have hv : (v : X → ℝ) =ᵐ[μ] g := hg.coeFn_toLp
      filter_upwards [hv, hf] with x hx hy
      rw [Real.inner_apply, hx, hy]
    have hb : ⟪T f,T f⟫ = ∫ x, f x^2 ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [Real.inner_apply, hx, sq]
    rw [ha,hb]
    exact h f
  have he : ⟪v,v⟫ = ∫ x, g x^2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hv : (v : X → ℝ) =ᵐ[μ] g := hg.coeFn_toLp
    filter_upwards [hv] with x hx
    rw [Real.inner_apply, hx, sq]
  rw [← he]
  by_contra! hn
  exact hh.not_gt (by rw [sq]; exact mul_lt_mul_of_pos_right hn (hG.trans_lt hn))

/-- A measure band and the continuous-test contrast recover a measurable,
centred increment with both the pointwise bound and the stated L² budget. -/
theorem recover_contrast {a G : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : Band μ (1-a) (1+a) ν) (hc : Contrast μ ν G) :
    ∃ g : X → ℝ, Measurable g ∧ (∫ x, g x ∂μ) = 0 ∧
      (∀ᵐ x ∂μ, |g x| ≤ a) ∧ (∫ x, g x^2 ∂μ) ≤ G ∧
      ν = μ.withDensity (fun x => ENNReal.ofReal (1 + g x)) := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul
    (h.measures (sub_nonneg.mpr ha1) (add_nonneg zero_le_one ha)).2
  let p := fun x => (ν.rnDeriv μ x).toReal
  let g := fun x => p x - 1
  have hp : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hm : Measurable g := (Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub measurable_const
  have lo : (fun _ => 1-a) ≤ᵐ[μ] p := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hp fun s hs _ => ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (h s hs).1.trans_eq (Measure.setIntegral_toReal_rnDeriv hac s).symm
  have hi : p ≤ᵐ[μ] (fun _ => 1+a) := by
    refine ae_le_of_forall_setIntegral_le hp (integrable_const _) fun s hs _ => ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (Measure.setIntegral_toReal_rnDeriv hac s).trans_le (h s hs).2
  have hbound : ∀ᵐ x ∂μ, |g x| ≤ a := by
    filter_upwards [lo,hi] with x hx hy
    change |p x - 1| ≤ a
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨g,hm,?_,hbound,?_,?_⟩
  · unfold g
    rw [integral_sub hp (integrable_const _), integral_const, probReal_univ, one_smul,
      show (∫ x, p x ∂μ) = ν.real univ from Measure.integral_toReal_rnDeriv hac,
      probReal_univ, sub_self]
  · have hg : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable a
      (by simpa only [Real.norm_eq_abs] using hbound)
    have hG : 0 ≤ G := by simpa using hc (fun _ => 1) continuous_const
    refine recover_energy hg hG fun f => ?_
    have hfi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable f ρ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (∫ x, g x * f x ∂μ) = (∫ x, f x ∂ν) - ∫ x, f x ∂μ := by
      simp only [g, p, sub_mul, one_mul]
      rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hac).mpr (hfi ν)) (hfi μ),
        integral_toReal_rnDeriv_mul hac]
    rw [he]
    exact hc f f.continuous
  · refine (Measure.withDensity_rnDeriv_eq ν μ hac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
    change ν.rnDeriv μ x = ENNReal.ofReal (1 + ((ν.rnDeriv μ x).toReal - 1))
    rw [add_sub_cancel, ENNReal.ofReal_toReal hx.ne]

end ConvexMix.DensityPath

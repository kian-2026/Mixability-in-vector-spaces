import PriceTilt
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The bounded norming function and its exact tilted law

Hahn--Banach provides a functional on L¹. We recover the paper's scalar
function by taking the Radon--Nikodym derivative of the associated tilted
law. Saturation of the L¹ bound identifies the signs on both nonzero sets.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Price
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {d : ℕ} {u : Fin d → X → ℝ} {f : X → ℝ}

/-- Recover a bounded function representing the functional, retaining
the probability law used for the four-row tilt. -/
theorem norming_law (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    ∃ (h : X → ℝ) (z : ℝ) (σ : Measure X), Measurable h ∧
      (∀ᵐ x ∂μ, |h x| ≤ 1) ∧ (∀ i, (∫ x, h x * u i x ∂μ) = 0) ∧
      (∫ x, h x * f x ∂μ) = distance μ u f ∧
      0 ≤ z ∧ z ≤ 1 ∧ z^2 = (1 + (∫ x, h x ∂μ))/2 ∧
      IsProbabilityMeasure σ ∧ Band μ (z^2) (1+z^2) σ ∧
      σ = μ.withDensity (fun x => ENNReal.ofReal (1 + ((∫ y, h y ∂μ) - h x)/2)) ∧
      ∀ g : X → ℝ, Integrable g μ →
        (∫ x, g x ∂σ) = (1/2 + z^2) * (∫ x, g x ∂μ) - (∫ x, h x * g x ∂μ)/2 := by
  obtain ⟨L,hl,hL,hfL⟩ := norming hu hf
  obtain ⟨z,hz,hz1,σ,hσ,hb,he⟩ := explicit_tilt L hl
  have hd := upper hb (by positivity)
  have hac := ac hd
  let p := fun x => (σ.rnDeriv μ x).toReal
  let h := fun x => 1 + 2*z^2 - 2*p x
  have hp : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hm : Measurable h :=
    measurable_const.sub (measurable_const.mul (Measure.measurable_rnDeriv σ μ).ennreal_toReal)
  have lo : (fun _ => z^2) ≤ᵐ[μ] p := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hp fun s hs _ => ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact (hb s hs).1.trans_eq (Measure.setIntegral_toReal_rnDeriv hac s).symm
  have hi : p ≤ᵐ[μ] (fun _ => 1+z^2) := by
    refine ae_le_of_forall_setIntegral_le hp (integrable_const _) fun s hs _ => ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact (Measure.setIntegral_toReal_rnDeriv hac s).trans_le (hb s hs).2
  have hrep (g : X → ℝ) (hg : Integrable g μ) :
      (∫ x, h x * g x ∂μ) = L (hg.toL1 g) := by
    have hgσ := (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hd
    have hpg := (integrable_toReal_rnDeriv_mul_iff hac).mpr hgσ
    simp only [h,p,sub_mul,mul_assoc]
    rw [integral_sub (hg.const_mul _) (hpg.const_mul _),integral_const_mul,
      integral_const_mul,integral_toReal_rnDeriv_mul hac,he g hg]
    ring
  have hav : (∫ x, h x ∂μ) = 2*z^2 - 1 := by
    unfold h
    rw [integral_sub (integrable_const _) (hp.const_mul _),integral_const_mul,
      show (∫ x, p x ∂μ) = σ.real univ from Measure.integral_toReal_rnDeriv hac,
      integral_const,probReal_univ,probReal_univ,one_smul]
    ring
  refine ⟨h,z,σ,hm,?_,fun i => (hrep _ (hu i)).trans (hL i),
    (hrep f hf).trans hfL,hz,hz1,by rw [hav]; ring,hσ,hb,?_,?_⟩
  · filter_upwards [lo,hi] with x hx hy
    unfold h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine (Measure.withDensity_rnDeriv_eq σ μ hac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top σ μ] with x hx
    rw [hav,show 1 + (2*z^2 - 1 - h x)/2 = p x by unfold h; ring]
    exact (ENNReal.ofReal_toReal hx.ne).symm
  · intro g hg
    rw [hrep _ hg,he _ hg]

theorem norming_function (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ᵐ x ∂μ, |h x| ≤ 1) ∧
      (∀ i, (∫ x, h x * u i x ∂μ) = 0) ∧ (∫ x, h x * f x ∂μ) = distance μ u f := by
  obtain ⟨h,_,_,hm,hb,hc,he,_⟩ := norming_law hu hf
  exact ⟨h,hm,hb,hc,he⟩

omit [IsProbabilityMeasure μ] in
/-- Saturation fixes the sign wherever f is nonzero. -/
theorem norming_sign {h : X → ℝ} (hf : Integrable f μ) (hm : Measurable h)
    (hb : ∀ᵐ x ∂μ, |h x| ≤ 1) (he : (∫ x, h x * f x ∂μ) = ∫ x, |f x| ∂μ) :
    ∀ᵐ x ∂μ, (f x < 0 → h x = -1) ∧ (0 < f x → h x = 1) := by
  have hi := hf.bdd_mul hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1)
  have h0 : (0 : X → ℝ) ≤ᵐ[μ] (fun x => |f x| - h x * f x) := by
    filter_upwards [hb] with x hx
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 (hf.abs.sub hi)).mp
    (by rw [integral_sub hf.abs hi,he,sub_self])
  filter_upwards [hz] with x hx
  have hx' : h x * f x = |f x| := (sub_eq_zero.mp hx).symm
  constructor
  · intro hneg
    rw [abs_of_neg hneg] at hx'
    exact mul_right_cancel₀ hneg.ne (by simpa using hx')
  · intro hpos
    rw [abs_of_pos hpos] at hx'
    exact mul_right_cancel₀ hpos.ne' (by simpa using hx')

end ConvexMix.Price

namespace ConvexMix.Body
open Price
variable {d n : ℕ} {K : Body d} {f : K.K → ℝ}

/-- The centered density and both exact tilted moments used in the
separation argument, including the saturated negative part. -/
theorem tilted_price_exact (hf : K.NormalizedPrice n f) :
    ∃ (h : K.K → ℝ) (u : ℝ) (σ : Measure K.K), Measurable h ∧
      (∀ᵐ x ∂K.uniform, |h x| ≤ 1) ∧ (∀ i, (∫ x, h x * K.coords i x ∂K.uniform) = 0) ∧
      (∫ x, h x * f x ∂K.uniform) = 1 ∧
      (∀ᵐ x ∂K.uniform, (f x < 0 → h x = -1) ∧ (0 < f x → h x = 1)) ∧
      0 ≤ u ∧ u ≤ 1 ∧ u^2 = (1 + (∫ x, h x ∂K.uniform))/2 ∧
      σ = K.uniform.withDensity
        (fun x => ENNReal.ofReal (1 + ((∫ y, h y ∂K.uniform) - h x)/2)) ∧
      K.TiltedPrice f u σ ∧ (∫ x, max (-f x) 0 ∂σ) = (1+u^2)/2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨hc,h0,h1,hd,_⟩ := hf
  have hi : Integrable f K.uniform :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv (i) : Integrable (K.coords i) K.uniform := (K.reg i).2 _ K.prob
  obtain ⟨h,u,σ,hm,hb,hc0,hf1,hu,hu1,he,hp,hband,hσ,hl⟩ := norming_law hv hi
  rw [hd] at hf1
  have hsgn := norming_sign hi hm hb (hf1.trans h1.symm)
  have hn : Integrable (fun x => max (-f x) 0) K.uniform := hi.neg.sup (integrable_const _)
  have hneg : (∫ x, h x * max (-f x) 0 ∂K.uniform) = -(1/2) := by
    rw [← negative_half hi h0 h1,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hsgn] with x hx
    by_cases hx0 : f x < 0
    · rw [hx.1 hx0,neg_one_mul]
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt hx0)),mul_zero,neg_zero]
  have heq : (∫ x, max (-f x) 0 ∂σ) = (1+u^2)/2 := by
    rw [hl _ hn,negative_half hi h0 h1,hneg]
    ring
  refine ⟨h,u,σ,hm,hb,hc0,hf1,hsgn,hu,hu1,he,hσ,⟨hp,?_,hband,?_,heq.le⟩,heq⟩
  · intro i
    rw [hl _ (hv i),K.center i,hc0 i]
    ring
  · rw [hl _ hi,h0,hf1]
    ring

end ConvexMix.Body

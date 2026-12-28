import Poincare

/-!
# Quadratic control of a change of measure

The two versions below give the same continuous-test estimate. The second
works directly with the ordered measures, without choosing a density.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A bound on the squared difference of expectations by the uncentred
second moment of each continuous test function. -/
def Contrast (μ ν : Measure X) (G : ℝ) : Prop :=
  ∀ f : X → ℝ, Continuous f →
    ((∫ x, f x ∂ν) - (∫ x, f x ∂μ))^2 ≤ G * ∫ x, (f x)^2 ∂μ

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
private theorem density_cs {g f : X → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, g x * f x ∂μ)^2 ≤ (∫ x, g x^2 ∂μ) * ∫ x, f x^2 ∂μ := by
  have hm : Integrable (fun x => g x * f x) μ := hg.integrable_mul hf
  have h := discrim_le_zero (a := ∫ x, g x^2 ∂μ) (b := -2 * ∫ x, g x * f x ∂μ)
      (c := ∫ x, f x^2 ∂μ) (by
    intro t
    have hp : 0 ≤ ∫ x, ((t*t) * g x^2 + (-2*t) * (g x*f x) + f x^2) ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ (t*t) * g x^2 + (-2*t) * (g x*f x) + f x^2
      linarith only [sq_nonneg (t*g x - f x)]
    have h1 := hg.integrable_sq.const_mul (t*t)
    have h2 := hm.const_mul (-2*t)
    rw [integral_add (f := fun x => (t*t)*g x^2 + (-2*t)*(g x*f x))
      (h1.add h2) hf.integrable_sq, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hp
    linarith only [hp])
  unfold discrim at h
  linarith only [h]

omit [IsProbabilityMeasure ν] in
/-- The squared L² norm of a density increment controls the contrast.
The Radon--Nikodym increment need only be measurable almost everywhere. -/
theorem contrast_of_density {g : X → ℝ} {z : ℝ} (hg : MemLp g 2 μ)
    (_hz : 0 ≤ z) (hz' : z ≤ 1) (hl : ∀ᵐ x ∂μ, -z ≤ g x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (1 + g x))) :
    Contrast μ ν (∫ x, g x ^ 2 ∂μ) ∧ ENNReal.ofReal (1-z) • μ ≤ ν := by
  rw [hν]
  constructor
  · intro f hf
    have hfm : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm : Integrable (fun x => g x * f x) μ := hg.integrable_mul hfm
    have hi : Integrable f μ := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hmeas : AEMeasurable (fun x => ENNReal.ofReal (1 + g x)) μ :=
      (aemeasurable_const.add hg.aemeasurable).ennreal_ofReal
    have he : (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (1 + g x))) =
        (∫ x, f x ∂μ) + ∫ x, g x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_add hi hm]
      apply integral_congr_ae
      filter_upwards [hl] with x hx
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + g x), smul_eq_mul]
      ring
    rw [he,add_sub_cancel_left]
    exact density_cs hg hfm
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hl] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem test_shift {f : X → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ x, (f x - t)^2 ∂μ) = (∫ x, f x^2 ∂μ) - 2*t*(∫ x, f x ∂μ) + t^2 := by
  have h1 : Integrable (fun x => f x^2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => 2*t*f x) μ :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (x : X) : (f x - t)^2 = f x^2 - 2*t*f x + t^2 := by ring
  simp_rw [he]
  rw [integral_add (f := fun x => f x^2 - 2*t*f x) (h1.sub h2) (integrable_const _),
      integral_sub h1 h2, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Test both sides of the band on squares of shifted functions. This gives
the sharper variance bound before discarding the square of the mean. -/
private theorem band_algebra {a b m v M V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, (1-a) * (M - 2*t*m + t^2) ≤ V - 2*t*v + t^2 ∧
      V - 2*t*v + t^2 ≤ (1+b) * (M - 2*t*m + t^2)) :
    (v-m)^2 ≤ a*b*M := by
  have h1 := discrim_le_zero (a := a) (b := -2*(v-(1-a)*m)) (c := V-(1-a)*M)
    (by intro t; linarith only [(h t).1])
  have h2 := discrim_le_zero (a := b) (b := -2*((1+b)*m-v)) (c := (1+b)*M-V)
    (by intro t; linarith only [(h t).2])
  unfold discrim at h1 h2
  by_cases hs : 0 < a+b
  · apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 ha,
      mul_nonneg (mul_nonneg (mul_nonneg ha hb) hs.le) (sq_nonneg m)]
  · have he : a = 0 := by linarith
    subst a
    linarith only [h1]

/-- A sharp contrast bound from the two-sided band, including the
degenerate cases a=0 and b=0. -/
theorem contrast_of_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1)
    (h : Band μ (1-a) (1+b) ν) :
    Contrast μ ν (a*b) ∧ ENNReal.ofReal (1-a) • μ ≤ ν := by
  have hlo := sub_nonneg.mpr ha'
  have hhi : 0 ≤ 1+b := by linarith
  refine ⟨?_,(h.measures hlo hhi).1⟩
  intro f hf
  apply band_algebra (V := ∫ x, f x^2 ∂ν) ha hb
  intro t
  have hx := h.integrals hlo hhi (f := fun x => (f x - t)^2)
    (by fun_prop) (fun x => sq_nonneg _)
  rw [test_shift (μ := μ) hf t, test_shift (μ := ν) hf t] at hx
  exact hx

end ConvexMix.DensityPath


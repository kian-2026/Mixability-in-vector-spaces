import DensityPath

/-! Energy estimate along a quadratically reparametrised mixture. -/
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.DensityPath
open Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def weight (q t : ℝ) := t*(2-(1-q)*t)/(1+q)
def rate (q t : ℝ) := 2*(1-(1-q)*t)/(1+q)

theorem weight_deriv (q t : ℝ) : HasDerivAt (weight q) (rate q t) t := by
  have hd := ((hasDerivAt_id' t).mul
    (((hasDerivAt_id' t).const_mul (1-q)).const_sub 2)).div_const (1+q)
  unfold weight rate
  convert hd using 1
  ring

theorem weight_zero (q : ℝ) : weight q 0 = 0 := by simp [weight]
theorem weight_one {q : ℝ} (hq : 0 ≤ q) : weight q 1 = 1 := by
  unfold weight
  field_simp
  ring

theorem energy {P G z t q m a b : ℝ}
    (hp : 0 ≤ P) (hg : 0 ≤ G) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hq : 0 ≤ q) (hq' : q^2 = 1-z) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : a ≤ 0) (hb : b ≤ (1-z)*a)
    (hm : m^2 ≤ G*(P*(-4*a))) :
    (1-weight q t)*a + weight q t*b + rate q t*m ≤ 4*P*G/(1+q)^2 := by
  have hq1 : q ≤ 1 := by nlinarith
  have hw0 : 0 ≤ weight q t := by
    have h : 0 ≤ 2-(1-q)*t := by nlinarith [ht.1,ht.2]
    exact div_nonneg (mul_nonneg ht.1.le h) (by positivity)
  have hw1 : weight q t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+q)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (1-t)),
      mul_nonneg hq (sub_nonneg.mpr ht.2.le)]
  have he : (rate q t)^2 = 4*(1-weight q t*z)/(1+q)^2 := by
    have hzq : z = 1-q^2 := by linarith
    rw [hzq]
    unfold rate weight
    field_simp
    ring
  have hv : 0 ≤ 1-weight q t*z := by nlinarith
  let A := 4*P*G/(1+q)^2
  let R := (1-weight q t*z)*(-a)
  have hR : 0 ≤ R := mul_nonneg hv (neg_nonneg.mpr ha)
  have hh : 0 ≤ A := by unfold A; positivity
  have hb' : rate q t*m ≤ A+R := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (rate q t)^2 * (G*(P*(-4*a))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = 4*A*R := by rw [he]; unfold A R; ring
      _ ≤ _ := by nlinarith [sq_nonneg (A-R)]
  change _ ≤ A
  unfold R at hb'
  linarith only [hb',mul_le_mul_of_nonneg_left hb hw0]

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Y : X → EuclideanSpace ℝ (Fin d)} {P G z : ℝ}

private theorem intc {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean (μ : Measure X) (Y : X → E) (F : Potential d) (t : ℝ) :=
  ∫ x, F.φ t (Y x) ∂μ

def drift (μ : Measure X) (Y : X → E) (F : Potential d) (t : ℝ) :=
  ∫ x, F.dt t (Y x) ∂μ

omit [CompactSpace X] in
theorem mean_cont (μ : Measure X) [IsProbabilityMeasure μ]
    (hY : Continuous Y) (F : Potential d) :
    ContinuousOn (mean μ Y F) (Icc (0:ℝ) 1) := by
  obtain ⟨B,_,hB,_⟩ := F.bounded
  apply continuousOn_of_dominated (μ := μ) (F := fun t x => F.φ t (Y x)) (bound := fun _ => B)
    (fun t ht => ((Approx.slice_cont F ht).comp hY).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun x => hB t ht (Y x))
    (integrable_const _)
  filter_upwards with x
  exact F.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht,mem_univ _⟩)

theorem mean_deriv (μ : Measure X) [IsProbabilityMeasure μ]
    (hY : Continuous Y) (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (mean μ Y F) (drift μ Y F t) t := by
  obtain ⟨B,_,_,hB⟩ := F.bounded
  have hs := isOpen_Ioo.mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s x => F.φ s (Y x)) (F' := fun s x => F.dt s (Y x))
    (bound := fun _ => B) hs ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with r hr
    exact ((Approx.slice_cont F (Ioo_subset_Icc_self hr)).comp hY).aestronglyMeasurable
  · exact intc ((Approx.slice_cont F (Ioo_subset_Icc_self ht)).comp hY)
  · exact ((F.dt_cont t ht).comp hY).aestronglyMeasurable
  · exact Eventually.of_forall fun x r hr => (hB r hr (Y x)).1
  · exact Eventually.of_forall fun x r hr => time_at F hr (Y x)

omit [IsProbabilityMeasure μ] in
theorem drift_estimates (hY : Continuous Y)
    (hlo : ENNReal.ofReal (1-z) • μ ≤ ν) (hz1 : z ≤ 1)
    (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    drift μ Y F t ≤ 0 ∧ drift ν Y F t ≤ (1-z)*drift μ Y F t := by
  have hn (x : X) : F.dt t (Y x) ≤ 0 := by
    linarith only [slope_control F ht (Y x),sq_nonneg ‖fderiv ℝ (F.φ t) (Y x)‖]
  refine ⟨integral_nonpos hn,?_⟩
  have h := integral_mono_measure hlo
    (Eventually.of_forall fun x => neg_nonneg.mpr (hn x))
    ((intc (μ := ν) ((F.dt_cont t ht).comp hY)).neg)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hz1),smul_eq_mul,
    integral_neg,integral_neg] at h
  unfold drift
  linarith

theorem mean_square (hY : Continuous Y) (hp : 0 ≤ P) (hg : 0 ≤ G)
    (hP : Poincare μ Y P)
    (hG : ∀ f : X → ℝ, Continuous f →
      ((∫ x, f x ∂ν) - (∫ x, f x ∂μ))^2 ≤ G * ∫ x, (f x)^2 ∂μ)
    (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (mean ν Y F t-mean μ Y F t)^2 ≤ G*(P*(-4*drift μ Y F t)) := by
  obtain ⟨c,hc⟩ := hP _ (F.testφ t ht).1.locallyLipschitz
  have hφ : Continuous (fun x => F.φ t (Y x)) := ((F.testφ t ht).1.continuous.comp hY)
  have h := hG (fun x => F.φ t (Y x)-c) (hφ.sub continuous_const)
  rw [integral_sub (intc (μ := ν) hφ) (integrable_const _),
    integral_sub (intc (μ := μ) hφ) (integrable_const _),
    integral_const,integral_const,probReal_univ,probReal_univ,sub_sub_sub_cancel_right] at h
  apply h.trans
  refine mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left ?_ hp)) hg
  unfold drift
  rw [← integral_const_mul]
  exact integral_mono (intc (((F.testφ t ht).1.continuous_fderiv one_ne_zero).comp hY |>.norm.pow 2))
    ((intc ((F.dt_cont t ht).comp hY)).const_mul _) (fun x => slope_control F ht (Y x))

end ConvexMix.DensityPath

import DensityTransport
import PriceTilt

/-! Probability normalization, first moments and the single-price displacement. -/
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath
variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P u a : ℝ}

def changed (μ : Measure X) (g : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (1 + g x))

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
theorem law_band {g : X → ℝ} (hm : Measurable g) (hg : (∫ x, g x ∂μ) = 0)
    (ha : a ≤ 1) (hb : ∀ x, |g x| ≤ a) :
    IsProbabilityMeasure (changed μ g) ∧ Band μ (1-a) (1+a) (changed μ g) := by
  have hnn (x) : 0 ≤ 1+g x := by linarith [(abs_le.mp (hb x)).1]
  have hi : Integrable g μ := Integrable.of_bound hm.aestronglyMeasurable a
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hi' := (integrable_const (1:ℝ)).add hi
  have he (s : Set X) (hs : MeasurableSet s) :
      (changed μ g).real s = ∫ x in s, 1+g x ∂μ := by
    unfold changed Measure.real
    rw [withDensity_apply _ hs,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1+g x) hi'.integrableOn
          (Eventually.of_forall hnn), ENNReal.toReal_ofReal (integral_nonneg hnn)]
  constructor
  · rw [isProbabilityMeasure_iff_real,he _ MeasurableSet.univ,setIntegral_univ,
        integral_add (integrable_const _) hi,hg,integral_const,probReal_univ]
    simp
  · intro s hs
    rw [he s hs]
    have h1 := integral_mono (μ := μ.restrict s) (integrable_const (1-a))
      (g := fun x => 1+g x) hi'.integrableOn (fun x => by linarith [(abs_le.mp (hb x)).1])
    have h2 := integral_mono (μ := μ.restrict s) (f := fun x => 1+g x) hi'.integrableOn
      (integrable_const (1+a)) (fun x => by linarith [(abs_le.mp (hb x)).2])
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h1 h2
    exact ⟨h1,h2⟩

theorem changed_mean (hY : Continuous Y) (h0 : (∫ x, Y x ∂μ) = 0)
    {g : X → ℝ} (hm : Measurable g) (ha : a ≤ 1) (hb : ∀ x, |g x| ≤ a) :
    (∫ x, Y x ∂changed μ g) = ∫ x, g x • Y x ∂μ := by
  have hnn (x) : 0 ≤ 1+g x := by linarith [(abs_le.mp (hb x)).1]
  have hi := hY.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ht : MemLp g ⊤ μ := MemLp.of_bound hm.aestronglyMeasurable a
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  unfold changed
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnn _),add_smul,one_smul]
  rw [integral_add (g := fun x => g x • Y x) hi (hi.smul_of_top_right ht), h0,zero_add]

/-- Cost of the tilted price change, exactly P times the rational
function appearing in the two-row budget. -/
theorem price_coupling (hd : 2 ≤ d) (hY : Continuous Y) (inj : Function.Injective Y)
    (hp : 0 ≤ P) (hP : Poincare μ Y P) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Band μ (u^2) (1+u^2) ν) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      (∫ p, ‖Y p.1-Y p.2‖^2 ∂π) ≤ P * tilt u := by
  have ha : 0 ≤ 1-u^2 := by nlinarith
  have hb : 1-u^2 ≤ 1 := by nlinarith
  have he : 1-(1-u^2) = u^2 := by ring
  obtain ⟨hc,hlo⟩ := contrast_of_band ha (sq_nonneg u) hb (by rw [he]; exact h : Band μ _ _ ν)
  have hh := transport_upper hd hY hp (mul_nonneg ha (sq_nonneg u)) ha hb hP hc hlo
  rw [he,Real.sqrt_sq hu] at hh
  have eq : 4*P*((1-u^2)*u^2)/(1+u)^2 = P * tilt u := by
    unfold tilt
    field_simp
    ring
  rw [eq] at hh
  exact attain hY inj hh

end ConvexMix.DensityPath

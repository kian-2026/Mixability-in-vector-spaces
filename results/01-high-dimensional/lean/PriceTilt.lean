import PriceNormalize
import Explicit

/-!
# The single-site tilted price law

The signed Hahn--Banach witness acts on L¹ directly. If m is its value
on the constant one and u²=(1+m)/2, the functional
g ↦ (1/2+u²) ∫g dμ - L(g)/2 yields the probability used in the
four-row argument, with density in [u²,1+u²].
-/
open MeasureTheory Filter Set Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem explicit_tilt (L : (X →₁[μ] ℝ) →L[ℝ] ℝ) (hl : ∀ g, ‖L g‖ ≤ ‖g‖) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∃ σ : Measure X, IsProbabilityMeasure σ ∧
      Band μ (u^2) (1+u^2) σ ∧
      ∀ g : X → ℝ, ∀ hg : Integrable g μ,
        (∫ x, g x ∂σ) = (1/2+u^2) * (∫ x, g x ∂μ) - L (hg.toL1 g) / 2 := by
  let m := L (ind μ MeasurableSet.univ)
  have hm : |m| ≤ 1 := by
    simpa only [Real.norm_eq_abs,norm_ind,probReal_univ] using hl (ind μ MeasurableSet.univ)
  let u := Real.sqrt ((1+m)/2)
  have he : u^2 = (1+m)/2 := Real.sq_sqrt (by linarith [(abs_le.mp hm).1])
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : u ≤ 1 := by nlinarith [(abs_le.mp hm).2]
  have hd : μ ≤ ENNReal.ofReal 1 • μ := by simp
  let A := expectation hd zero_le_one
  let T := (1/2+u^2) • A - (1/2:ℝ) • L
  have hT (s) (hs : MeasurableSet s) :
      T (ind μ hs) = (1/2+u^2) * μ.real s - L (ind μ hs) / 2 := by
    change (1/2+u^2) * expectation hd zero_le_one (ind μ hs) - (1/2) * L (ind μ hs) = _
    rw [expectation_ind hd zero_le_one]
    ring
  have hb (s) (hs : MeasurableSet s) :
      u^2 * μ.real s ≤ T (ind μ hs) ∧ T (ind μ hs) ≤ (1+u^2) * μ.real s := by
    have h := hl (ind μ hs)
    rw [Real.norm_eq_abs,norm_ind] at h
    rw [hT s hs]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  obtain ⟨σ,hs,hσ⟩ := measure_of_positive T (fun s hs =>
    (mul_nonneg (sq_nonneg _) measureReal_nonneg).trans (hb s hs).1)
  have hp : IsProbabilityMeasure σ := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [← Measure.real_def,hσ univ MeasurableSet.univ,hT,probReal_univ,he]
    unfold m
    ring
  have hband : Band μ (u^2) (1+u^2) σ := fun s hs => by rw [hσ s hs];exact hb s hs
  refine ⟨u,hu,hu',σ,hp,hband,?_⟩
  intro g hg
  have hn : 0 ≤ 1+u^2 := by positivity
  rw [← expectation_eval (upper hband hn) hn hg,expectation_eq T (upper hband hn) hn hσ]
  change (1/2+u^2) * expectation hd zero_le_one (hg.toL1 g) - (1/2) * L (hg.toL1 g) = _
  rw [expectation_eval hd zero_le_one]
  ring

omit [IsProbabilityMeasure μ] in
theorem negative_half {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : (∫ x, f x ∂μ) = 0) (hf1 : (∫ x, |f x| ∂μ) = 1) :
    (∫ x, max (-f x) 0 ∂μ) = 1/2 := by
  have he (x : X) : max (-f x) 0 = (|f x| - f x) / 2 := by
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_right (by linarith),abs_of_nonneg hx]
      ring
    · rw [max_eq_left (by linarith),abs_of_nonpos hx]
      ring
  simp_rw [he]
  rw [integral_div,integral_sub hf.abs hf,hf0,hf1,sub_zero]

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {K : Body d} {f : K.K → ℝ}

/-- Exact input law for the tilted slots, including the price paid on
failure and the density band needed for the transport bound. -/
def TiltedPrice (K : Body d) (f : K.K → ℝ) (u : ℝ) (σ : Measure K.K) : Prop :=
  IsProbabilityMeasure σ ∧ Centered K.coords σ ∧ Band K.uniform (u^2) (1+u^2) σ ∧
    (∫ x, f x ∂σ) = -1/2 ∧ (∫ x, max (-f x) 0 ∂σ) ≤ (1+u^2)/2

theorem tilted_price (h : K.NormalizedPrice n f) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∃ σ : Measure K.K, K.TiltedPrice f u σ := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨hc,h0,h1,hd,_⟩ := h
  have hf : Integrable f K.uniform :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (j) : Integrable (K.coords j) K.uniform := (K.reg j).2 _ K.prob
  obtain ⟨L,hl,hz,hfL⟩ := norming hu hf
  obtain ⟨u,hu0,hu1,σ,hp,hb,he⟩ := explicit_tilt L hl
  refine ⟨u,hu0,hu1,σ,hp,?_,hb,?_,?_⟩
  · intro j
    rw [he _ (hu j),K.center j,hz j]
    ring
  · rw [he _ hf,h0,hfL,hd]
    ring
  · have hni : Integrable (fun x => max (-f x) 0) K.uniform :=
      hf.neg.sup (integrable_const _)
    have hnn : 0 ≤ 1+u^2 := by positivity
    apply (integral_mono_measure (upper hb hnn)
      (Eventually.of_forall fun x => le_max_right (-f x) 0)
      (hni.smul_measure ENNReal.ofReal_ne_top)).trans
    rw [integral_smul_measure, ENNReal.toReal_ofReal hnn, smul_eq_mul,negative_half hf h0 h1]
    exact le_of_eq (by ring)

end ConvexMix.Body

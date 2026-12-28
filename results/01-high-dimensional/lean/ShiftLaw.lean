import DensityLaw
import GSVector
import TiltDefs

/-! From directional scores to exact prescribed-mean couplings. -/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath
variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P α κ z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The new law is constructed from g. Neither its normalization nor an
optimal-transport existence statement has to be assumed. -/
theorem lemma6_cost (hd : 2 ≤ d) (hY : Continuous Y) (inj : Function.Injective Y)
    (hp : 0 ≤ P) (hP : Poincare μ Y P) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hg0 : (∫ x, g x ∂μ) = 0) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ᵐ x ∂μ, -z ≤ g x) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.fst = μ ∧
      π.snd = μ.withDensity (fun x => ENNReal.ofReal (1 + g x)) ∧
      (∫ p, ‖Y p.1 - Y p.2‖^2 ∂π) ≤ 4*P*(∫ x, g x ^ 2 ∂μ)/(1+Real.sqrt (1-z))^2 := by
  have hn : 0 ≤ᵐ[μ] fun x => 1+g x := by
    filter_upwards [hl] with x hx
    change 0 ≤ 1+g x
    linarith
  have hi := hg.integrable (by norm_num)
  have : IsProbabilityMeasure (changed μ g) := by
    constructor
    unfold changed
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1+g x) ((integrable_const (1:ℝ)).add hi) hn,
      integral_add (integrable_const _) hi, hg0,integral_const,probReal_univ]
    simp
  exact density_coupling (ν := changed μ g) hd hY inj hp hP hg hz hz1 hl rfl

def stepCost (P κ z : ℝ) := 4*P*κ^2/(1+Real.sqrt (1-z))^2

theorem step_law (hd : 2 ≤ d) (hY : Continuous Y) (inj : Function.Injective Y)
    (hp : 0 ≤ P) (hP : Poincare μ Y P) (h0 : (∫ x, Y x ∂μ) = 0)
    (ha : 0 ≤ α) (hz1 : z ≤ 1) {w : E} (hw : α*‖w‖ ≤ z)
    {g : X → ℝ} (hm : Measurable g) (hg : (∫ x, g x ∂μ) = 0)
    (hb : ∀ x, |g x| ≤ α*‖w‖) (h2 : (∫ x, g x ^ 2 ∂μ) ≤ (κ*‖w‖)^2)
    (hv : (∫ x, g x • Y x ∂μ) = w) :
    ∃ π, TiltFeasible μ Y α κ (stepCost P κ z) w π := by
  have hz := (mul_nonneg ha (norm_nonneg w)).trans hw
  have hl : ∀ᵐ x ∂μ, -z ≤ g x := Eventually.of_forall fun x => (abs_le.mp ((hb x).trans hw)).1
  have hi : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable (α*‖w‖)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  obtain ⟨π,hπ,h1,hs,hc⟩ := lemma6_cost hd hY inj hp hP hi hg hz hz1 hl
  refine ⟨π,hπ,h1,?_,?_,?_,?_⟩
  · rw [hs]
    exact (law_band hm hg (hw.trans hz1) hb).2
  · have ht := (contrast_of_density hi hz hz1 hl hs).1
    exact fun f cf => (ht f cf).trans
      (mul_le_mul_of_nonneg_right h2 (integral_nonneg fun _ => sq_nonneg _))
  · rw [hs]
    exact (changed_mean hY h0 hm (hw.trans hz1) hb).trans hv
  · exact hc.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*P))
      (sq_nonneg (1+Real.sqrt (1-z)))).trans_eq (by unfold stepCost; ring))
end ConvexMix.DensityPath

namespace ConvexMix.Body
open DensityPath
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {P α κ z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem white_center_vector : (∫ x, K.white L x ∂K.uniform) = 0 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hi := hc.integrable_of_hasCompactSupport (μ := K.uniform) (HasCompactSupport.of_compactSpace _)
  have h := K.white_mean L (∫ x, K.white L x ∂K.uniform)
  conv at h => lhs; arg 2; ext x; rw [real_inner_comm]
  rw [integral_inner hi,inner_self_eq_zero] at h
  exact h

theorem white_step (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hpair : α = 1.482 ∧ κ = 1.482 ∨ α = 6.3 ∧ κ = 1.04)
    (hz1 : z ≤ 1) (w : E) (hw : α*‖w‖ ≤ z) :
    ∃ π, TiltFeasible K.uniform (K.white L) α κ (stepCost P κ z) w π := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hinj : Function.Injective (K.white L) :=
    fun _ _ h => Subtype.ext (sub_left_inj.mp (L.injective h))
  have ha : 0 ≤ α := by rcases hpair with h|h <;> linarith [h.1]
  obtain ⟨g,hm,hg,hb,h2,hv⟩ := K.score_shift L hi hpair w
  exact step_law hd hc hinj hp hP (K.white_center_vector L) ha hz1 hw hm hg hb h2 hv

end ConvexMix.Body

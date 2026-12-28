import Complete
import Simplex

/-!
# Intermediate reduction used in round 19

TheoremOne now discharges GaussianEstimate and derives the functional
inequality from compact boundary growth. Both intermediate inputs are analytic. Neither mentions
mixing, tree sampling, marginal repair or a critical number of points.
The transport assumption bounds an infimum. Near minimizers suffice.
-/
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Squared Euclidean transport cost, with the infimum taken in the
extended reals, so an empty family of finite costs has value +∞. -/
def transportSq (μ ν : Measure E) : EReal :=
  ⨅ π : Measure (E × E), ⨅ _ : IsProbabilityMeasure π ∧
    π.fst = μ ∧ π.snd = ν ∧ Integrable (fun z => ‖z.1-z.2‖^2) π,
    ((∫ z, ‖z.1-z.2‖^2 ∂π) : ℝ)

/-- Compactly supported case of the normalized quadratic transport estimate. -/
def GaussianEstimate : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ → μ ≪ volume → (∃ S, IsCompact S ∧ μ Sᶜ = 0) →
    Geometry.Iso μ id → ∀ C : ℝ, 0 ≤ C → Poincare μ id C → ∀ h : ℕ, 1 ≤ h →
    transportSq ((Measure.pi (fun _ : Fin h => μ)).map normalizedSum)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ (↑((d:ℝ)*(C-1)/h) : EReal)

/-- Functional form of the logarithmic isoperimetric estimate. -/
def IsoperimetricEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
    Geometry.Iso K.uniform (K.white L) →
      Shift.CheegerFull K.uniform (K.white L) (c * Real.sqrt (Real.log d))

theorem near_optimal (hg : GaussianEstimate) (hd : 2 ≤ d) : CFP d := by
  intro μ hμ hac hcomp hi C hC hp h hh
  have hl := hg d hd μ hμ hac hcomp hi C hC hp h hh
  have hs : (↑((d:ℝ)*(C-1)/h) : EReal) < ↑((d:ℝ)*C/h) :=
    EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (by positivity))
  have hu := lt_of_le_of_lt hl hs
  unfold transportSq at hu
  obtain ⟨π,hπ⟩ := iInf_lt_iff.mp hu
  obtain ⟨⟨hprob,h1,h2,hint⟩,hcost⟩ := iInf_lt_iff.mp hπ
  exact ⟨π,hprob,h1,h2,hint,(EReal.coe_lt_coe_iff.mp hcost).le⟩

theorem analysis_of_estimates (hi : IsoperimetricEstimate) (hg : GaussianEstimate) :
    ∃ H : ℝ, 0 ≤ H ∧ Body.AnalysisInput H := by
  obtain ⟨c,hc,h⟩ := hi
  refine ⟨4*c^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with d hd
  have h1 : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have h2 := Real.log_pos h1
  refine ⟨near_optimal hg hd,fun K L hL => ⟨_,by positivity,?_,h d hd K L hL⟩⟩
  rw [mul_pow,Real.sq_sqrt h2.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity)

namespace Body

theorem prescribed_threshold (hi : IsoperimetricEstimate) (hg : GaussianEstimate)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν := by
  obtain ⟨H,hH,hx⟩ := analysis_of_estimates hi hg
  exact prescribed_of_analysis ha ha' hb hH hx

/-- In every sufficiently large dimension, a positive count works on
every convex body if and only if it is at least d+1. Only the sufficient
direction needs the two analytic bounds. -/
theorem sharp_threshold (hi : IsoperimetricEstimate) (hg : GaussianEstimate) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, 0 < n →
      ((∀ K : Body d, K.Balanced n K.uniform) ↔ d+1 ≤ n) := by
  obtain ⟨H,hH,hx⟩ := analysis_of_estimates hi hg
  obtain ⟨D,hd⟩ := wang_of_analysis hH hx
  exact ⟨D,fun d he n hn => ⟨universal_count_lower hn,fun h K => hd d he K n h⟩⟩
end Body
end ConvexMix

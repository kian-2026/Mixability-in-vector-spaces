import SimplexFull
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous

/-!
# Convex losses of the aggregate and exact balancing

For any dependence structure with given common marginal on a compact body,
Jensen bounds the expected loss of the sum. Equality for all convex losses
is equivalent to equality for the squared Euclidean loss alone.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body
variable {d n : ℕ} {K : Body d} {ν : Measure K.K} [IsProbabilityMeasure ν]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → K.K}
local notation "V" => (Fin d → ℝ)

/-- The Euclidean squared norm written in ambient coordinates. -/
def quadraticLoss (x : V) : ℝ := ∑ j, (x j)^2

theorem strictConvex_quadraticLoss :
    StrictConvexOn ℝ (univ : Set V) quadraticLoss := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hgap (i : Fin d) :
      (a*x i + b*y i)^2 = a*(x i)^2 + b*(y i)^2 - a*b*(x i-y i)^2 := by
    rw [show b = 1 - a by linarith]
    ring
  simp only [quadraticLoss,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hne : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  obtain ⟨j,hj⟩ := hne
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
  · rw [hgap]
    exact sub_le_self _ (by positivity)
  · rw [hgap]
    exact sub_lt_self _ (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)))

def aggregate (X : Fin n → Ω → K.K) (ω : Ω) : V := ∑ i, (X i ω).val

variable (hX : ∀ i, MeasurePreserving (X i) P ν)

include hX

omit [IsProbabilityMeasure P] in
theorem aggregate_moment :
    Integrable (aggregate X) P ∧ (∫ ω, aggregate X ω ∂P) = (n : ℝ) • K.lawMean ν := by
  have hi : Integrable (fun x : K.K => x.val) ν :=
    integrable_pi_iff.mpr (fun j => K.integ j ν)
  have hj (i : Fin n) : Integrable (fun ω => (X i ω).val) P :=
    (hX i).integrable_comp_of_integrable hi
  have hm (i : Fin n) : (∫ ω, (X i ω).val ∂P) = K.lawMean ν := by
    unfold lawMean
    rw [← (hX i).map_eq,integral_map (hX i).measurable.aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  unfold aggregate
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

omit [IsProbabilityMeasure ν] in
theorem aggregate_integrable {Φ : V → ℝ} (hc : Continuous Φ) :
    Integrable (Φ ∘ aggregate X) P := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let Y := fun ω => fun i => X i ω
  let F := fun x : Fin n → K.K => Φ (∑ i, (x i).val)
  have hm : Measurable Y := Measurable.of_eval fun i => (hX i).measurable
  have hf : Continuous F := hc.comp (continuous_finsetSum _
    fun i _ => continuous_subtype_val.comp (continuous_apply i))
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable F (P.map Y) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.comp_measurable hm

theorem aggregate_jensen {Φ : V → ℝ} (hΦ : ConvexOn ℝ univ Φ) :
    Φ ((n : ℝ) • K.lawMean ν) ≤ ∫ ω, Φ (aggregate X ω) ∂P := by
  obtain ⟨hi,he⟩ := aggregate_moment hX
  have hc := hΦ.continuousOn isOpen_univ
  rw [← he]
  exact hΦ.map_integral_le hc isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    hi (aggregate_integrable hX (continuousOn_univ.mp hc))

theorem aggregate_strict_iff {Φ : V → ℝ} (hΦ : StrictConvexOn ℝ univ Φ) :
    (∫ ω, Φ (aggregate X ω) ∂P) = Φ ((n : ℝ) • K.lawMean ν) ↔
      ∀ᵐ ω ∂P, aggregate X ω = (n : ℝ) • K.lawMean ν := by
  constructor
  · intro heq
    obtain ⟨hi,he⟩ := aggregate_moment hX
    have hc := hΦ.convexOn.continuousOn isOpen_univ
    have h := hΦ.ae_eq_const_or_map_average_lt hc isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hi (aggregate_integrable hX (continuousOn_univ.mp hc))
    rw [average_eq_integral,average_eq_integral,he,heq] at h
    exact h.resolve_right (lt_irrefl _)
  · intro hs
    rw [integral_congr_ae (show (fun ω => Φ (aggregate X ω)) =ᵐ[P]
      fun _ => Φ ((n : ℝ) • K.lawMean ν) from hs.mono fun _ h => congrArg Φ h),
      integral_const,probReal_univ,one_smul]

theorem aggregate_quadratic_iff :
    (∫ ω, quadraticLoss (aggregate X ω) ∂P) = quadraticLoss ((n : ℝ) • K.lawMean ν) ↔
      ∀ᵐ ω ∂P, (∑ i, (X i ω).val) = (n : ℝ) • K.lawMean ν :=
  aggregate_strict_iff hX strictConvex_quadraticLoss

theorem aggregate_all_iff :
    (∀ Φ : V → ℝ, ConvexOn ℝ univ Φ →
        (∫ ω, Φ (aggregate X ω) ∂P) = Φ ((n : ℝ) • K.lawMean ν)) ↔
      ∀ᵐ ω ∂P, (∑ i, (X i ω).val) = (n : ℝ) • K.lawMean ν := by
  constructor
  · intro h
    exact (aggregate_quadratic_iff hX).mp (h _ strictConvex_quadraticLoss.convexOn)
  · intro hs Φ _
    rw [integral_congr_ae (show (fun ω => Φ (aggregate X ω)) =ᵐ[P]
      fun _ => Φ ((n : ℝ) • K.lawMean ν) from hs.mono fun _ h => congrArg Φ h),
      integral_const,probReal_univ,one_smul]

end ConvexMix.Body

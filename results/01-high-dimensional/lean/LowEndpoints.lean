import Cylinder
import Simplex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The one-dimensional endpoint and finite-dimensional reduction
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

variable {d D n : ℕ}

/-- Reflection preserves the normalized volume on any body invariant under it. -/
theorem balanced_two_of_reflection (K : Body d) (s : Fin d → ℝ)
    (hs : ∀ x ∈ K.K, s - x ∈ K.K) : K.Balanced 2 K.uniform := by
  let f : (Fin d → ℝ) → Fin d → ℝ := fun x => s - x
  have hmp : MeasurePreserving f volume volume := Measure.measurePreserving_sub_left volume s
  have hpre : f ⁻¹' K.K = K.K := by
    ext x
    exact ⟨fun h => by simpa [f] using hs (f x) h, hs x⟩
  let r : K.K → K.K := fun x => ⟨f x.val,hs _ x.property⟩
  have hr : Measurable r :=
    (hmp.measurable.comp measurable_subtype_coe).subtype_mk
  have huv : K.uniform.map r = K.uniform := by
    apply (MeasurableEmbedding.subtype_coe K.compact.measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe hr,
      show Subtype.val ∘ r = f ∘ Subtype.val from rfl,
      ← Measure.map_map hmp.measurable measurable_subtype_coe,
      K.uniform_map_val, Measure.map_smul _ hmp.measurable.aemeasurable]
    have he := Measure.restrict_map (μ := volume) hmp.measurable K.compact.measurableSet
    rw [hmp.map_eq, hpre] at he
    rw [← he]
  have hs' : s = (2:ℝ) • K.centroid := by
    funext j
    have hm : Measurable (fun x : K.K => x.val j) :=
      (measurable_pi_apply j).comp measurable_subtype_coe
    have he := integral_map (μ := K.uniform) hr.aemeasurable hm.aestronglyMeasurable
    rw [huv] at he
    change (∫ x : K.K, x.val j ∂K.uniform) =
      ∫ x : K.K, s j - x.val j ∂K.uniform at he
    rw [integral_sub (integrable_const _) (K.integ j K.uniform),
      integral_const, probReal_univ, one_smul] at he
    rw [Pi.smul_apply, smul_eq_mul, centroid]
    linarith
  refine ⟨K.K, inferInstance, K.uniform, ![id,r], K.prob, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨measurable_id,Measure.map_id⟩
    · exact ⟨hr,huv⟩
  · intro x
    rw [Fin.sum_univ_two]
    change x.val + (s - x.val) = ((2:ℕ):ℝ) • K.centroid
    rw [add_sub_cancel, Nat.cast_ofNat, hs']

/-- In one dimension compactness gives extrema, and convexity fills their interval. -/
theorem critical_one (K : Body 1) : K.Balanced 2 K.uniform := by
  have hne : K.K.Nonempty := by
    by_contra h
    have hvol := K.pos
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hvol
    exact lt_irrefl _ hvol
  obtain ⟨u,hu,hlo⟩ := K.compact.exists_isMinOn hne (continuous_apply 0).continuousOn
  obtain ⟨v,hv,hhi⟩ := K.compact.exists_isMaxOn hne (continuous_apply 0).continuousOn
  apply K.balanced_two_of_reflection (u+v)
  intro x hx
  have h₁ : u 0 ≤ x 0 := hlo hx
  have h₂ : x 0 ≤ v 0 := hhi hx
  let π : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hπ : π (u+v-x) ∈ Icc (π u) (π v) := by
    change u 0 ≤ u 0 + v 0 - x 0 ∧ u 0 + v 0 - x 0 ≤ v 0
    constructor <;> linarith
  obtain ⟨y,hy,he⟩ := (K.convex.linear_image π).ordConnected.out
    (mem_image_of_mem π hu) (mem_image_of_mem π hv) hπ
  have hxy : y = u+v-x := funext (Fin.forall_fin_one.mpr he)
  exact hxy ▸ hy

/-- Once the high-dimensional theorem holds at threshold D, only the
critical counts in dimensions 2 through D−1 remain for the uniform problem. -/
theorem finite_endpoint_reduction
    (hD : ∀ d ≥ D, ∀ K : Body d, K.Balanced (d+1) K.uniform) :
    (∀ d ≥ 2, d < D → ∀ K : Body d, K.Balanced (d+1) K.uniform) ↔
    (∀ d ≥ 1, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform) := by
  rw [← wang_critical_iff]
  constructor
  · intro h d hd
    by_cases h1 : d = 1
    · subst d
      exact critical_one
    by_cases h2 : d < D
    · exact h d (by omega) h2
    exact hD d (by omega)
  · exact fun h d hd _ => h d (by omega)

/-- The positive thresholds above which every count works on every body. -/
def countThresholds (d : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∀ n ≥ m, ∀ K : Body d, K.Balanced n K.uniform}

/-- The number N(d) in the introduction. The theorem below ensures that the
infimum is attained, and not the default value for an empty set. -/
def mixabilityThreshold (d : ℕ) : ℕ := sInf (countThresholds d)

theorem threshold_isLeast_of_endpoints
    (hD : ∀ e ≥ D, ∀ K : Body e, K.Balanced (e+1) K.uniform) (d : ℕ) :
    IsLeast (countThresholds d) (mixabilityThreshold d) := by
  have hm : max (d+1) (D+1) ∈ countThresholds d :=
    ⟨by omega, fun _ hn => lower_dimensional_counts hD hn⟩
  exact ⟨Nat.sInf_mem ⟨_,hm⟩, fun _ hk => Nat.sInf_le hk⟩

theorem threshold_bounds_of_endpoints
    (hD : ∀ e ≥ D, ∀ K : Body e, K.Balanced (e+1) K.uniform) (d : ℕ) :
    d+1 ≤ mixabilityThreshold d ∧ mixabilityThreshold d ≤ max (d+1) (D+1) := by
  have hm := threshold_isLeast_of_endpoints hD d
  exact ⟨universal_count_lower hm.1.1 (hm.1.2 _ le_rfl),
    hm.2 (show max (d+1) (D+1) ∈ countThresholds d from
      ⟨by omega,fun _ hn => lower_dimensional_counts hD hn⟩)⟩

theorem threshold_eq_of_endpoints
    (hD : ∀ e ≥ D, ∀ K : Body e, K.Balanced (e+1) K.uniform) (hd : D ≤ d) :
    mixabilityThreshold d = d+1 := by
  have h := threshold_bounds_of_endpoints hD d
  omega

end ConvexMix.Body

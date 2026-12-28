import ProjectionBound
import AmbientBalanced

/-! A version in the ambient space, with the order on measures and
a vector-valued first moment as in the statement of Theorem 1. -/
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ} (K : Body d) {a b : ℝ}
local notation "V" => (Fin d → ℝ)

def ambientUniform : Measure V :=
  (volume K.K)⁻¹ • volume.restrict K.K

theorem ambient_map : K.uniform.map Subtype.val = K.ambientUniform :=
  K.uniform_map_val

instance : IsProbabilityMeasure K.ambientUniform := by
  rw [← K.ambient_map]
  constructor
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]

theorem prescribed_on_body (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hl : ENNReal.ofReal a • K.ambientUniform ≤ ν)
    (hu : ν ≤ ENNReal.ofReal b • K.ambientUniform)
    (hm : (∫ x, x ∂ν) = K.centroid) :
    ∃ t : Measure K.K, IsProbabilityMeasure t ∧ t.map Subtype.val = ν ∧
      Centered K.coords t ∧ Band K.uniform a b t := by
  have he := MeasurableEmbedding.subtype_coe K.compact.measurableSet
  have hs : ∀ᵐ x ∂ν, x ∈ K.K := by
    rw [ae_iff]
    refine le_antisymm ((hu _).trans ?_) bot_le
    rw [Measure.smul_apply, ← K.ambient_map, he.map_apply]
    simp
  let t := ν.comap (Subtype.val : K.K → V)
  have ht : t.map Subtype.val = ν := by
    unfold t
    rw [he.map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem hs]
  have hp : IsProbabilityMeasure t := by
    constructor
    have h := congrArg (fun μ : Measure V => μ univ) ht
    simpa [he.map_apply] using h
  refine ⟨t,hp,ht,?_,?_⟩
  · rw [← ht, integral_map he.measurable.aemeasurable (show AEStronglyMeasurable (fun x : V => x) _ from measurable_id.aestronglyMeasurable)] at hm
    intro i
    have hi := congrFun hm i
    rw [eval_integral (f := fun x : K.K => x.val) (fun j => K.integ j t)] at hi
    unfold coords
    rw [integral_sub (K.integ i t) (integrable_const _), integral_const, hi]
    simp
  · intro s _
    have h₁ := hl (Subtype.val '' s)
    have h₂ := hu (Subtype.val '' s)
    rw [← ht, ← K.ambient_map, Measure.smul_apply, smul_eq_mul, he.map_apply,
      he.map_apply, Set.preimage_image_eq _ Subtype.val_injective] at h₁ h₂
    constructor
    · have hz := ENNReal.toReal_mono (measure_ne_top _ _) h₁
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at hz
    · have hz := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h₂
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hz

/-- The threshold works simultaneously for every admissible probability
on the whole vector space, even if presented without a density function. -/
theorem theorem1_ambient (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure (Fin d → ℝ),
      IsProbabilityMeasure ν → ENNReal.ofReal a • K.ambientUniform ≤ ν →
      ν ≤ ENNReal.ofReal b • K.ambientUniform → (∫ x, x ∂ν) = K.centroid →
      ∀ n ≥ d+1,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
        IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧ P.map (X i) = ν) ∧
        ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid := by
  obtain ⟨D,hD⟩ := theorem1_verified ha ha' hb
  refine ⟨D,?_⟩
  intro d hd K ν hν hl hu hm n hn
  obtain ⟨t,hp,ht,hc,hb'⟩ := K.prescribed_on_body ha.le (by linarith) ν hl hu hm
  obtain ⟨Ω,mΩ,P,Y,hP,hY,hs⟩ := hD d hd K t hp hc hb' n hn
  refine ⟨Ω,mΩ,P,fun i => Subtype.val ∘ Y i,hP,?_,hs⟩
  intro i
  obtain ⟨h,e⟩ := hY i
  refine ⟨measurable_subtype_coe.comp h,fun ω => (Y i ω).property,?_⟩
  rw [← Measure.map_map measurable_subtype_coe h,e,ht]

end ConvexMix.Body

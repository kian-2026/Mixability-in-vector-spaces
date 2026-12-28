import Bodies

/-!
# Ambient formulation of exact volume marginals

The random vectors may be viewed in the full coordinate space. Their
marginals there are normalized Lebesgue measure restricted to the original
body. Membership and the sum identity hold at every outcome.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ}

/-- Inclusion of the body sends its intrinsic law to normalized ambient volume. -/
theorem uniform_map_val (K : Body d) :
    K.uniform.map Subtype.val = (volume K.K)⁻¹ • volume.restrict K.K := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA, uniform, Measure.smul_apply,
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe, Measure.smul_apply,
    Measure.restrict_apply hA]

/-- Realize the common uniform marginal using ambient-valued random vectors. -/
theorem Balanced.uniform_realization {K : Body d} (h : K.Balanced n K.uniform) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid := by
  obtain ⟨Ω, mΩ, P, Y, hP, hY, hs⟩ := h
  refine ⟨Ω, mΩ, P, fun i => Subtype.val ∘ Y i, hP, ?_, hs⟩
  intro i
  obtain ⟨hm, he⟩ := hY i
  refine ⟨measurable_subtype_coe.comp hm, fun ω => (Y i ω).property, ?_⟩
  rw [← Measure.map_map measurable_subtype_coe hm, he, K.uniform_map_val]

end ConvexMix.Body

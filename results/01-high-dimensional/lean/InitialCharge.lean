import PrefixRow

/-!
# Initial capped charge, including zero tilted positions

Unused positions do not affect the residual. We pull its law back to the
actual prefix, using the exact product projection, and then cap the square.
The diagonal coupling gives a zero-cost choice for the untilted case.
-/

open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Schedule
variable {d n t : ℕ} (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem initial_diag (P : ℝ) :
    ∃ π : Measure (K.K × K.K), IsProbabilityMeasure π ∧ π.fst = K.uniform ∧
      π.snd = K.uniform ∧ (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0 ∧
      (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P * 0 := by
  let f (x : K.K) := (x,x)
  have hf : Measurable f := measurable_id.prodMk measurable_id
  have hy : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hv := (hy.comp (continuous_snd (X := K.K))).sub (hy.comp continuous_fst)
  refine ⟨K.uniform.map f,probability_map hf.aemeasurable,?_,?_,?_,?_⟩
  · change (K.uniform.map f).map Prod.fst = _
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · change (K.uniform.map f).map Prod.snd = _
    rw [Measure.map_map measurable_snd hf]
    exact Measure.map_id
  · rw [integral_map (f := fun z => K.white L z.2 - K.white L z.1) hf.aemeasurable hv.aestronglyMeasurable]
    simp [f]
  · rw [integral_map (f := fun z => ‖K.white L z.2 - K.white L z.1‖^2) hf.aemeasurable (hv.norm.pow 2).aestronglyMeasurable]
    simp [f]

theorem start_charge {π : Measure (K.K × K.K)} [IsProbabilityMeasure π]
    {ξ : Measure E} [IsProbabilityMeasure ξ] {P Q F : ℝ}
    (j : ℕ) (b : ℝ) (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P*Q)
    (hS : MemLp id 2 ξ) (ho : (∫ s, ‖s‖^2 ∂ξ)/4 ≤ 0.35*d)
    (hdn : d ≤ n) (ht : (t : ℝ) ≤ F*n/4) :
    (∫ p, charge b (initialResidual (K.white L) (p.1.1,p.2)) ∂Initial.Q ξ K.uniform π j t)
      ≤ variance P Q F * n / b^2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hy : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hv : Measurable (initialResidual (t:=t) (K.white L)) := by
    unfold initialResidual
    fun_prop
  have hr := Initial.residual_law ξ K.uniform π j t
  rw [← integral_map (f := fun z => charge b (initialResidual (K.white L) z)) hr.measurable.aemeasurable
    ((charge_continuous b).measurable.comp hv).aestronglyMeasurable,hr.map_eq]
  obtain ⟨hm,he⟩ := initial_bound hy hz hc hS ho hdn ht
  refine (integral_mono (Correction.charge_int hv _ b)
    (hm.norm.integrable_sq.div_const (b^2)) (fun _ => min_le_right _ _)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

end ConvexMix.Body

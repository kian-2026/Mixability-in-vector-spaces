import TheoremTwo
import KLS.OptimalConstants

/-!
# A single spectral certificate for the explicit counts

An isotropic change of coordinates preserves the Poincaré inequality.
For uniform volume the real inequality on the body is equivalent to the
extended-real KLS inequality for its image. In particular, the infimum
of the KLS constants for any one whitening is enough to check WhiteGap.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A linear change between two isotropic coordinate systems has operator
norm at most one. The argument also applies to the inverse change. -/
theorem Geometry.Iso.change_norm_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Y : X → E} (hi : Geometry.Iso μ Y) (A : E ≃L[ℝ] E)
    (hj : Geometry.Iso μ (A ∘ Y)) : ‖A.toContinuousLinearMap‖ ≤ 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map A.toContinuousLinearMap]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← hi.all_sq, ← hj.all_sq]
  simp only [ContinuousLinearMap.adjoint_inner_right, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, le_refl]

namespace Body

variable {n : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

private theorem continuous_white_map : Continuous (K.white L) :=
  L.continuous.comp (continuous_subtype_val.sub continuous_const)

/-- It suffices to prove the spectral estimate for one chosen whitening. -/
theorem whiteGap_iff_one {C : ℝ} (hC : 0 ≤ C)
    (hi : Geometry.Iso K.uniform (K.white L)) :
    K.WhiteGap C ↔ Poincare K.uniform (K.white L) C := by
  refine ⟨fun h => h L hi, ?_⟩
  intro hp T hj
  let A := L.symm.trans T
  have hA : A ∘ K.white L = K.white T := by
    ext x
    simp [A, white]
  have hn := hi.change_norm_le_one A (by rwa [hA])
  have hsq : ‖A.toContinuousLinearMap‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have h := hp.linear (K.continuous_white_map L) hC A hsq
  rwa [hA, mul_one] at h

private theorem energy_white_map {f : E → ℝ} (hf : LocallyLipschitz f) :
    KLS.energy (K.uniform.map (K.white L)) f =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ f (K.white L x)‖^2 ∂K.uniform) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc := K.continuous_white_map L
  have he (z : E) : ‖gradient f z‖ = ‖fderiv ℝ f z‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  unfold KLS.energy
  simp_rw [he]
  rw [lintegral_map (by fun_prop) hc.measurable]
  exact (ofReal_integral_eq_lintegral_ofReal (Poincare.energy hc hf)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm

/-- The minimizing-constant formulation yields the extended-real estimate
for every locally Lipschitz L² test on the pushforward measure. -/
theorem kls_of_poincare {C : ℝ≥0} (hp : Poincare K.uniform (K.white L) C) :
    C ∈ KLS.poincareConstants (K.uniform.map (K.white L)) := by
  intro f hf
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc := K.continuous_white_map L
  have hm := hc.measurable.aemeasurable (μ := K.uniform)
  have := ConvexMix.probability_map hm
  have h := ENNReal.ofReal_le_ofReal (hp.variance hc f hf.1)
  rw [ENNReal.ofReal_mul (show 0 ≤ (C : ℝ) from C.property), ENNReal.ofReal_coe_nnreal] at h
  rw [K.energy_white_map L hf.1, KLS.variance, ← ENNReal.ofReal_toReal hf.2.evariance_ne_top]
  change ENNReal.ofReal (ProbabilityTheory.variance f (K.uniform.map (K.white L))) ≤ _
  rw [ProbabilityTheory.variance_eq_integral hf.1.continuous.aemeasurable,
    integral_map hm (show AEStronglyMeasurable
      (fun z => (f z - ∫ x, f x ∂K.uniform.map (K.white L))^2) _ from
      ((hf.1.continuous.sub continuous_const).pow 2).aestronglyMeasurable),
    integral_map hm hf.1.continuous.aestronglyMeasurable]
  exact h

/-- No attainment or strict slack assumption is needed at the endpoint.
Compactness makes each test's energy finite, even when C is zero. -/
theorem whiteGap_iff_optimal_le {C : ℝ≥0}
    (hi : Geometry.Iso K.uniform (K.white L)) :
    K.WhiteGap C ↔ KLS.poincareConstant (K.uniform.map (K.white L)) ≤ (C : ℝ≥0∞) := by
  rw [K.whiteGap_iff_one L (show 0 ≤ (C : ℝ) from C.property) hi]
  refine ⟨fun hp => KLS.poincareConstant_le_of_mem (K.kls_of_poincare L hp), ?_⟩
  intro h
  apply K.poincare_of_kls L
  intro f hf
  have hne := KLS.poincareConstants_nonempty_iff.mpr (h.trans_lt ENNReal.coe_lt_top)
  have he : KLS.energy (K.uniform.map (K.white L)) f ≠ ∞ := by
    rw [K.energy_white_map L hf.1]
    exact ENNReal.ofReal_ne_top
  exact (KLS.variance_le_optimal_mul_energy_of_finite hne hf he).trans
    (mul_le_mul_left h _)

/-- The optimal constant itself is independent of the whitening. -/
theorem optimal_white_eq (T : (Fin d → ℝ) ≃L[ℝ] E)
    (hi : Geometry.Iso K.uniform (K.white L)) (hj : Geometry.Iso K.uniform (K.white T)) :
    KLS.poincareConstant (K.uniform.map (K.white L)) =
      KLS.poincareConstant (K.uniform.map (K.white T)) := by
  apply le_antisymm
  · apply KLS.le_poincareConstant_of_forall
    intro C h
    exact (K.whiteGap_iff_optimal_le L hi).mp
      ((K.whiteGap_iff_one T (show 0 ≤ (C : ℝ) from C.property) hj).mpr (K.poincare_of_kls T h))
  · apply KLS.le_poincareConstant_of_forall
    intro C h
    exact (K.whiteGap_iff_optimal_le T hj).mp
      ((K.whiteGap_iff_one L (show 0 ≤ (C : ℝ) from C.property) hi).mpr (K.poincare_of_kls L h))

/-- A stronger spectral estimate works without changing the row budget. -/
theorem WhiteGap.mono {K : Body d} {C D : ℝ} (h : K.WhiteGap C) (hCD : C ≤ D) :
    K.WhiteGap D := by
  intro T hi f hf
  obtain ⟨t, ht⟩ := h T hi f hf
  exact ⟨t, ht.trans (mul_le_mul_of_nonneg_right hCD (integral_nonneg fun _ => sq_nonneg _))⟩

theorem whiteGap_of_universal {C : ℝ≥0} (hd : 1 ≤ d)
    (h : KLS.universalPoincareConstant ≤ (C : ℝ≥0∞)) : K.WhiteGap C := by
  obtain ⟨T, hi⟩ := K.exists_white
  exact (K.whiteGap_iff_optimal_le T hi).mpr
    ((KLS.poincareConstant_le_universal hd (K.kls_admissible T hi)).trans h)

/-- One scalar upper bound for the universal optimum supplies both constants.
The scalar bound is an input, with the type of KLS14.universalPoincareUpper14. -/
theorem whiteGaps_of_universal14 (hd : 1 ≤ d) (h : KLS.universalPoincareConstant ≤ 14) :
    K.WhiteGap 14 ∧ K.WhiteGap 25 := by
  have hp : K.WhiteGap 14 := by
    simpa using K.whiteGap_of_universal (C := 14) hd (by simpa using h)
  exact ⟨hp, hp.mono (by norm_num)⟩

/-- The 14000 reduction with the very same spectral input as the 9000 reduction. -/
theorem theorem2_14000_of_kls14
    (h14 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hd : 14000 ≤ d) (hu : K.UntiltedEstimates 25 14000 0.24 992.7 1.8654)
    (hr : K.FourRowEstimates 25 14000 0.24 992.7 1.8654) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  have h : K.WhiteGap 14 := fun T hi => K.white_poincare14 T h14 (by omega) hi
  exact K.theorem2_14000 hd (h.mono (by norm_num)) hu hr hn

end Body
end ConvexMix

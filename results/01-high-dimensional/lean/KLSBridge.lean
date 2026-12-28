import Port435
import CandidateLaw
import KLSDefinitions

/-!
# The exact KLS admissibility and energy conventions

Only the definitions are imported. The Poincaré endpoint and the
Minkowski-boundary endpoint are deliberately distinguished.
-/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem wh_cont : Continuous (K.white L) :=
  L.continuous.comp (continuous_subtype_val.sub continuous_const)

private theorem wh_comp :
    ∃ S, IsCompact S ∧ K.uniform.map (K.white L) Sᶜ = 0 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc := isCompact_range (K.wh_cont L)
  refine ⟨_,hc,?_⟩
  rw [Measure.map_apply (K.wh_cont L).measurable hc.measurableSet.compl]
  simp

/-- Multiplicative Brunn--Minkowski on the preimages of arbitrary compact
sets, including zero-measure sets. No convexity of the test sets is used. -/
theorem kls_logConcave : KLS.measureLogConcave (K.uniform.map (K.white L)) := by
  intro A B hA hB t ht ht'
  let T := fun x => L (x - K.centroid)
  have hT : Continuous T := L.continuous.comp (continuous_id.sub continuous_const)
  let S (U : Set E) := K.K ∩ T ⁻¹' U
  have hs {U : Set E} (hu : IsCompact U) : IsCompact (S U) :=
    K.compact.inter_right (hu.isClosed.preimage hT)
  let ν := K.uniform.map (K.white L)
  have : IsProbabilityMeasure ν :=
    ConvexMix.probability_map (K.wh_cont L).aemeasurable
  have hv {U : Set E} (hu : IsCompact U) :
      (ν U).toReal = volume.real (S U) / volume.real K.K := by
    have he : Subtype.val '' (K.white L ⁻¹' U) = S U := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,hx⟩
      · rintro ⟨hz,h⟩
        exact ⟨⟨z,hz⟩,h,rfl⟩
    unfold ν
    rw [Measure.map_apply (K.wh_cont L).measurable hu.measurableSet,← Measure.real_def,
      K.uniform_real,he]
  let D := KLS.affineSetCombination t A B
  have hD : IsCompact D :=
    (hA.prod hB).image (f := fun p : E × E => t • p.1 + (1-t) • p.2) (by fun_prop)
  have hpos := sub_pos.mpr ht'
  have hsum : t + (1-t) = 1 := by ring
  have mix : ∀ x ∈ S A, ∀ y ∈ S B, t • x + (1-t) • y ∈ S D := by
    intro x hx y hy
    refine ⟨K.convex hx.1 hy.1 ht.le hpos.le hsum,⟨T x,T y⟩,⟨hx.2,hy.2⟩,?_⟩
    change t • L (x-K.centroid) + (1-t) • L (y-K.centroid) =
      L (t • x + (1-t) • y - K.centroid)
    rw [← map_smul,← map_smul,← map_add,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hsum,one_smul]
  have hb := BM.multiplicative (hs hA) (hs hB) (hs hD) ht hpos hsum mix
  change (ν A)^t * (ν B)^(1-t) ≤ ν D
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ht.le (measure_ne_top _ _))
    (ENNReal.rpow_ne_top_of_nonneg hpos.le (measure_ne_top _ _))) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,hv hA,hv hB,hv hD,
    Real.div_rpow measureReal_nonneg measureReal_nonneg,Real.div_rpow measureReal_nonneg
    measureReal_nonneg,div_mul_div_comm,← Real.rpow_add K.volume_pos,hsum,Real.rpow_one]
  exact div_le_div_of_nonneg_right hb K.volume_pos.le

theorem kls_admissible (hi : Geometry.Iso K.uniform (K.white L)) :
    KLS.admissibleMeasure (K.uniform.map (K.white L)) := by
  let ν := K.uniform.map (K.white L)
  have hm := (K.wh_cont L).measurable
  have h := Transport.push_iso hm hi
  have : IsProbabilityMeasure ν := ConvexMix.probability_map hm.aemeasurable
  have hs := K.wh_comp L
  have hI : Integrable (fun x : E => x) ν := Stein.cint hs continuous_id
  refine ⟨this,K.kls_logConcave L,hI,?_,?_,?_⟩
  · apply PiLp.ext
    intro i
    have hc := (h (Stein.axis i) (by simp [Stein.axis])).1
    simp only [id_eq] at hc
    simp_rw [real_inner_comm (Stein.axis i)] at hc
    rw [integral_inner hI] at hc
    simpa [Stein.axis,EuclideanSpace.inner_single_left] using hc
  · intro i j
    exact Stein.cint hs (by fun_prop)
  · ext i j
    have he := Stein.covariance hs h (Stein.axis i) (Stein.axis j)
    simpa [KLS.secondMomentMatrix,Stein.axis,EuclideanSpace.inner_single_right,
      PiLp.single_apply,Matrix.one_apply,eq_comm] using he


/-- Convert the extended inequality to the exact real test class of the
sampling argument. Finiteness of the energy is proved before taking toReal. -/
theorem poincare_of_kls {C : ℝ≥0}
    (h : C ∈ KLS.poincareConstants (K.uniform.map (K.white L))) :
    Poincare K.uniform (K.white L) C := by
  intro f hf
  let ν := K.uniform.map (K.white L)
  have hm := (K.wh_cont L).measurable
  have : IsProbabilityMeasure ν := ConvexMix.probability_map hm.aemeasurable
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hi : MemLp f 2 ν := Stein.cmem (K.wh_comp L) hf.continuous
  have he : KLS.energy ν f =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ f (K.white L x)‖^2 ∂K.uniform) := by
    have eq (z : E) : ‖gradient f z‖ = ‖fderiv ℝ f z‖ :=
      (InnerProductSpace.toDual ℝ E).symm.norm_map _
    unfold KLS.energy ν
    simp_rw [eq]
    rw [lintegral_map (by fun_prop) hm]
    exact (ofReal_integral_eq_lintegral_ofReal (Poincare.energy (K.wh_cont L) hf)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hineq : ProbabilityTheory.evariance f ν ≤ (C : ℝ≥0∞) * KLS.energy ν f := h f ⟨hf,hi⟩
  rw [he] at hineq
  have hreal := ENNReal.toReal_mono (by finiteness) hineq
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal
    (integral_nonneg (fun _ => sq_nonneg _))] at hreal
  refine ⟨∫ x, f x ∂ν,?_⟩
  apply le_trans _ hreal
  change _ ≤ ProbabilityTheory.variance f ν
  rw [ProbabilityTheory.variance_eq_integral hf.continuous.aemeasurable,
    integral_map hm.aemeasurable (show AEStronglyMeasurable (fun z => (f z - ∫ x, f x ∂ν)^2) ν from ((hf.continuous.sub continuous_const).pow 2).aestronglyMeasurable)]

/-- This premise has exactly the signature of KLS14.poincare14_mem.
The upstream proof is not part of this build. -/
theorem white_poincare14 (h14 : ∀ {n : ℕ}, 1 ≤ n → ∀ {ν : Measure (KLS.Space n)},
    KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hd : 1 ≤ d) (hi : Geometry.Iso K.uniform (K.white L)) :
    Poincare K.uniform (K.white L) 14 := by
  exact_mod_cast K.poincare_of_kls L (h14 hd (K.kls_admissible L hi))

set_option maxHeartbeats 900000 in
theorem growth_of_cheeger {ψ : ℝ} (hψ : 0 < ψ)
    (h : (ENNReal.ofReal ψ)⁻¹ ≤ KLS.cheegerConstant (K.uniform.map (K.white L))) :
    Shift.CompactGrowth K.uniform (K.white L) ψ := by
  intro A hA hhalf
  let ν := K.uniform.map (K.white L)
  have hm := (K.wh_cont L).measurable
  have : IsProbabilityMeasure ν := ConvexMix.probability_map hm.aemeasurable
  have he : ν A = K.uniform (K.white L ⁻¹' A) := Measure.map_apply hm hA.measurableSet
  have hu : ν A ≤ 1 - ν A := by
    rw [← prob_compl_eq_one_sub hA.measurableSet]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ν.real A ≤ ν.real Aᶜ
    rw [measureReal_compl hA.measurableSet,probReal_univ,Measure.real_def,he]
    rw [Measure.real_def] at hhalf
    linarith
  rw [← he]
  by_cases hz : ν A = 0
  · rw [hz]
    exact bot_le
  have hp : 0 < ν A := pos_of_ne_zero hz
  have hl : ν A < 1 := by
    by_contra! hbad
    rw [tsub_eq_zero_of_le hbad] at hu
    exact hp.not_ge hu
  have hg : (ENNReal.ofReal ψ)⁻¹ ≤ KLS.boundaryMeasure ν A / min (ν A) (1-ν A) :=
    h.trans (iInf_le (fun U : {U : Set E // MeasurableSet U ∧ 0 < ν U ∧ ν U < 1} =>
      KLS.boundaryMeasure ν U.val / min (ν U.val) (1 - ν U.val))
        ⟨A,hA.measurableSet,hp,hl⟩)
  rw [min_eq_left hu,ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inl (measure_ne_top _ _)),
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hψ) ENNReal.ofReal_ne_top] at hg
  have eq : KLS.boundaryMeasure ν A = Shift.outerGrowth K.uniform (K.white L) A := by
    unfold KLS.boundaryMeasure KLS.enlargement Shift.outerGrowth
    apply congrArg (fun q : ℝ → ℝ≥0∞ => liminf q (𝓝[>] (0:ℝ)))
    funext r
    have hct : ν (cthickening r A) = K.uniform (K.white L ⁻¹' cthickening r A) :=
      Measure.map_apply hm isClosed_cthickening.measurableSet
    rw [he,hct]
  rwa [eq] at hg
end ConvexMix.Body

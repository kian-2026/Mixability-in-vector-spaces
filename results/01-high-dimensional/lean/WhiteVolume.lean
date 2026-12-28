import Interior
import Restoration
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Isotropic coordinates for the normalized measure on any convex body. -/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => (EuclideanSpace ℝ (Fin d))
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- The image of the entire body in centered coordinates. -/
def imageBody : Set E := (fun z => L (z - K.centroid)) '' K.K

theorem imageBody_compact : IsCompact (K.imageBody L) :=
  K.compact.image (L.continuous.comp (continuous_id.sub continuous_const))

theorem imageBody_convex : Convex ℝ (K.imageBody L) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb hab
  refine ⟨a • p + b • q,K.convex hp hq ha hb hab,?_⟩
  change L (a • p + b • q - K.centroid) =
    a • L (p-K.centroid) + b • L (q-K.centroid)
  rw [← map_smul,← map_smul,← map_add,smul_sub,smul_sub,sub_add_sub_comm,
    ← add_smul,hab,one_smul]

/-- A common, strictly positive volume multiplier follows from uniqueness of Haar measure. -/
theorem white_multiplier : ∃ c : ℝ, 0 < c ∧ ∀ A : Set V, MeasurableSet A →
    volume.real ((fun z => L (z-K.centroid)) '' A) = c * volume.real A := by
  let m : Measure V := (volume : Measure E).map L.symm
  have : m.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := m.addHaarScalarFactor volume
  have hm : m = c • volume := Measure.isAddLeftInvariant_eq_smul m volume
  have hpos : c ≠ 0 := by
    simpa only [c,ne_eq,ENNReal.coe_eq_zero] using
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume).ne'
  refine ⟨c.toReal, ENNReal.toReal_pos hpos ENNReal.coe_ne_top, ?_⟩
  intro A hA
  have h : (fun z => L (z-K.centroid)) '' A =
      L.symm ⁻¹' ((fun z => z+K.centroid) ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro hz
      exact ⟨L.symm z+K.centroid,hz,by simp⟩
  have hs : MeasurableSet ((fun z => z+K.centroid) ⁻¹' A) :=
    (measurable_id.add measurable_const) hA
  rw [Measure.real_def,h,← Measure.map_apply L.symm.continuous.measurable hs]
  change (m _).toReal = _
  rw [hm,Measure.smul_apply,smul_eq_mul,measure_preimage_add_right,ENNReal.toReal_mul]
  rfl

theorem imageBody_pos : 0 < volume.real (K.imageBody L) := by
  obtain ⟨c,hc,he⟩ := K.white_multiplier L
  rw [imageBody, he _ K.compact.measurableSet]
  exact mul_pos hc K.volume_pos

/-- The multiplier cancels on normalization, including after recentering. -/
theorem white_volume : Geometry.VolumeLaw K.uniform (K.white L) (K.imageBody L) := by
  obtain ⟨c,hc,he⟩ := K.white_multiplier L
  intro C hC
  let F : V → E := fun z => L (z - K.centroid)
  have hf : Measurable F := L.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hi : Subtype.val '' (K.white L ⁻¹' C) = K.K ∩ F ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,h,rfl⟩
  rw [uniform_real,hi,imageBody,← image_inter_preimage,
    he _ (K.compact.measurableSet.inter (hf hC)), he _ K.compact.measurableSet,
    mul_div_mul_left _ _ hc.ne']

theorem white_mean (v : E) : (∫ x, ⟪K.white L x,v⟫ ∂K.uniform) = 0 := by
  let f : K.K → V := fun x => x.val - K.centroid
  have hf : ∀ j, Integrable (fun x => f x j) K.uniform := fun j => (K.reg j).2 _ K.prob
  have hc : (∫ x, f x ∂K.uniform) = 0 := by
    ext j
    rw [eval_integral hf]
    exact K.center j
  let w := ((InnerProductSpace.toDual ℝ E) v).comp L.toContinuousLinearMap
  have he (x : K.K) : ⟪K.white L x,v⟫ = w (f x) := by
    rw [real_inner_comm]
    rfl
  simp_rw [he]
  rw [w.integral_comp_comm (integrable_pi_iff.mpr hf),hc,map_zero]

private theorem project_mem (v : E) :
    MemLp (fun x => ⟪K.white L x,v⟫) 2 K.uniform := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (L.continuous.comp (continuous_subtype_val.sub continuous_const)).inner continuous_const

/-- Realized linear projections, as a finite-dimensional subspace of L². -/
private def projections : E →ₗ[ℝ] Lp ℝ 2 K.uniform where
  toFun v := (K.project_mem L v).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => inner_add_right _ _ _)
  map_smul' c u := by
    simp only [RingHom.id_apply,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => real_inner_smul_right _ _ _)

private theorem projections_ae (v : E) :
    (K.projections L v : K.K → ℝ) =ᵐ[K.uniform] fun x => ⟪K.white L x,v⟫ :=
  (K.project_mem L v).coeFn_toLp

/-- A nonzero functional cannot vanish on a set of positive Lebesgue volume. -/
private theorem projections_inj : Function.Injective (K.projections L) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  by_contra hne
  let w := ((InnerProductSpace.toDual ℝ E) v).comp L.toContinuousLinearMap
  have hw : w ≠ 0 := by
    intro h
    have hw' : w (L.symm v) = 0 := by rw [h]; rfl
    apply hne
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa [w] using hw'
  have hn : ∀ᵐ x ∂K.uniform, w (x.val-K.centroid) ≠ 0 := by
    rw [ae_iff,← measureReal_eq_zero_iff,uniform_real]
    have h : Subtype.val '' {x : K.K | ¬ w (x.val-K.centroid) ≠ 0} ⊆
        {z : V | w (z-K.centroid) = 0} := by
      rintro _ ⟨x,hx,rfl⟩
      exact not_not.mp hx
    rw [Measure.real_def,measure_mono_null h (plane_null K.centroid hw 0)]
    simp
  have hz := K.projections_ae L v
  rw [hv] at hz
  obtain ⟨x,hx,hx'⟩ := (hn.and (hz.symm.trans (Lp.coeFn_zero ℝ 2 K.uniform))).exists
  apply hx
  change ⟪v,K.white L x⟫ = 0
  rw [real_inner_comm]
  exact hx'

private theorem projections_norm (v : E) :
    (∫ x, ⟪K.white L x,v⟫ ^ 2 ∂K.uniform) = ‖K.projections L v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.projections_ae L v] with x hx
  simp [hx]

/-- Normalize the L² norm of every projection at once. Choose an orthonormal
basis of the range, then pull it back to the coefficient space. -/
private theorem unit_projections :
    ∃ A : E ≃L[ℝ] E, ∀ v : E, ‖K.projections L (A v)‖ = ‖v‖ := by
  let T := K.projections L
  have hi : Function.Injective T := K.projections_inj L
  have hd : Module.finrank ℝ (LinearMap.range T) = d :=
    (LinearMap.finrank_range_of_inj hi).trans finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (LinearMap.range T) := T.finiteDimensional_range
  let b := (stdOrthonormalBasis ℝ (LinearMap.range T)).reindex (finCongr hd)
  let u := LinearEquiv.ofInjective T hi
  let a := b.repr.symm.toLinearEquiv.trans u.symm
  refine ⟨a.toContinuousLinearEquiv, fun v => ?_⟩
  change ‖u (u.symm (b.repr.symm v))‖ = ‖v‖
  rw [u.apply_symm_apply,LinearIsometryEquiv.norm_map]

/-- Transfer a change of projection coordinates to the primal space. -/
private theorem dual_change (A : E ≃L[ℝ] E) :
    ∃ B : E ≃L[ℝ] E, ∀ x v : E, ⟪B x,v⟫ = ⟪x,A v⟫ := by
  let B := ContinuousLinearMap.adjoint A.toContinuousLinearMap
  have hi : Function.Injective B.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    change B x = 0 at hx
    have he : ⟪B x,A.symm x⟫ = ⟪x,A (A.symm x)⟫ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hx,inner_zero_left,A.apply_symm_apply] at he
    exact inner_self_eq_zero.mp he.symm
  refine ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi)),?_⟩
  exact fun x v => ContinuousLinearMap.adjoint_inner_left A.toContinuousLinearMap v x

/-- Positive volume suffices for whitening, with no symmetry assumption. -/
theorem exists_white : ∃ L : V ≃L[ℝ] E, Geometry.Iso K.uniform (K.white L) := by
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    ((Module.finrank_fin_fun ℝ).trans finrank_euclideanSpace_fin.symm)
  obtain ⟨A,hA⟩ := K.unit_projections e
  obtain ⟨B,hB⟩ := dual_change A
  refine ⟨e.trans B, fun v hv => ⟨K.white_mean _ v,?_⟩⟩
  have he (x : K.K) : ⟪K.white (e.trans B) x,v⟫ = ⟪K.white e x,A v⟫ := hB _ _
  simp_rw [he]
  rw [K.projections_norm e, hA, hv, one_pow]

end ConvexMix.Body

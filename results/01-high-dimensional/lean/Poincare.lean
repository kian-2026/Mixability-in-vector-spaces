import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Interior
import Iteration
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Poincaré estimates for bounded perturbations of a reference law
-/
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X E : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {F : X → E} {a b C : ℝ}

/-- The minimizing constant is allowed to depend on the test. The lemma
`Poincare.variance` below recovers the usual centered formulation. -/
def Poincare (μ : Measure X) (F : X → E) (C : ℝ) : Prop :=
  ∀ f : E → ℝ, LocallyLipschitz f → ∃ t : ℝ,
    (∫ x, (f (F x) - t)^2 ∂μ) ≤ C * ∫ x, ‖fderiv ℝ f (F x)‖^2 ∂μ

private theorem pint {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The expected value is the best constant approximation in L². -/
theorem Poincare.variance (h : Poincare μ F C) (hF : Continuous F)
    (f : E → ℝ) (hf : LocallyLipschitz f) :
    (∫ x, (f (F x) - (∫ y, f (F y) ∂μ))^2 ∂μ) ≤ C * ∫ x, ‖fderiv ℝ f (F x)‖^2 ∂μ := by
  obtain ⟨t,ht⟩ := h f hf
  let m := ∫ x, f (F x) ∂μ
  have aux (s : ℝ) : (∫ x, (f (F x)-s)^2 ∂μ) =
      (∫ x, f (F x)^2 ∂μ) - 2*s*m + s^2 := by
    have hc : Continuous (fun x => f (F x)) := hf.continuous.comp hF
    have he (x : X) : (f (F x)-s)^2 = f (F x)^2 - (2*s)*f (F x) + s^2 := by ring
    simp_rw [he]
    have h1 : Integrable (fun x => f (F x)^2) μ := pint (μ := μ) (hc.pow 2)
    have h2 := (pint (μ := μ) hc).const_mul (2*s)
    rw [integral_add (f := fun x => f (F x)^2 - 2*s*f (F x)) (h1.sub h2) (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  apply le_trans _ ht
  rw [aux,aux]
  change _ - 2*m*m + m^2 ≤ _
  linarith [sq_nonneg (t-m)]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
theorem Band.measures (h : Band μ a b ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a • μ ≤ ν ∧ ν ≤ ENNReal.ofReal b • μ := by
  constructor
  · apply Measure.le_iff.mpr
    intro S hs
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
    exact (h S hs).1
  · apply Measure.le_iff.mpr
    intro S hs
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
    exact (h S hs).2

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
theorem Band.integrable_bounds (h : Band μ a b ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : X → ℝ} (hf : Integrable f μ) (hν : Integrable f ν) (hn : ∀ x, 0 ≤ f x) :
    a * (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) ∧ (∫ x, f x ∂ν) ≤ b * (∫ x, f x ∂μ) := by
  obtain ⟨h₁,h₂⟩ := h.measures ha hb
  have hl := integral_mono_measure h₁ (Eventually.of_forall hn) hν
  have hu := integral_mono_measure h₂ (Eventually.of_forall hn)
    (hf.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul] at hl
  rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul] at hu
  exact ⟨hl,hu⟩

theorem Band.integrals (h : Band μ a b ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    a * (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) ∧ (∫ x, f x ∂ν) ≤ b * (∫ x, f x ∂μ) :=
  h.integrable_bounds ha hb (pint hf) (pint hf) hn

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
/-- Pass from coordinates on a sample space to a law on the test space. -/
theorem Poincare.map [MeasurableSpace E] [BorelSpace E]
    (hp : Poincare μ F C) (hm : Measurable F) : Poincare (μ.map F) id C := by
  intro f hf
  obtain ⟨t,ht⟩ := hp f hf
  refine ⟨t,?_⟩
  have hc : Measurable (fun x => (f x - t)^2) :=
    (hf.continuous.measurable.sub measurable_const).pow_const _
  have hd : Measurable (fun x => ‖fderiv ℝ f x‖^2) :=
    (measurable_fderiv ℝ f).norm.pow_const _
  simp only [id_eq]
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
    integral_map hm.aemeasurable hd.aestronglyMeasurable]
  exact ht

variable [FiniteDimensional ℝ E]

/-- Every locally Lipschitz test has finite energy on a compact image.
A common Lipschitz constant is used on a compact neighborhood. -/
theorem Poincare.energy (hF : Continuous F) {f : E → ℝ} (hf : LocallyLipschitz f) :
    Integrable (fun x => ‖fderiv ℝ f (F x)‖^2) μ := by
  let : ProperSpace E := FiniteDimensional.proper_real _
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S := Metric.cthickening 1 (range F)
  have hs : IsCompact S := (isCompact_range hF).cthickening
  obtain ⟨M,hM⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  have hm : Measurable (fun x => ‖fderiv ℝ f (F x)‖^2) :=
    ((measurable_fderiv ℝ f).comp hF.measurable).norm.pow_const _
  apply Integrable.of_bound hm.aestronglyMeasurable ((M:ℝ)^2)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx : S ∈ 𝓝 (F x) := mem_nhdsSet_iff_forall.mp
    (Metric.cthickening_mem_nhdsSet _ zero_lt_one) _ (mem_range_self x)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ hx hM) _

/-- A two-sided control by the reference measure transfers the spectral
gap without a regularity assumption on the Radon--Nikodym derivative. -/
theorem Poincare.band (h : Poincare μ F C) (hF : Continuous F) (hC : 0 ≤ C)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : Band μ a b ν) : Poincare ν F (b/a*C) := by
  intro f hf
  obtain ⟨t,ht⟩ := h f hf
  have hc : Continuous (fun x => (f (F x)-t)^2) :=
    ((hf.continuous.comp hF).sub continuous_const).pow 2
  refine ⟨t, ((hd.integrals ha.le hb hc (fun _ => sq_nonneg _)).2.trans
    ((mul_le_mul_of_nonneg_left ht hb).trans ?_))⟩
  have hh := (hd.integrable_bounds ha.le hb (energy hF hf) (energy hF hf)
    (fun _ => sq_nonneg _)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ b/a*C))
  field_simp
  exact le_rfl

/-- The energy of a composition is controlled by the squared operator norm. -/
theorem Poincare.linear (h : Poincare μ F C) (hF : Continuous F) (hC : 0 ≤ C)
    (L : E ≃L[ℝ] E) {M : ℝ} (hL : ‖L.toContinuousLinearMap‖^2 ≤ M) :
    Poincare μ (L ∘ F) (C*M) := by
  intro f hf
  have hc : LocallyLipschitz (f ∘ L) := hf.comp L.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  obtain ⟨t,ht⟩ := h (f ∘ L) hc
  refine ⟨t,ht.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [← integral_const_mul]
  apply integral_mono (energy hF hc) ((energy (L.continuous.comp hF) hf).const_mul M)
  intro x
  dsimp only [Function.comp_apply]
  rw [L.comp_right_fderiv]
  apply (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)

section Rewhiten

variable {d : ℕ}
local notation "H" => (EuclideanSpace ℝ (Fin d))
variable {Y : X → EuclideanSpace ℝ (Fin d)}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
/-- The unit-direction normalization implies the full covariance identity. -/
theorem Geometry.Iso.all_sq (h : Geometry.Iso μ Y) (v : H) :
    (∫ x, ⟪Y x,v⟫^2 ∂μ) = ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  have he (x : X) : ⟪Y x,v⟫^2 = ‖v‖^2 * ⟪Y x,u⟫^2 := by
    rw [← mul_pow, ← real_inner_smul_right]
    dsimp only [u]
    rw [smul_inv_smul₀ hp.ne']
  simp_rw [he]
  rw [integral_const_mul, (h u hu).2, mul_one]

/-- Testing rank-one quadratic forms gives both covariance bounds. -/
theorem Band.projection_bounds (h : Band μ a b ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : Continuous Y) (hi : Geometry.Iso μ Y) (v : H) :
    a*‖v‖^2 ≤ (∫ x, ⟪Y x,v⟫^2 ∂ν) ∧ (∫ x, ⟪Y x,v⟫^2 ∂ν) ≤ b*‖v‖^2 := by
  have hc : Continuous (fun x => ⟪Y x,v⟫^2) := (hY.inner continuous_const).pow 2
  have haux := h.integrals ha hb hc (fun _ => sq_nonneg _)
  rwa [hi.all_sq v] at haux

private theorem rewhiten_family (hY : Continuous Y) (hi : Geometry.Iso μ Y)
    (ha : 0 < a) (hb : 0 ≤ b) (h : Band μ a b ν) :
    ∃ A : H ≃L[ℝ] H, (∀ v, (∫ x, ⟪Y x,A v⟫^2 ∂ν) = ‖v‖^2) ∧
      ‖A.toContinuousLinearMap‖^2 ≤ 1/a ∧ ‖A.symm.toContinuousLinearMap‖^2 ≤ b := by
  have hp (v : H) : MemLp (fun x => ⟪Y x,v⟫) 2 ν :=
    (hY.inner continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : H →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun v => (hp v).toLp _
      map_add' := by
        intro u v
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => inner_add_right _ _ _)
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply,← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => real_inner_smul_right _ _ _) }
  have hnorm (v : H) : (∫ x, ⟪Y x,v⟫^2 ∂ν) = ‖T v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    have hae : (T v : X → ℝ) =ᵐ[ν] fun x => ⟪Y x,v⟫ := (hp v).coeFn_toLp
    filter_upwards [hae] with x hx
    simp [hx]
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hq := (h.projection_bounds ha.le hb hY hi v).1
    rw [hnorm, hv, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hq
    by_contra hne
    exact hq.not_gt (mul_pos ha (pow_pos (norm_pos_iff.mpr hne) 2))
  have hd : Module.finrank ℝ (LinearMap.range T) = d :=
    (LinearMap.finrank_range_of_inj hin).trans finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (LinearMap.range T) := T.finiteDimensional_range
  let basis := (stdOrthonormalBasis ℝ (LinearMap.range T)).reindex (finCongr hd)
  let u := LinearEquiv.ofInjective T hin
  let A := (basis.repr.symm.toLinearEquiv.trans u.symm).toContinuousLinearEquiv
  have hA (v : H) : (∫ x, ⟪Y x,A v⟫^2 ∂ν) = ‖v‖^2 := by
    rw [hnorm]
    change ‖u (u.symm (basis.repr.symm v))‖^2 = ‖v‖^2
    rw [u.apply_symm_apply, LinearIsometryEquiv.norm_map]
  refine ⟨A,hA,?_,?_⟩
  · apply le_trans _ (Real.sq_sqrt (by positivity : 0 ≤ 1/a)).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro v hv
    apply Real.le_sqrt_of_sq_le
    have hq := (h.projection_bounds ha.le hb hY hi (A v)).1
    rw [hA, hv, one_pow] at hq
    rw [le_div_iff₀ ha,mul_comm]
    exact hq
  · apply le_trans _ (Real.sq_sqrt hb).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro v hv
    apply Real.le_sqrt_of_sq_le
    have hq := (h.projection_bounds ha.le hb hY hi (A (A.symm v))).2
    rw [hA, A.apply_symm_apply, hv, one_pow, mul_one] at hq
    exact hq

private theorem adj_map (A : H ≃L[ℝ] H) :
    ∃ L : H ≃L[ℝ] H, (∀ x v, ⟪L x,v⟫ = ⟪x,A v⟫) ∧
      ‖L.toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ ∧
      ‖L.symm.toContinuousLinearMap‖ = ‖A.symm.toContinuousLinearMap‖ := by
  let B := ContinuousLinearMap.adjoint A.toContinuousLinearMap
  let D := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap
  have hB (x v : H) : ⟪B x,v⟫ = ⟪x,A v⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hD (x v : H) : ⟪D x,v⟫ = ⟪x,A.symm v⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  let L : H ≃ₗ[ℝ] H :=
    { B.toLinearMap with
      invFun := D
      left_inv := fun x => ext_inner_right ℝ (fun v => by
        change ⟪D (B x),v⟫ = _
        rw [hD,hB,A.apply_symm_apply])
      right_inv := fun x => ext_inner_right ℝ (fun v => by
        change ⟪B (D x),v⟫ = _
        rw [hB,hD,A.symm_apply_apply]) }
  refine ⟨L.toContinuousLinearEquiv,hB,?_,?_⟩
  · change ‖ContinuousLinearMap.adjoint A.toContinuousLinearMap‖ = _
    rw [LinearIsometryEquiv.norm_map]
  · change ‖ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap‖ = _
    rw [LinearIsometryEquiv.norm_map]

/-- Simultaneous normalization of the perturbed law and transfer of the
Poincaré bound. The inverse operator bound controls the cost of scaling
a normalized Gaussian coupling back to the original coordinates. -/
theorem Poincare.rewhiten (hp : Poincare μ Y C) (hY : Continuous Y)
    (hi : Geometry.Iso μ Y) (hz : (∫ x, Y x ∂ν) = 0)
    (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) (h : Band μ a b ν) :
    ∃ L : H ≃L[ℝ] H, Geometry.Iso ν (L ∘ Y) ∧
      Poincare ν (L ∘ Y) (b/a^2*C) ∧
      ‖L.toContinuousLinearMap‖^2 ≤ 1/a ∧ ‖L.symm.toContinuousLinearMap‖^2 ≤ b := by
  obtain ⟨A,hA,h1,h2⟩ := rewhiten_family hY hi ha hb h
  obtain ⟨L,hL,h3,h4⟩ := adj_map A
  rw [← h3] at h1
  rw [← h4] at h2
  refine ⟨L,?_,?_,h1,h2⟩
  · intro v hv
    simp only [Function.comp_apply, hL]
    constructor
    · simp_rw [real_inner_comm (A v)]
      rw [integral_inner (pint hY), hz, inner_zero_right]
    · rw [hA, hv, one_pow]
  · have he : b/a^2*C = b/a*C*(1/a) := by ring
    rw [he]
    exact (hp.band hY hC ha hb h).linear hY (by positivity) _ h1

end Rewhiten

end ConvexMix

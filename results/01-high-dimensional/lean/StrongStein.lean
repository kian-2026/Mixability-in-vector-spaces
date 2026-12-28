import SteinTrace
import KLS.StrongDensityWeakMomentQuadratic
import KLS.MomentGradientHomeomorph
import KLS.RawMomentMapContraction

/-!
# An explicit Stein field for the regular approximants

The source Hessian from the weak moment map is evaluated at the inverse
Legendre gradient. This identifies it with a measurable matrix field on
the target. The raw C¹ integration formula and the positive trace bound
can then be pushed to the target by the same measurable embedding.
-/

open MeasureTheory Matrix Filter Set KLS
open scoped ContDiff NNReal ENNReal Matrix.Norms.L2Operator RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix
open Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- For a compactly supported measure, every C¹ test may be replaced by
a compactly supported one without changing either side of Stein's formula. -/
theorem extend_compact_test {μ : Measure E} (hμ : IsCompact μ.support)
    {v : E} {T : E → E}
    (h : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, ⟪x,v⟫ * f x ∂μ) = ∫ x, ⟪gradient f x,T x⟫ ∂μ) :
    Identity μ id v T := by
  intro f hf
  obtain ⟨r,hr,hs⟩ := hμ.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0:E) := ⟨r+1,r+2,by linarith,by linarith⟩
  let g : E → ℝ := (b : E → ℝ) * f
  have hg : ContDiff ℝ 1 g := b.contDiff.mul hf
  have he : ∀ᵐ x ∂μ, g =ᶠ[𝓝 x] f := by
    have hs' : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr Measure.measure_compl_support
    filter_upwards [hs'] with x hx
    have hx' : x ∈ Metric.ball (0:E) b.rIn :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (hs x hx) (by simp [b]))
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx'] with y hy
    simp [g,hy]
  calc
    _ = ∫ x, ⟪x,v⟫ * g x ∂μ := integral_congr_ae (he.mono fun x hx => by
      simp only [id_eq,hx.eq_of_nhds])
    _ = ∫ x, ⟪gradient g x,T x⟫ ∂μ := h g hg b.hasCompactSupport.mul_right
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [gradient,grad,id_eq,hx.fderiv_eq (𝕜 := ℝ)]

/-- The trace and integration conditions together with almost-sure
positive semidefiniteness of the very same field. -/
def PositiveStein (μ : Measure E) : Prop :=
  ∃ T : E → M, MemLp T 2 μ ∧ (∀ᵐ x ∂μ, (T x).PosSemidef) ∧
    (∀ v : E, Identity μ id v (fun x => toEuclideanLin (T x) v)) ∧
    ∀ H : M, H.PosSemidef → (∫ x, trace (H*T x*H*T x) ∂μ) ≤ 2 * trace (H^2)

theorem PositiveStein.input {μ : Measure E} (h : PositiveStein μ) : SteinInput μ := by
  obtain ⟨T,hm,hs,hI,ht⟩ := h
  exact ⟨T,hm,hs.mono fun _ hx => hx.isHermitian,hI,ht⟩

private theorem field_of_inverse {μ : Measure E} {u : E → ℝ} {G : ℝ≥0}
    [IsProbabilityMeasure (potentialMeasure u)]
    (hc : IsCompact μ.support) (hi : IsIsotropic μ)
    (hu : ContDiff ℝ 1 u) (hG : LipschitzWith G (gradient u))
    (hp : MomentMap.gradientPushforward u = μ)
    (hinv : Function.LeftInverse (gradient (finiteLegendrePotential u)) (gradient u))
    (hpos : ∀ᵐ x ∂potentialMeasure u, (coordinateHessian u x).PosSemidef)
    (htr : ∀ H : M, H.PosSemidef →
      Integrable (fun x => rawHessianTraceSquare (coordinateHessian u x) H) (potentialMeasure u) ∧
      (∫ x, rawHessianTraceSquare (coordinateHessian u x) H ∂potentialMeasure u) ≤
        2 * (H * H).trace) :
    PositiveStein μ := by
  let T : E → M := coordinateHessian u ∘ gradient (finiteLegendrePotential u)
  have he (x : E) : T (gradient u x) = coordinateHessian u x := congrArg (coordinateHessian u) (hinv x)
  have hm : Measurable T :=
    (measurable_coordinateHessian u).comp (measurable_gradient _)
  have emb := (measurable_gradient u).measurableEmbedding hinv.injective
  have hp' : (potentialMeasure u).map (gradient u) = μ := hp
  have hps : ∀ᵐ x ∂μ, (T x).PosSemidef := by
    rw [← hp',emb.ae_map_iff]
    filter_upwards [hpos] with x hx
    rwa [he]
  have hs : ∀ᵐ x ∂μ, (T x).IsHermitian := hps.mono fun _ hx => hx.isHermitian
  have ht : Integrable (fun x => trace ((T x)^2)) μ := by
    rw [← hp',emb.integrable_map_iff]
    simpa only [Function.comp_def,he,rawHessianTraceSquare,one_mul,mul_one,sq]
      using (htr 1 PosSemidef.one).1
  refine ⟨T,matrix_memLp_of_trace hm.aestronglyMeasurable hs ht,hps,?_,?_⟩
  · intro v
    apply extend_compact_test hc
    intro f hf hfc
    have hiso : IsIsotropic (MomentMap.gradientPushforward u) := hp.symm ▸ hi
    have h := MomentMap.integral_linear_target_mul_test_eq_raw_C11 hu hG hiso hf hfc 1 v
    have heq : MomentMap.linearGradientPushforward u 1 = μ := by
      rw [MomentMap.linearGradientPushforward,hp]
      have hone : (matrixAction (1:M) : E → E) = id := funext matrixAction_one_apply
      rw [hone,Measure.map_id]
    simp only [heq,MomentMap.rawTransportedHessianDerivative_eq_matrixAction,
      one_mul,transpose_one,mul_one,matrixAction_one_apply] at h
    simp_rw [mul_comm (⟪_,v⟫)]
    rw [h,← hp',emb.integral_map]
    simp only [he]
    rfl
  · intro H hH
    rw [← hp',emb.integral_map]
    simp only [he,sq]
    exact (htr H hH).2

/-- A smooth bounded strongly convex isotropic target carries the full
matrix-valued Stein certificate used by the Gaussian row lemma. -/
theorem strong_stein_positive {μ : Measure E} (ha : KLS.admissibleMeasure μ)
    (h : KLS.HasSmoothBoundedStronglyConvexDensity μ) : PositiveStein μ := by
  have : IsProbabilityMeasure μ := ha.isProb
  have hcpt := h.to_smoothBoundedConvexDensity.isCompact_support
  obtain ⟨A,V,κ,ho,hc,hb,_,hV,hκ,hstrong,he⟩ := h
  obtain ⟨r,hr,hbound⟩ := hb.exists_pos_norm_le
  let L : ℝ≥0 := ⟨r,hr.le⟩
  have hbounded : ∀ᵐ y ∂μ, ‖y‖ ≤ L := by
    rw [he]
    exact (ae_restrict_mem ho.measurableSet).mono fun y hy => hbound y hy
  obtain ⟨u,hLip,hcu,hprob,hpush⟩ := ha.isotropic.exists_bounded_momentMap L hbounded
  have : IsProbabilityMeasure (potentialMeasure u) := hprob
  have hp : MomentMap.gradientPushforward u = μ := hpush
  have hp' := hp.trans (he.trans (potentialMeasure_restrict_closure_of_convex V hc).symm)
  have hVc := convexOn_of_strongConvexOn_nonneg hκ.le hstrong
  rw [strongConvexOn_iff_convex] at hstrong
  have hu := moment_contDiff_one_closedTarget hLip hcu hV.continuous isClosed_closure hc.closure hp'
  have hG := weak_moment_gradient_lipschitz_of_uniformlyConvex_target
    hLip hcu (hV.of_le (by simp)) hVc hκ hstrong isClosed_closure hc.closure hp'
  have hi : IsIsotropic (MomentMap.gradientPushforward u) := hp.symm ▸ ha.isotropic
  have hac : potentialMeasure u ≪ volume := withDensity_absolutelyContinuous _ _
  have hess := weak_moment_ae_hessian_equation_of_gradient_lipschitz
    hLip hcu hV.continuous isClosed_closure hc.closure hp' hG
  exact field_of_inverse hcpt ha.isotropic hu hG hp
    (moment_gradient_finiteLegendrePotential_gradient hLip hcu hV.continuous
      isClosed_closure hc.closure hp')
    ((hess.filter_mono hac.ae_le).mono fun _ hx => hx.1.posSemidef)
    (fun _ hH => weak_moment_trace_square_le_twice_trace hLip hcu (hV.of_le (by simp))
      hVc hκ hstrong isClosed_closure hc.closure hp' hi hH)

theorem strong_stein {μ : Measure E} (ha : KLS.admissibleMeasure μ)
    (h : KLS.HasSmoothBoundedStronglyConvexDensity μ) : SteinInput μ :=
  (strong_stein_positive ha h).input

end ConvexMix

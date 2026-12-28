import SteinVolume
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The three assertions of equation (11)

This version uses a measurable matrix field that is positive semidefinite
everywhere, and a vector-valued integral for the integration by parts formula.
All terms in each integral are integrable.
-/

open MeasureTheory Matrix Filter Set
open scoped RealInnerProductSpace Topology Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

namespace ConvexMix
open Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- Choose a single Borel representative for the matrix, resetting it to
zero on a measurable null set containing any failures of positivity. -/
theorem PositiveStein.representative {μ : Measure E} (h : PositiveStein μ) :
    ∃ T : E → M, Measurable T ∧ MemLp T 2 μ ∧ (∀ x, (T x).PosSemidef) ∧
      MatrixIBP μ T ∧ ∀ H : M, H.PosSemidef →
        Integrable (fun x => trace (H*T x*H*T x)) μ ∧
        (∫ x, trace (H*T x*H*T x) ∂μ) ≤ 2 * trace (H^2) := by
  obtain ⟨T,hm,hp,hi,ht⟩ := h
  let V := hm.aestronglyMeasurable.mk T
  have he : T =ᵐ[μ] V := hm.aestronglyMeasurable.ae_eq_mk
  have hv : Measurable V := hm.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hpos : ∀ᵐ x ∂μ, (V x).PosSemidef := by
    filter_upwards [hp,he] with x hx heq
    rwa [← heq]
  obtain ⟨S,hsub,hS,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hpos)
  let U := Sᶜ.indicator V
  have heq : T =ᵐ[μ] U := by
    have hsc : ∀ᵐ x ∂μ, x ∈ Sᶜ := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hsc,he] with x hx htx
    exact htx.trans (indicator_of_mem hx V).symm
  have hU : ∀ x, (U x).PosSemidef := by
    intro x
    by_cases hx : x ∈ Sᶜ
    · rw [show U x = V x from indicator_of_mem hx V]
      exact of_not_not fun hbad => hx (hsub hbad)
    · rw [show U x = 0 from indicator_of_notMem hx V]
      exact PosSemidef.zero
  have hu := (memLp_congr_ae heq).mp hm
  refine ⟨U,hv.indicator hS.compl,hu,hU,?_,?_⟩
  · apply matrixIBP_of_symmetric (Eventually.of_forall fun x => (hU x).isHermitian) hu
    intro v f hf
    refine (hi v f hf).trans (integral_congr_ae ?_)
    filter_upwards [heq] with x hx
    rw [hx]
  · intro H hH
    refine ⟨(traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.integrable_comp
      (((hu.const_mul H).mul_const H).integrable_mul hu),?_⟩
    apply le_trans (le_of_eq (integral_congr_ae ?_)) (ht H hH)
    filter_upwards [heq] with x hx
    rw [hx]

theorem Stein.MatrixIBP.vector {μ : Measure E} [IsProbabilityMeasure μ] {T : E → M}
    (h : MatrixIBP μ T) (hc : IsCompact μ.support) (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
    Integrable (fun x => f x • x) μ ∧
    Integrable (fun x => toEuclideanLin (T x) (gradient f x)) μ ∧
    (∫ x, f x • x ∂μ) = ∫ x, toEuclideanLin (T x) (gradient f x) ∂μ := by
  have hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0 := ⟨_,hc,Measure.measure_compl_support⟩
  have hl : Integrable (fun x => f x • x) μ := cint hs (hf.continuous.smul continuous_id)
  have hg := cmem hs (grad_cont hf)
  have hr : Integrable (fun x => toEuclideanLin (T x) (gradient f x)) μ := by
    refine integrable_piLp_iff.mpr fun i => ?_
    have hu := (h (EuclideanSpace.single i 1)).1
    apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp _) (hu.toLp _)).congr
    filter_upwards [hg.coeFn_toLp,hu.coeFn_toLp] with x hx hy
    rw [hx,hy,LinearMap.adjoint_inner_right,EuclideanSpace.inner_single_right]
    simp only [one_mul]
    rfl
  refine ⟨hl,hr,ext_inner_left ℝ fun v => ?_⟩
  rw [← integral_inner hl,← integral_inner hr]
  calc
    _ = ∫ x, ⟪id x,v⟫ * f (id x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [id_eq]
        rw [real_inner_smul_right,real_inner_comm v,mul_comm]
    _ = _ := ((h v).2 f hf).trans (integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [id_eq]
      rw [LinearMap.adjoint_inner_right,real_inner_comm v]
      rfl))

namespace Body

/-- Equation (11) for every isotropic image of the uniform law on a convex body. -/
theorem equation_eleven (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hi : Geometry.Iso K.uniform (K.white L)) :
    let μ := K.uniform.map (K.white L)
    (∃ T : E → M, Measurable T ∧ MemLp T 2 μ ∧ (∀ x, (T x).PosSemidef) ∧
      (∀ f : E → ℝ, ContDiff ℝ 1 f →
        Integrable (fun x => f x • x) μ ∧
        Integrable (fun x => toEuclideanLin (T x) (gradient f x)) μ ∧
        (∫ x, f x • x ∂μ) = ∫ x, toEuclideanLin (T x) (gradient f x) ∂μ) ∧
      ∀ H : M, H.PosSemidef →
        Integrable (fun x => trace (H*T x*H*T x)) μ ∧
        (∫ x, trace (H*T x*H*T x) ∂μ) ≤ 2 * trace (H^2)) ∧
    ∀ u : E, ‖u‖ = 1 → Integrable (fun x => ⟪x,u⟫^4) μ ∧
      (∫ x, ⟪x,u⟫^4 ∂μ) ≤ 9 := by
  have := (K.kls_admissible L hi).isProb
  have hc := (K.white_smooth_density L).isCompact_support
  obtain ⟨T,hm,ht,hp,hid,htr⟩ := (K.positive_stein L hi).representative
  refine ⟨⟨T,hm,ht,hp,hid.vector hc,htr⟩,?_⟩
  intro u hu
  have hf : Continuous (fun x : E => ⟪x,u⟫^4) := by fun_prop
  have hw : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  refine ⟨cint ⟨_,hc,Measure.measure_compl_support⟩ hf,?_⟩
  rw [integral_map hw.aemeasurable hf.aestronglyMeasurable]
  exact K.projection_fourth_le_nine L hi u hu

end Body
end ConvexMix

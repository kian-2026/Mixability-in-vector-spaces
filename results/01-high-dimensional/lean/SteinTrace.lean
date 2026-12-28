import LemmaFive

/-!
# The positive trace hypothesis supplies all the required integrability

For clarity the input is an extended nonnegative integral. Thus even when
the matrix field is unbounded, a finite right hand side guarantees genuine
integrability. The test H = I controls every scalar entry in L².
-/
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- A measurable symmetric matrix with finite trace second moment lies
in L² for the operator norm. -/
theorem matrix_memLp_of_trace {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → M}
    (hm : AEStronglyMeasurable T μ) (hs : ∀ᵐ x ∂μ, (T x).IsHermitian)
    (ht : Integrable (fun x => trace ((T x)^2)) μ) : MemLp T 2 μ := by
  let R : X → Fin d → Fin d → ℝ := fun x i j => T x i j
  have hr : MemLp R 2 μ := by
    refine memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => ?_
    let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hme : AEStronglyMeasurable (fun x => T x i j) μ :=
      L.continuous.comp_aestronglyMeasurable hm
    apply (memLp_two_iff_integrable_sq hme).mpr
    apply ht.mono' ((continuous_id.pow 2).comp_aestronglyMeasurable hme)
    filter_upwards [hs] with x hx
    have he : trace ((T x)^2) = ∑ a, ∑ b, T x a b ^2 := by
      have eq : (T x)^2 = T x * (T x)ᴴ := by rw [hx.eq,sq]
      rw [eq]
      simp [Matrix.trace,Matrix.mul_apply,sq]
    change ‖T x i j ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _),he]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a => ∑ b, T x a b ^ 2)
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun b => T x i b ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  let L : (Fin d → Fin d → ℝ) →ₗ[ℝ] M :=
    { toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact hr.continuousLinearMap_comp L.toContinuousLinearMap

/-- The trace inequality in (11), written so that finiteness is intrinsic. -/
def PositiveTraceBound {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → M) : Prop :=
  ∀ H : M, H.PosSemidef →
    (∫⁻ x, ENNReal.ofReal (trace (H * T x * H * T x)) ∂μ) ≤
      ENNReal.ofReal (2 * trace (H^2))

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → Matrix (Fin d) (Fin d) ℝ}

theorem PositiveTraceBound.finite (h : PositiveTraceBound μ T)
    (hm : AEStronglyMeasurable T μ) (hs : ∀ᵐ x ∂μ, (T x).IsHermitian)
    (H : M) (hp : H.PosSemidef) :
    Integrable (fun x => trace (H * T x * H * T x)) μ ∧
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2) := by
  have hn : 0 ≤ᵐ[μ] (fun x => trace (H * T x * H * T x)) := by
    filter_upwards [hs] with x hx
    exact SteinMoments.trace_mixed_nonneg hp hp hx
  have hc : Continuous (fun A : M => trace (H * A * H * A)) :=
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id).matrix_trace
  have ht := hc.comp_aestronglyMeasurable hm
  refine ⟨⟨ht,(hasFiniteIntegral_iff_ofReal hn).mpr ((h H hp).trans_lt
    ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn ht]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h H hp)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hp.pow 2).trace_nonneg))

theorem PositiveTraceBound.memLp (h : PositiveTraceBound μ T)
    (hm : AEStronglyMeasurable T μ) (hs : ∀ᵐ x ∂μ, (T x).IsHermitian) :
    MemLp T 2 μ := by
  apply matrix_memLp_of_trace hm hs
  simpa only [one_mul,mul_one,sq] using (h.finite hm hs 1 PosSemidef.one).1

/-- Combine the literal matrix action in Stein's identity with the
finite positive-test estimate. -/
theorem matrixIBP_of_trace {ν : Measure E} {K : E → M}
    (hm : AEStronglyMeasurable K ν) (hs : ∀ᵐ x ∂ν, (K x).IsHermitian)
    (ht : PositiveTraceBound ν K)
    (h : ∀ v : E, Identity ν id v (fun x => toEuclideanLin (K x) v)) :
    MatrixIBP ν K :=
  matrixIBP_of_symmetric hs (ht.memLp hm hs) h

end ConvexMix.Stein

namespace ConvexMix
open Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- The explicit row theorem can take the trace estimate in its finite
nonnegative-integral form, with no separate L² assumption. -/
theorem SteinInput.of_positive_trace {μ : Measure E} {T : E → M}
    (hm : AEStronglyMeasurable T μ) (hs : ∀ᵐ x ∂μ, (T x).IsHermitian)
    (h : ∀ v : E, Identity μ id v (fun x => toEuclideanLin (T x) v))
    (ht : PositiveTraceBound μ T) : SteinInput μ :=
  ⟨T,ht.memLp hm hs,hs,h,fun H hp => (ht.finite hm hs H hp).2⟩

/-- Both formulations are equivalent, including the degenerate PSD tests. -/
theorem SteinInput.iff_positive_trace {μ : Measure E} :
    SteinInput μ ↔ ∃ T : E → M, AEStronglyMeasurable T μ ∧
      (∀ᵐ x ∂μ, (T x).IsHermitian) ∧
      (∀ v : E, Identity μ id v (fun x => toEuclideanLin (T x) v)) ∧
      PositiveTraceBound μ T := by
  constructor
  · rintro ⟨T,hm,hs,hid,h⟩
    refine ⟨T,hm.aestronglyMeasurable,hs,hid,?_⟩
    intro H hp
    have hn : 0 ≤ᵐ[μ] (fun x => trace (H * T x * H * T x)) := by
      filter_upwards [hs] with x hx
      exact SteinMoments.trace_mixed_nonneg hp hp hx
    have hi : Integrable (fun x => trace (H * T x * H * T x)) μ :=
      (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.integrable_comp
        (((hm.const_mul H).mul_const H).integrable_mul hm)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal (h H hp)
  · rintro ⟨T,hm,hs,hid,ht⟩
    exact SteinInput.of_positive_trace hm hs hid ht

end ConvexMix

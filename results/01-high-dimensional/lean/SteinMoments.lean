import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two matrix estimates in the coupling of two rows

Polarisation at H and its image turns the two-sided trace form bound
into a Hilbert–Schmidt contraction. The matrix absolute value is taken
in the continuous functional calculus. No diagonalising basis depends
on the sample point.
-/

open MeasureTheory Filter Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.SteinMoments

variable {d : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- A mixed trace is nonnegative on the positive cone. -/
theorem trace_mixed_nonneg {P Q U : M} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hu : U.IsHermitian) : 0 ≤ trace (P * U * Q * U) := by
  let S := CFC.sqrt P
  have hs : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg P)).isHermitian.eq
  have he : S * S = P := CFC.sqrt_mul_sqrt_self P hp.nonneg
  have h := ((hq.mul_mul_conjTranspose_same U).conjTranspose_mul_mul_same S).trace_nonneg
  rw [trace_mul_cycle, hs, he, hu.eq] at h
  simpa only [mul_assoc] using h

/-- For a symmetric test H the absolute trace form is dominated by its
value at the positive matrix |H|. -/
theorem trace_form_abs_le {H U : M} (hh : H.IsHermitian) (hu : U.IsHermitian) :
    |trace (H * U * H * U)| ≤ trace (CFC.abs H * U * CFC.abs H * U) := by
  have hp : (CFC.abs H + H).PosSemidef := by
    rw [CFC.abs_add_self H (isHermitian_iff_isSelfAdjoint.mp hh), two_smul]
    exact Matrix.nonneg_iff_posSemidef.mp (add_nonneg (CFC.posPart_nonneg H)
      (CFC.posPart_nonneg H))
  have hn : (CFC.abs H - H).PosSemidef := by
    rw [CFC.abs_sub_self H (isHermitian_iff_isSelfAdjoint.mp hh), two_smul]
    exact Matrix.nonneg_iff_posSemidef.mp (add_nonneg (CFC.negPart_nonneg H)
      (CFC.negPart_nonneg H))
  apply abs_le.mpr
  constructor
  · have h₁ := trace_mixed_nonneg hp hp hu
    have h₂ := trace_mixed_nonneg hn hn hu
    simp only [add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub] at h₁ h₂
    linarith only [h₁,h₂]
  · have h₁ := trace_mixed_nonneg hp hn hu
    have h₂ := trace_mixed_nonneg hn hp hu
    simp only [add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub] at h₁ h₂
    linarith only [h₁,h₂]

private def test (H : M) : M →L[ℝ] ℝ :=
  (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.mul ℝ M H)

private theorem test_integrable {T : X → M} (ht : Integrable T μ) (H : M) :
    Integrable (fun x => trace (H * T x)) μ :=
  (test H).integrable_comp ht

private theorem test_integral {T : X → M} (ht : Integrable T μ) (H : M) :
    (∫ x, trace (H * T x) ∂μ) = trace (H * (∫ x, T x ∂μ)) :=
  (test H).integral_comp_comm ht

private theorem sandwich_integrable {U : X → M} (hu : MemLp U 2 μ) (H : M) :
    Integrable (fun x => U x * H * U x) μ :=
  (hu.mul_const H).integrable_mul hu

private theorem form_integrable {U : X → M} (hu : MemLp U 2 μ) (H : M) :
    Integrable (fun x => trace (H * U x * H * U x)) μ := by
  simpa only [mul_assoc] using test_integrable (sandwich_integrable hu H) H

/-- Matrix form of the centred estimate on all positive tests. -/
theorem centered_form [IsProbabilityMeasure μ] {T : X → M} (hLp : MemLp T 2 μ)
    (hI : (∫ x, T x ∂μ) = 1) {H : M}
    (h : (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2)) :
    (∫ x, trace (H * (T x - 1) * H * (T x - 1)) ∂μ) ≤ trace (H^2) := by
  have he (A : M) : trace (H * (A - 1) * H * (A - 1)) =
      trace (H * A * H * A) - 2 * trace (H^2 * A) + trace (H^2) := by
    simp only [mul_sub,sub_mul,mul_one,trace_sub,sq]
    linarith only [trace_mul_cycle H A H]
  have hi := hLp.integrable (by norm_num)
  have ht := (test_integrable hi (H^2)).const_mul 2
  simp_rw [he]
  rw [integral_add (f := fun x => trace (H * T x * H * T x) - 2 * trace (H^2 * T x))
      ((form_integrable hLp H).sub ht) (integrable_const _),
    integral_sub (form_integrable hLp H) ht, integral_const_mul, test_integral hi,
    hI, mul_one, integral_const, probReal_univ, one_smul]
  linarith only [h]

/-- The positive-test bound implies the two-sided bound for every symmetric test. -/
theorem symmetric_form {U : X → M} (hLp : MemLp U 2 μ)
    (hs : ∀ᵐ x ∂μ, (U x).IsHermitian)
    (h : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * U x * H * U x) ∂μ) ≤ trace (H^2))
    {H : M} (hh : H.IsHermitian) :
    |∫ x, trace (H * U x * H * U x) ∂μ| ≤ trace (H^2) := by
  have hq := h (CFC.abs H) (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg H))
  rw [CFC.abs_sq, Matrix.star_eq_conjTranspose, hh.eq, ← sq] at hq
  refine le_trans (abs_integral_le_integral_abs) (le_trans ?_ hq)
  apply integral_mono_ae (form_integrable hLp H).abs (form_integrable hLp _)
  filter_upwards [hs] with x hx
  exact trace_form_abs_le hh hx

private theorem symmetric_mean {T : X → M} (ht : Integrable T μ)
    (hs : ∀ᵐ x ∂μ, (T x).IsHermitian) : (∫ x, T x ∂μ).IsHermitian := by
  let L : M →L[ℝ] M := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
  change L (∫ x, T x ∂μ) = ∫ x, T x ∂μ
  rw [← L.integral_comp_comm ht]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  exact hx.eq

/-- Self-adjointness of H ↦ E[UHU] in the trace pairing. -/
theorem map_symmetric {U : X → M} (hLp : MemLp U 2 μ) (H B : M) :
    trace (B * (∫ x, U x * H * U x ∂μ)) = trace (H * (∫ x, U x * B * U x ∂μ)) := by
  rw [← test_integral (sandwich_integrable hLp H), ← test_integral (sandwich_integrable hLp B)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simpa only [mul_assoc] using trace_mul_comm (B * U x) (H * U x)

/-- Polarisation at H and B = E[UHU] proves the full Hilbert–Schmidt
contraction without choosing a measurable family of eigenvectors. -/
theorem trace_contraction {U : X → M} (hLp : MemLp U 2 μ)
    (hs : ∀ᵐ x ∂μ, (U x).IsHermitian)
    (h : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * U x * H * U x) ∂μ) ≤ trace (H^2))
    {H : M} (hh : H.IsHermitian) :
    trace ((∫ x, U x * H * U x ∂μ)^2) ≤ trace (H^2) := by
  let B := ∫ x, U x * H * U x ∂μ
  have hb : B.IsHermitian := by
    apply symmetric_mean (sandwich_integrable hLp H)
    filter_upwards [hs] with x hx
    simpa only [hx.eq] using isHermitian_mul_mul_conjTranspose (U x) hh
  have hp := (abs_le.mp (symmetric_form hLp hs h (hh.add hb))).2
  have hn := (abs_le.mp (symmetric_form hLp hs h (hh.sub hb))).1
  have he (A : M) :
      trace ((H+B) * A * (H+B) * A) - trace ((H-B) * A * (H-B) * A) =
        4 * trace (B * (A * H * A)) := by
    have hcyc := trace_mul_comm (H*A) (B*A)
    simp only [add_mul,sub_mul,mul_add,mul_sub,trace_add,trace_sub,mul_assoc] at hcyc ⊢
    linarith only [hcyc]
  have hi : (∫ x, trace ((H+B) * U x * (H+B) * U x) ∂μ) -
      (∫ x, trace ((H-B) * U x * (H-B) * U x) ∂μ) = 4 * trace (B^2) := by
    rw [← integral_sub (form_integrable hLp _) (form_integrable hLp _)]
    simp_rw [he]
    rw [integral_const_mul, test_integral (sandwich_integrable hLp H), sq]
  have ht : trace ((H+B)^2) + trace ((H-B)^2) =
      2 * trace (H^2) + 2 * trace (B^2) := by
    simp only [sq, add_mul, sub_mul, mul_add, mul_sub, trace_add, trace_sub]
    linarith only
  change trace (B^2) ≤ trace (H^2)
  linarith only [hp,hn,hi,ht]

/-- The two matrix estimates in Lemma 5, obtained solely from the second
moment hypothesis on positive tests and E[T] = I. -/
theorem matrix_bounds [IsProbabilityMeasure μ] {T : X → M} (hLp : MemLp T 2 μ)
    (hs : ∀ᵐ x ∂μ, (T x).IsHermitian) (hI : (∫ x, T x ∂μ) = 1)
    (h : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2)) :
    (∫ x, trace ((T x - 1)^2) ∂μ) ≤ (d : ℝ) ∧
      trace ((∫ x, (T x - 1)^2 ∂μ)^2) ≤ (d : ℝ) := by
  let U := fun x => T x - 1
  have hu : MemLp U 2 μ := hLp.sub (memLp_const 1)
  have hsym : ∀ᵐ x ∂μ, (U x).IsHermitian := by
    filter_upwards [hs] with x hx
    exact hx.sub isHermitian_one
  have hb (H : M) (hp : H.PosSemidef) :
      (∫ x, trace (H * U x * H * U x) ∂μ) ≤ trace (H^2) :=
    centered_form hLp hI (h H hp)
  constructor
  · simpa only [sq,one_mul,mul_one,trace_one,Fintype.card_fin,U] using hb 1 PosSemidef.one
  · simpa only [sq,one_mul,mul_one,trace_one,Fintype.card_fin,U] using
      trace_contraction hu hsym hb isHermitian_one

end ConvexMix.SteinMoments

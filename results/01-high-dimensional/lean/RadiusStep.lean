import AnchorTailPrice
import Poincare
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The radial half-exponential estimate in Lemma 7. The exponential can be
tested directly since the underlying sample space is compact. If the test
is differentiable we recover differentiability of the norm by applying the
logarithm. Thus no hypothesis excluding the origin is needed.
-/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.AnchorTail

variable {d : ℕ} {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {Y : X → EuclideanSpace ℝ (Fin d)} {P : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem compact_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem variance_id {f : X → ℝ} (hf : Continuous f) :
    (∫ x, (f x - (∫ y, f y ∂μ))^2 ∂μ) =
      (∫ x, f x^2 ∂μ) - (∫ x, f x ∂μ)^2 := by
  let a := ∫ x, f x ∂μ
  have hi : Integrable (fun x => f x^2) μ := compact_int (hf.pow 2)
  have hj := (compact_int (μ := μ) hf).const_mul (2*a)
  have he (x : X) : (f x-a)^2 = f x^2 - (2*a)*f x + a^2 := by ring
  change (∫ x, (f x-a)^2 ∂μ) = _
  simp_rw [he]
  rw [integral_add (f := fun x => f x^2 - (2*a)*f x) (hi.sub hj) (integrable_const _),
    integral_sub hi hj,integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold a
  ring

theorem radial_mean (hy : Continuous Y) (hi : Geometry.Iso μ Y) :
    (∫ x, ‖Y x‖ ∂μ) ≤ Real.sqrt d := by
  have he (i : Fin d) : (∫ x, (Y x i)^2 ∂μ) = 1 := by
    simpa [EuclideanSpace.inner_single_right,PiLp.norm_single,Real.norm_eq_abs,
      sq_abs] using hi.all_sq (EuclideanSpace.single i 1)
  have hsum : (∫ x, ‖Y x‖^2 ∂μ) = d := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [integral_finsetSum]
    · simp [he]
    · intro i _
      exact compact_int (by fun_prop)
  have hu : 0 ≤ ∫ x, (‖Y x‖ - (∫ y, ‖Y y‖ ∂μ))^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [variance_id hy.norm,hsum] at hu
  exact (Real.le_sqrt (integral_nonneg fun x => norm_nonneg (Y x))
    (Nat.cast_nonneg _)).mpr (sub_nonneg.mp hu)

theorem radial_energy {s : ℝ} (hs : 0 < s) (z : E) :
    ‖fderiv ℝ (fun v : E => Real.exp (s * ‖v‖)) z‖ ≤ s * Real.exp (s * ‖z‖) := by
  by_cases hf : DifferentiableAt ℝ (fun v : E => Real.exp (s * ‖v‖)) z
  · have h : DifferentiableAt ℝ (fun v : E => ‖v‖) z := by
      simpa only [Real.log_exp,inv_mul_cancel_left₀ hs.ne'] using
        (hf.log (Real.exp_ne_zero _)).const_mul s⁻¹
    have hnorm : ‖fderiv ℝ (fun v : E => ‖v‖) z‖ ≤ 1 := by
      simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm)
    rw [((h.hasFDerivAt.const_mul s).exp).fderiv,norm_smul,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg hs.le,mul_comm s (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs.le hnorm) (Real.exp_pos _).le
  · rw [fderiv_zero_of_not_differentiableAt hf,norm_zero]
    positivity

theorem radial_step (hy : Continuous Y) (hp : Poincare μ Y P) (hP : 0 < P)
    (s : ℝ) (hs : 0 < s) :
    (1-P*s^2/4)*(∫ x, Real.exp (s*‖Y x‖) ∂μ) ≤
      (∫ x, Real.exp ((s/2)*‖Y x‖) ∂μ)^2 := by
  let f (v : E) := Real.exp ((s/2)*‖v‖)
  have hl : LocallyLipschitz f := by
    have h : ContDiff ℝ 1 (fun t : ℝ => Real.exp ((s/2)*t)) := by fun_prop
    exact h.locallyLipschitz.comp lipschitzWith_one_norm.locallyLipschitz
  have hc : Continuous (fun x => f (Y x)) := hl.continuous.comp hy
  have hvar := hp.variance hy f hl
  rw [variance_id hc] at hvar
  have hi : Integrable (fun x => f (Y x)^2) μ := compact_int (hc.pow 2)
  have hgrad : ∀ x, ‖fderiv ℝ f (Y x)‖^2 ≤ (s/2)^2 * f (Y x)^2 := by
    intro x
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (radial_energy (by positivity : 0 < s/2) (Y x)) 2
  have hu := integral_mono (Poincare.energy hy hl) (hi.const_mul ((s/2)^2)) hgrad
  rw [integral_const_mul] at hu
  have he (x : X) : Real.exp (s*‖Y x‖) = f (Y x)^2 := by
    unfold f
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  change _ ≤ (∫ x, f (Y x) ∂μ)^2
  linarith only [hvar,mul_le_mul_of_nonneg_left hu hP.le]

end ConvexMix.AnchorTail

import PriceTilt
import ScheduleRows
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The event estimate and the reduction to the ten certified budgets

Use the tangent inequality for the exponential at log(1/p*).
This works even when the actual failure event has probability zero.
The same event is used separately for each row, without independence.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {p L : ℝ}

/-- Event version of the exponential moment estimate. -/
theorem failure_loss (_hE : MeasurableSet E) (hprob : μ.real E ≤ p)
    (hp : 0 < p) (hp' : p < 1/3) (hL : Real.log (1/p) ≤ L)
    {Y : Ω → ℝ} (hY : Integrable Y μ)
    (he : Integrable (fun w => Real.exp (Y w)) μ) (hm : (∫ w, Real.exp (Y w) ∂μ) ≤ 1) :
    (∫ w in E, Y w ∂μ) ≤ p*L := by
  have ht : 1 ≤ Real.log (1/p) := by
    apply (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 1/p)).mpr
    apply Real.exp_one_lt_d9.le.trans
    rw [le_div_iff₀ hp]
    linarith
  have h (w : Ω) : Y w ≤ p * Real.exp (Y w) + (L-1) := by
    have hle := Real.add_one_le_exp (Y w - Real.log (1/p))
    rw [Real.exp_sub, Real.exp_log (by positivity), one_div, div_inv_eq_mul] at hle
    rw [one_div] at hL
    linarith
  have hbound : (∫ w in E, Real.exp (Y w) ∂μ) ≤ 1 :=
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun w => (Real.exp_pos (Y w)).le) he).trans hm
  apply (integral_mono hY.integrableOn
    ((he.integrableOn.const_mul p).add (integrable_const _)) h).trans
  simp only [Pi.add_apply]
  rw [integral_add (he.integrableOn.const_mul p) (integrable_const _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hbound hp.le,
    mul_le_mul_of_nonneg_right hprob (by linarith : 0 ≤ L-1)]

theorem failure_loss_sum (_hE : MeasurableSet E) (hprob : μ.real E ≤ p)
    (hp : 0 < p) (hp' : p < 1/3) (hL : Real.log (1/p) ≤ L)
    {Y : Fin 4 → Ω → ℝ} (hY : ∀ i, Integrable (Y i) μ)
    (he : ∀ i, Integrable (fun w => Real.exp (Y i w)) μ)
    (hm : ∀ i, (∫ w, Real.exp (Y i w) ∂μ) ≤ 1) :
    (∑ i, ∫ w in E, Y i w ∂μ) ≤ 4*p*L := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    failure_loss _hE hprob hp hp' hL (hY i) (he i) (hm i)).trans
  simp
  exact le_of_eq (by ring)

variable {D n d V P F B C u b Q q G R t : ℝ}

theorem sqrt_n (hD : 0 < D) (hn : D ≤ n) (hV : 0 ≤ V) :
    Real.sqrt (V*n) ≤ n * Real.sqrt (V/D) := by
  have hn0 := hD.trans_le hn
  nth_rw 2 [← Real.sqrt_sq hn0.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc,le_div_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg hV hn0.le)]

theorem sqrt_d (hD : 0 < D) (hn : D ≤ n) (hd : d ≤ n) :
    Real.sqrt d ≤ n / Real.sqrt D := by
  apply (Real.sqrt_le_sqrt hd).trans
  rw [le_div_iff₀ (by positivity)]
  have hn0 := hD.trans_le hn
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg n)).trans
  exact (Real.mul_self_sqrt hn0.le).le

set_option maxHeartbeats 800000 in
/-- Budget arithmetic with the actual number t of tilted slots per row.
G includes the eight terminal slots, R is the sum of four event integrals. -/
theorem assemble (hD : 0 < D) (hn : D ≤ n) (hd : d ≤ n)
    (hV : 0 ≤ variance P Q F) (hc : 0 ≤ C) (hf : 0 ≤ F)
    (hu : 0 ≤ u) (hub : u ≤ b) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : 0 < p) (hl : 0 ≤ L)
    (ht : t ≤ F*n/4) (ht' : F*n/4 < t+1)
    (hg : G ≤ 4*C*Real.sqrt (variance P Q F*n)+8) (hr : R ≤ 4*p*L)
    (ha : 0 ≤ -2*t + G + n*0.0001 + q*1.49*(n+4*t*u^2)/2 +
      2.52*Real.sqrt d/0.75 * R) :
    0 ≤ budget P D F C b Q p L := by
  have hn0 := hD.trans_le hn
  have hG := mul_le_mul_of_nonneg_left (sqrt_n hD hn hV) (show 0 ≤ 4*C by positivity)
  have htq : q*(n+4*t*u^2) ≤ p*(n+F*n*b^2) := by
    apply le_trans (b := q*(n+F*n*b^2))
    · apply mul_le_mul_of_nonneg_left _ hq
      apply add_le_add le_rfl
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hu hub 2) (sq_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right hqp (by positivity)
  have hR := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2.52*Real.sqrt d/0.75)
  have hR' := mul_le_mul_of_nonneg_right (sqrt_d hD hn hd) (by positivity : 0 ≤ 4*p*L)
  have h10 : 10 ≤ n * (10/D) := by rw [← mul_div_assoc,le_div_iff₀ hD]; linarith
  have hE : (n / Real.sqrt D) * (4*p*L) =
      n * p * (4*L/Real.sqrt D) := by ring
  rw [hE] at hR'
  apply nonneg_of_mul_nonneg_left _ hn0
  unfold budget
  rw [show 4*2.52*L/(0.75*Real.sqrt D) = (2.52/0.75)*(4*L/Real.sqrt D) by field_simp]
  ring_nf at ha hg hG htq ht' hR hR' h10 ⊢
  linarith only [ha,hg,hG,htq,ht',hR,hR',h10]

end ConvexMix.Price

import RadiusStep
import AnchorTailPrice
import Poincare

/-!
# From dyadic moment control to an explicit radial tail

A pointwise exponential bound initializes a finite induction from an
arbitrarily small dyadic argument. This avoids an infinite product of
normalization factors and keeps the printed constant 30.
-/
open MeasureTheory Filter Set Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.AnchorTail
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {P : ℝ}

private theorem raise_step {M : ℝ → ℝ} {s a : ℝ}
    (hs' : P*s^2/4 < 1) (h0 : 0 ≤ M (s/2))
    (hh : (1-P*s^2/4)*M s ≤ M (s/2)^2)
    (h : (1-P*(s/2)^2/4)^2*M (s/2) ≤ Real.exp ((s/2)*a)) :
    (1-P*s^2/4)^2*M s ≤ Real.exp (s*a) := by
  have h₁ : 1-P*s^2/4 ≤ (1-P*(s/2)^2/4)^4 := by
    have he := one_add_mul_le_pow (show -2 ≤ -(P*(s/2)^2/4) by linarith) 4
    norm_num at he
    rw [sub_eq_add_neg]
    linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h 2
  rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ) * (s/2*a) = s*a by norm_num; ring] at h₂
  calc
    _ ≤ (1-P*s^2/4)*M (s/2)^2 := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by linarith)
    _ ≤ (1-P*(s/2)^2/4)^4*M (s/2)^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = ((1-P*(s/2)^2/4)^2*M (s/2))^2 := by ring
    _ ≤ _ := h₂

private theorem iterate_step {M : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) (hP : 0 < P)
    (hs' : P*s^2/4 < 1) (h0 : ∀ t, 0 ≤ M t)
    (hh : ∀ t, 0 < t → (1-P*t^2/4)*M t ≤ M (t/2)^2)
    (n : ℕ) (h : M (s/2^n) ≤ Real.exp ((s/2^n)*a)) :
    (1-P*s^2/4)^2*M s ≤ Real.exp (s*a) := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero,div_one] at h
    refine (mul_le_of_le_one_left (h0 _) ?_).trans h
    have hh' : 0 ≤ P*s^2/4 := by positivity
    nlinarith
  | succ n ih =>
    have hl : P*(s/2)^2/4 < 1 := by linarith [show 0 ≤ P*s^2 by positivity]
    refine raise_step hs' (h0 _) (hh s hs) (ih (half_pos hs) hl ?_)
    rw [show s/2^(n+1) = (s/2)/2^n by rw [pow_succ]; field_simp] at h
    exact h

private theorem exp_upper {v B : ℝ} (hv : 0 ≤ v) (h : v ≤ B) :
    Real.exp v ≤ Real.exp B * v + 1 := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at ht
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hv]

private theorem pint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dyadic_laplace {r : X → ℝ} (hr : Continuous r) (hr' : ∀ x, 0 ≤ r x)
    {b : ℝ} (hb : (∫ x, r x ∂μ) ≤ b)
    (hP : 0 < P) {s : ℝ} (hs : 0 < s) (hs' : P*s^2/4 < 1)
    (hh : ∀ t : ℝ, 0 < t → (1-P*t^2/4)*(∫ x, Real.exp (t*r x) ∂μ) ≤
      (∫ x, Real.exp ((t/2)*r x) ∂μ)^2) :
    (1-P*s^2/4)^2*(∫ x, Real.exp (s*r x) ∂μ) ≤ Real.exp (s*b) := by
  obtain ⟨B,hB⟩ := (isCompact_range hr).bddAbove
  let t : ℕ → ℝ := fun n => s/2^n
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop s
  have hu : Tendsto (fun n => Real.exp (s*(Real.exp (t n*B)*b))) atTop
      (𝓝 (Real.exp (s*b))) := by
    simpa using ((((ht.mul_const B).rexp.mul_const b).const_mul s).rexp)
  refine ge_of_tendsto hu (Eventually.of_forall fun n => ?_)
  apply iterate_step (M := fun t => ∫ x, Real.exp (t*r x) ∂μ) hs hP hs'
    (fun _ => integral_nonneg fun _ => (Real.exp_pos _).le) hh n
  have htp : 0 < t n := by unfold t; positivity
  have he : (∫ x, Real.exp (t n*r x) ∂μ) ≤
      ∫ x, (Real.exp (t n*B)*t n)*r x + 1 ∂μ := by
    refine integral_mono (pint (by fun_prop)) (pint (by fun_prop)) (fun x => ?_)
    rw [mul_assoc]
    exact exp_upper (mul_nonneg htp.le (hr' _))
      (mul_le_mul_of_nonneg_left (hB (mem_range_self _)) htp.le)
  rw [integral_add ((pint hr).const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at he
  apply he.trans
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  calc
    _ ≤ (Real.exp (t n*B)*t n)*b := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by dsimp [t]; ring


theorem concentration {d : ℕ} {Y : X → EuclideanSpace ℝ (Fin d)}
    (hy : Continuous Y) (hi : Geometry.Iso μ Y) (hp : Poincare μ Y P) (hP : 0 < P) :
    Concentrated μ (fun x => ‖Y x‖) d P := by
  intro v _
  let s := 1.8/Real.sqrt P
  have hs : 0 < s := by unfold s; positivity
  have he : P*s^2/4 = 0.81 := by
    unfold s
    rw [div_pow,Real.sq_sqrt hP.le]
    field_simp
    ring
  have hm := dyadic_laplace hy.norm (fun _ => norm_nonneg _) (radial_mean hy hi)
    hP hs (by linarith : P*s^2/4 < 1) (radial_step hy hp hP)
  rw [he] at hm
  let c := Real.sqrt d
  have hu : (∫ x, Real.exp (s*‖Y x‖) ∂μ) ≤ 30 * Real.exp (s*c) := by
    unfold c
    linarith [Real.exp_pos (s*Real.sqrt d)]
  let M := Real.exp (s*(Real.sqrt d+v))
  have hM : 0 < M := Real.exp_pos _
  have hsub : {x | Real.sqrt d + v < ‖Y x‖} ⊆ {x | M ≤ Real.exp (s*‖Y x‖)} :=
    fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hs.le)
  have hf : Integrable (fun x => Real.exp (s*‖Y x‖)) μ := pint (by fun_prop)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hf M
  apply le_of_mul_le_mul_left _ hM
  refine ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hM.le).trans
    (hmark.trans hu)).trans (le_of_eq ?_)
  unfold M c
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  dsimp [s]
  ring

end ConvexMix.AnchorTail

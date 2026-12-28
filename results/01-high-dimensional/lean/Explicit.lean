import Repair
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-- Before and after a single displacement, y and x bound squared norms. -/
theorem radius_contraction {b r A s x y : ℝ} (hb : 0 < b) (hr : 0 < r) (hx : 0 ≤ x)
    (h : (b-s)^2 + (A-1)*s^2 ≤ r^2)
    (he : y ≤ x/b^2 * ((b-s)^2 + (A-1)*s^2)) :
    y/r^2 ≤ x/b^2 := by
  apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
  exact he.trans (mul_le_mul_of_nonneg_left h (by positivity))

def tilt (u : ℝ) := 4*u^2*(1-u)/(1+u)

private theorem tangent {u t Q : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ 2*t)
    (h : 0 ≤ Q*(1+t) - 4*t^2*(1-t) + (Q+12*t^2-8*t)*(u-t)) :
    tilt u ≤ Q := by
  unfold tilt
  apply (div_le_iff₀ (by linarith : 0 < 1+u)).mpr
  have hp := mul_nonneg (sq_nonneg (u-t)) (by linarith : 0 ≤ u+2*t-1)
  linarith

theorem segments {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (u ≤ 0.65 ∧ tilt u ≤ 0.3607) ∨
    (u ≤ 0.68 ∧ tilt u ≤ 0.3585) ∨
    (u ≤ 0.72 ∧ tilt u ≤ 0.3524) ∨
    (u ≤ 0.80 ∧ tilt u ≤ 0.3376) ∨
    (u ≤ 1 ∧ tilt u ≤ 0.2845) := by
  by_cases h : u ≤ 0.65
  · exact Or.inl ⟨h, tangent (t := 0.618034) hu (by norm_num) (by linarith)⟩
  right
  by_cases i : u ≤ 0.68
  · exact Or.inl ⟨i, tangent (t := 0.65) hu (by norm_num) (by linarith)⟩
  right
  by_cases j : u ≤ 0.72
  · exact Or.inl ⟨j, tangent (t := 0.68) hu (by norm_num) (by linarith)⟩
  right
  by_cases k : u ≤ 0.80
  · exact Or.inl ⟨k, tangent (t := 0.72) hu (by norm_num) (by linarith)⟩
  exact Or.inr ⟨hu', tangent (t := 0.8) hu (by norm_num) (by linarith)⟩

def variance (P Q F : ℝ) : ℝ := 0.35 + P*Q*F/4

def budget (P D F C b Q p L : ℝ) : ℝ :=
  -F/2 + 4*C*Real.sqrt (variance P Q F / D) + 10/D + 0.0001 +
  p*(1.49*(1+F*b^2)/2 + 4*2.52*L/(0.75*Real.sqrt D))

def Certified (P D F C B b Q p L margin : ℝ) : Prop :=
  4*variance P Q F*D/B^2 ≤ p ∧ 0 < p ∧ p < 1/3 ∧ Real.log (1/p) ≤ L ∧
  budget P D F C b Q p L < -margin

def partialExp (x : ℝ) := ∑ i ∈ Finset.range 6, (x/32)^i / i.factorial

private theorem certify {P D F C B b Q p L margin : ℝ} (x y : ℝ)
    (hp : 0 < p) (hp' : p < 1/3) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hs : 4*variance P Q F*D/B^2 ≤ p)
    (he : 1/p ≤ (partialExp L)^32)
    (hx : 0 ≤ x ∧ variance P Q F / D ≤ x^2)
    (hy : 0 ≤ y ∧ 1/D ≤ y^2)
    (hb : -F/2 + 4*C*x + 10/D + 0.0001 +
      p*(1.49*(1+F*b^2)/2 + 4*2.52*L/0.75*y) < -margin) :
    Certified P D F C B b Q p L margin := by
  refine ⟨hs, hp, hp', ?_, ?_⟩
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h0 : 0 ≤ partialExp L := by
      unfold partialExp
      exact Finset.sum_nonneg fun i _ => by positivity
    have h1 := pow_le_pow_left₀ h0 (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ L/32) 6) 32
    rw [← Real.exp_nat_mul, show (↑(32:ℕ) : ℝ) * (L/32) = L by norm_num; ring] at h1
    exact he.trans h1
  · have hy' := Real.sqrt_le_iff.mpr hy
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one] at hy'
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr hx)
      (by positivity : 0 ≤ 4*C)
    have h2 := mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ p * (4*2.52*L/0.75))
    unfold budget
    rw [show 4*2.52*L/(0.75*Real.sqrt D) = 4*2.52*L/0.75*(1/Real.sqrt D) by
      rw [div_mul_eq_div_div]; ring]
    linarith

set_option maxHeartbeats 2000000

theorem row14_1 : Certified 14 9000 0.27 1.8127 673.9 0.65 0.3607 0.05477 2.905 0.00209 := by
  apply certify 0.0087614149 0.0105409257 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]

theorem row14_2 : Certified 14 9000 0.27 1.8127 673.9 0.68 0.3585 0.05461 2.908 0.00209 := by
  apply certify 0.0087482222 0.0105409257 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row14_3 : Certified 14 9000 0.27 1.8127 673.9 0.72 0.3524 0.05415 2.916 0.00209 := by
  apply certify 0.0087115378 0.0105409257 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row14_4 : Certified 14 9000 0.27 1.8127 673.9 0.80 0.3376 0.05304 2.937 0.00209 := by
  apply certify 0.0086218845 0.0105409257 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row14_5 : Certified 14 9000 0.27 1.8127 673.9 1 0.2845 0.04906 3.015 0.00209 := by
  apply certify 0.0082922489 0.0105409257 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row25_1 : Certified 25 14000 0.24 1.8654 992.7 0.65 0.3607 0.05064 2.984 0.00089 := by
  apply certify 0.0079778713 0.0084515427 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row25_2 : Certified 25 14000 0.24 1.8654 992.7 0.68 0.3585 0.05045 2.987 0.00089 := by
  apply certify 0.0079630846 0.0084515427 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row25_3 : Certified 25 14000 0.24 1.8654 992.7 0.72 0.3524 0.04993 2.998 0.00089 := by
  apply certify 0.0079219407 0.0084515427 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row25_4 : Certified 25 14000 0.24 1.8654 992.7 0.80 0.3376 0.04867 3.023 0.00089 := by
  apply certify 0.0078212167 0.0084515427 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]
theorem row25_5 : Certified 25 14000 0.24 1.8654 992.7 1 0.2845 0.04415 3.121 0.00089 := by
  apply certify 0.0074486338 0.0084515427 <;>
    norm_num [variance, partialExp, Finset.sum_range_succ, Nat.factorial]

/-- External analytic step in the explicit argument. From nonexistence of a
balanced law, separation and the four-row construction must produce a price
satisfying this inequality, uniformly over the stated upper bounds. -/
def PriceStep {X : Type*} [MeasurableSpace X] {d : ℕ} (c : Fin d → X → ℝ)
    (μ : Measure X) (P D F C B : ℝ) : Prop :=
  ∀ n, d+1 ≤ n → n ≤ 2*d+1 → ¬ Mix c n μ →
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∀ b Q p L : ℝ, u ≤ b → b ≤ 1 → tilt u ≤ Q →
      Q ≤ 0.3607 → 4*variance P Q F*D/B^2 ≤ p → 0 < p → p < 1/3 →
      Real.log (1/p) ≤ L → 0 ≤ budget P D F C b Q p L

private theorem noPrice {P D F C B margin u : ℝ}
    (h : ∀ b Q p L : ℝ, u ≤ b → b ≤ 1 → tilt u ≤ Q →
      Q ≤ 0.3607 → 4*variance P Q F*D/B^2 ≤ p → 0 < p → p < 1/3 →
      Real.log (1/p) ≤ L → 0 ≤ budget P D F C b Q p L)
    {b Q p L : ℝ} (hrow : Certified P D F C B b Q p L margin)
    (hu : u ≤ b ∧ tilt u ≤ Q) (hb : b ≤ 1) (hQ : Q ≤ 0.3607) (hm : 0 ≤ margin) :
    False := by
  obtain ⟨hs,hp,hp',hL,hc⟩ := hrow
  linarith [h b Q p L hu.1 hb hu.2 hQ hs hp hp' hL]


theorem explicit9000 {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (c : Fin d → X → ℝ) (μ : Measure X)
    (hd : 9000 ≤ d) (step : 9000 ≤ d → PriceStep c μ 14 9000 0.27 1.8127 673.9) (hn : d+1 ≤ n) :
    Mix c n μ := by
  apply all_lengths _ hn
  intro k h₁ h₂
  by_contra h
  obtain ⟨u, hu, hu', price⟩ := step hd k h₁ h₂ h
  rcases segments hu hu' with a|a|a|a|a
  · exact noPrice price row14_1 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row14_2 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row14_3 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row14_4 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row14_5 a (by norm_num) (by norm_num) (by norm_num)

theorem explicit14000 {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (c : Fin d → X → ℝ) (μ : Measure X)
    (hd : 14000 ≤ d) (step : 14000 ≤ d → PriceStep c μ 25 14000 0.24 1.8654 992.7) (hn : d+1 ≤ n) :
    Mix c n μ := by
  apply all_lengths _ hn
  intro k h₁ h₂
  by_contra h
  obtain ⟨u, hu, hu', price⟩ := step hd k h₁ h₂ h
  rcases segments hu hu' with a|a|a|a|a
  · exact noPrice price row25_1 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row25_2 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row25_3 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row25_4 a (by norm_num) (by norm_num) (by norm_num)
  · exact noPrice price row25_5 a (by norm_num) (by norm_num) (by norm_num)
end ConvexMix

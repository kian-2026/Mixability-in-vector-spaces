import SteinRotation

/-! A C² minorant of the positive part with derivative between zero and one. -/
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

def ramp (ε x : ℝ) : ℝ := (max x 0)^3 / (max x 0 + ε)^2
def ramp' (ε x : ℝ) : ℝ := (max x 0)^2 * (max x 0 + 3*ε) / (max x 0 + ε)^3
private def second (ε x : ℝ) : ℝ := 6*ε^2*max x 0 / (max x 0 + ε)^4

theorem ramp'_zero {ε x : ℝ} (hx : x ≤ 0) : ramp' ε x = 0 := by simp [ramp',hx]

private theorem clipped {g : ℝ → ℝ} {x : ℝ} (h₀ : HasDerivAt g 0 0)
    {a : ℝ} (h : HasDerivAt g a (max x 0)) :
    HasDerivAt (fun t => g (max t 0)) a x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le] at h
    rw [h.unique h₀]
    refine (hasDerivAt_const x (g 0)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · subst x
    rw [max_self] at h
    rw [h.unique h₀,← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    exact ((hasDerivAt_const 0 (g 0)).hasDerivWithinAt.congr
      (fun y hy => by simp [max_eq_right (show y ≤ 0 from hy)]) (by simp)).union
        (h₀.hasDerivWithinAt.congr (fun y hy => by simp [max_eq_left (show 0 ≤ y from hy)]) (by simp))
  · rw [max_eq_left hx.le] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left (le_of_lt hy)]

theorem ramp_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) : HasDerivAt (ramp ε) (ramp' ε x) x := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun z => z^3/(z+ε)^2)
      (t^2*(t+3*ε)/(t+ε)^3) t := by
    have hn : 0 < t+ε := by positivity
    convert ((hasDerivAt_id' t).fun_pow 3).div
      (((hasDerivAt_id' t).add_const ε).fun_pow 2) (by positivity) using 1
    all_goals field_simp
    ring
  exact clipped (g := fun z => z^3/(z+ε)^2) (by simpa using hd 0 le_rfl)
    (hd (max x 0) (le_max_right _ _))

private theorem second_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (ramp' ε) (second ε x) x := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun z => z^2*(z+3*ε)/(z+ε)^3)
      (6*ε^2*t/(t+ε)^4) t := by
    have hn : 0 < t+ε := by positivity
    have h := hasDerivAt_id' t
    convert ((h.fun_pow 2).mul (h.add_const (3*ε))).div
      ((h.add_const ε).fun_pow 3) (by positivity) using 1
    simp only [Pi.mul_apply]
    all_goals field_simp
    ring
  exact clipped (g := fun z => z^2*(z+3*ε)/(z+ε)^3) (by simpa using hd 0 le_rfl)
    (hd (max x 0) (le_max_right _ _))

theorem ramp'_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (ramp' ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (second_deriv hε x).differentiableAt,?_⟩
  rw [show deriv (ramp' ε) = second ε from funext fun x => (second_deriv hε x).deriv]
  unfold second
  exact (continuous_const.mul (continuous_id'.max continuous_const)).div
    (((continuous_id'.max continuous_const).add continuous_const).pow 4)
    (fun x => by have := le_max_right x (0:ℝ); positivity)

theorem ramp'_range {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ ramp' ε x ∧ ramp' ε x ≤ 1 := by
  have ht := le_max_right x (0:ℝ)
  unfold ramp'
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [mul_nonneg ht (sq_nonneg ε),show 0 ≤ ε^3 by positivity]

theorem ramp_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    max x 0 - 2*ε ≤ ramp ε x ∧ ramp ε x ≤ max x 0 := by
  have ht := le_max_right x (0:ℝ)
  unfold ramp
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [mul_nonneg ht (sq_nonneg ε),
    mul_nonneg (sq_nonneg (max x 0)) hε.le,show 0 ≤ ε^3 by positivity]
end ConvexMix.Stein

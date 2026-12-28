import Cheeger
import PointMoments
import CrossMoves
open MeasureTheory ProbabilityTheory Metric Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group
variable {a H ψ : ℝ} {d m : ℕ}

def shiftError : ℝ := 4*32768 / (1/128:ℝ)^3

def shiftSize (a H : ℝ) := (16*32768 / (a*(1/128:ℝ)^3))^2 * H

theorem reserve (hd : 32768 ≤ d) :
    0 < d / 16384 ∧ d / 16384 ≤ d ∧
    (d:ℝ) ≤ 32768 * ((d/16384:ℕ):ℝ) := by
  refine ⟨by omega, by omega, ?_⟩
  exact_mod_cast (show d ≤ 32768 * (d/16384) by omega)

theorem radius_frac (hd : 1 ≤ d) (hm : 0 < m) (hl : (d:ℝ) ≤ 32768*m)
    (i : ℕ) : radius d i / m ≤ 32768 * (d:ℝ)^(-(1/8:ℝ)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hu : radius d i ≤ (d:ℝ)^(-(1/8:ℝ)) * (d:ℝ) := by
    rw [← Real.rpow_add_one hd0.ne']
    apply Real.rpow_le_rpow_of_exponent_le hd'
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
  apply hu.trans
  calc
    _ ≤ (d:ℝ)^(-(1/8:ℝ)) * (32768*m) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

theorem eventual_reserve (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop, ∀ i : ℕ,
      8 * (radius d i / ((d/16384:ℕ):ℝ)) ≤ a*(1/128:ℝ)^3 := by
  have h := (rate_zero (8*32768)).eventually_le_const
    (show 0 < a*(1/128:ℝ)^3 by positivity)
  filter_upwards [eventually_ge_atTop 32768,h] with d hd ht
  intro i
  obtain ⟨hp,_,hl⟩ := reserve hd
  unfold rate at ht
  linarith [radius_frac (by omega : 1 ≤ d) hp hl i,
    show 0 ≤ 2 * Real.sqrt (8*32768) / (d:ℝ)^2 by positivity]

theorem shift_bounds (hd : 1 ≤ d) (hm : 0 < m) (hl : (d:ℝ) ≤ 32768*m)
    (ha : 0 < a) (hψ : 0 < ψ) (hc : ψ^2 ≤ H * Real.log (2*d)) (i : ℕ) :
    4*(radius d i / m)/(1/128:ℝ)^3 ≤ shiftError * (d:ℝ)^(-(1/8:ℝ)) ∧
    (2*(8*ψ*(radius d i / m)/(a*(1/128:ℝ)^3)))^2 ≤
      shiftSize a H * Real.log (2*d) * radius d i ^ 2 / (d:ℝ)^2 := by
  have hr : 0 < radius d i := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · unfold shiftError
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [radius_frac hd hm hl i]) (by positivity)
  · have he : radius d i / m ≤ 32768 * radius d i / (d:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hl hr.le]
    let F := 16*32768 / (a*(1/128:ℝ)^3)
    have hf : 0 < F := by unfold F; positivity
    calc
      _ ≤ (2*(8*ψ*(32768 * radius d i / (d:ℝ))/(a*(1/128:ℝ)^3)))^2 := by gcongr
      _ = F^2 * ψ^2 * radius d i ^ 2 / (d:ℝ)^2 := by unfold F; ring
      _ ≤ F^2 * (H * Real.log (2*d)) * radius d i ^ 2 / (d:ℝ)^2 := by gcongr
      _ = _ := by unfold F shiftSize; ring
end ConvexMix.Group

namespace ConvexMix.Body
open ConvexMix.Group
variable {d m : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
variable {a b H ψ C : ℝ} {t : Measure K.K} [IsProbabilityMeasure t]

/-- The kernel may be chosen before the target in the opposite group is known. -/
def Kernels (t : Measure K.K) (m : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, i < 8 → ∃ δ r : ℝ, δ ≤ C*(d:ℝ)^(-(1/8:ℝ)) ∧
    (2*r)^2 ≤ C*Real.log (2*d) * radius d i ^ 2 / (d:ℝ)^2 ∧
    ∃ W : Kernel ((closedBall (0:E) (radius d i / m)) × K.K) K.K,
      IsMarkovKernel W ∧ ∀ w, OneMove K.uniform t (K.white L) δ r w.val
        (t.compProd (W.comap (Prod.mk w) measurable_prodMk_left))

theorem supply_kernels (hd : 1 ≤ d) (hm : 0 < m) (hl : (d:ℝ) ≤ 32768*m)
    (ha : 0 < a) (hψ : 0 < ψ) (hc : ψ^2 ≤ H * Real.log (2*d))
    (hs : ∀ i : ℕ, 8*(radius d i / m) ≤ a*(1/128:ℝ)^3)
    (h₁ : shiftError ≤ C) (h₂ : shiftSize a H ≤ C)
    (iso : Geometry.Iso K.uniform (K.white L))
    (cheeg : Shift.Cheeger K.uniform (K.white L) ψ) (ht : Band K.uniform a b t) :
    K.Kernels L t m C := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hi : Function.Injective (K.white L) :=
    fun _ _ h => Subtype.ext (sub_left_inj.mp (L.injective h))
  have hlog : 0 ≤ Real.log (2*d) := Real.log_nonneg (by
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  intro i _
  have hr : 0 < radius d i := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hδ,hR⟩ := shift_bounds hd hm hl ha hψ hc i
  refine ⟨_,_,hδ.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),hR.trans ?_,?_⟩
  · gcongr
  · exact oneMove_kernel hf hi (K.centered_chart L K.center) ha hψ (by norm_num)
      (by positivity) (hs i) (Shift.cheeger_expansion hf hψ (by positivity) cheeg)
      ht (K.caps_iso L iso (BM.all_volumes d))

/-- There are 1020 distinct correction branches and sixteen terminal slots. -/
theorem slots_exist {n : ℕ} (hd : 32768 ≤ d) (hn : d ≤ n) :
    ∃ l : ℕ, Nonempty (Fin n ≃ Slot (d/16384) l) := by
  have hb : Fintype.card Branch = 1020 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    decide
  refine ⟨n - (16+1020*(d/16384)), ⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hb]
  omega
end ConvexMix.Body

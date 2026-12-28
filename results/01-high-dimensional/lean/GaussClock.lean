import DensityTransport
import ScheduleGaussian

/-! Time change by the length of the interpolating curve. -/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Stein
open Schedule.Gaussian
variable {d : ℕ} {l : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def lengthG (l : ℝ) := ∫ s in (0:ℝ)..1, speed l s
def clock (l t : ℝ) := (∫ s in (0:ℝ)..t, speed l s) / lengthG l
def clockRate (l t : ℝ) := speed l t / lengthG l

theorem vel_pos (hl : 2000 ≤ l) (s : ℝ) : 0 < speed l s := by
  have hs := mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg s)
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

theorem lengthG_pos (hl : 2000 ≤ l) : 0 < lengthG l :=
  intervalIntegral.integral_pos zero_lt_one (speed_cont hl).continuousOn
    (fun x _ => (vel_pos hl x).le) ⟨0,⟨le_rfl,zero_le_one⟩,vel_pos hl _⟩

theorem clock_pos (hl : 2000 ≤ l) (t : ℝ) : 0 < clockRate l t :=
  div_pos (vel_pos hl t) (lengthG_pos hl)

theorem clock_deriv (hl : 2000 ≤ l) (t : ℝ) :
    HasStrictDerivAt (clock l) (clockRate l t) t :=
  ((speed_cont hl).integral_hasStrictDerivAt 0 t).div_const _

theorem clock_zero (l : ℝ) : clock l 0 = 0 := by simp [clock]
theorem clock_one (hl : 2000 ≤ l) : clock l 1 = 1 :=
  div_self (lengthG_pos hl).ne'

theorem clock_inside (hl : 2000 ≤ l) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    clock l t ∈ Ioo (0:ℝ) 1 := by
  have h : StrictMono (clock l) := strictMono_of_deriv_pos fun x => by
    rw [(clock_deriv hl x).hasDerivAt.deriv]
    exact clock_pos hl x
  exact ⟨(clock_zero l) ▸ h ht.1, (clock_one hl) ▸ h ht.2⟩

def moving (F : Potential d) (l s : ℝ) (p : E × E) := F.φ (clock l s) (path s p)

def movingD (F : Potential d) (l s : ℝ) (p : E × E) :=
  clockRate l s * F.dt (clock l s) (path s p) +
    ∑ i, ⟪tangent s p,axis i⟫ * F.dx (clock l s) i (path s p)

/-- Apply the potential's derivative formula at the new time by the
one-dimensional inverse function theorem. -/
theorem moving_deriv (hl : 2000 ≤ l) (F : Potential d) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (p : E × E) :
    HasDerivAt (fun r => moving F l r p) (movingD F l s p) s := by
  have hd := clock_deriv hl s
  have hp := (clock_pos hl s).ne'
  let f := hd.localInverse _ _ _ hp
  have he : ∀ᶠ x in 𝓝 s, f (clock l x) = x := hd.eventually_left_inverse hp
  have he0 := he.self_of_nhds
  have ht : HasDerivAt (fun r => path r p) (tangent s p) (f (clock l s)) := by
    rw [he0]
    exact tangent_spec hs p
  have hf : HasDerivAt f (clockRate l s)⁻¹ (clock l s) := (hd.to_localInverse hp).hasDerivAt
  have h := (F.along _ (clock_inside hl hs) _ _ (ht.scomp _ hf)).comp s hd.hasDerivAt
  simp only [Function.comp_apply,he0,real_inner_smul_left] at h
  have heq : movingD F l s p =
      (F.dt (clock l s) (path s p) + ∑ i,
        (clockRate l s)⁻¹*⟪tangent s p,axis i⟫*F.dx (clock l s) i (path s p)) *
        clockRate l s := by
    unfold movingD
    rw [add_mul, Finset.sum_mul,mul_comm (clockRate l s)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [heq]
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with x hx
  simp only [Function.comp_apply,hx,moving]
end ConvexMix.Stein

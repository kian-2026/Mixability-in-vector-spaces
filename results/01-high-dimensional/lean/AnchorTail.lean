import MainAsymptotic
import Explicit

/-!
Numeric part of Lemma 7. Work directly on the entire prescribed dimension
ranges, using one exponential tangent and one Taylor term. This avoids a
derivative argument at the two endpoints of the table.
-/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.AnchorTail

def Range (d : ℕ) (P : ℝ) := (9000 ≤ d ∧ P = 14) ∨ (14000 ≤ d ∧ P = 25)
def exponent (d : ℕ) (P : ℝ) := 0.9 * Real.sqrt ((d:ℝ)/P)
def small (d : ℕ) (P : ℝ) := Real.sqrt d * Real.exp (-exponent d P)
def deep (d : ℕ) := (d:ℝ)^15 * Real.exp (-((d:ℝ)/5))
def cover (d : ℕ) := (d:ℝ)^15 * (60/(d:ℝ))^d

variable {d : ℕ} {P : ℝ}

theorem Range.dim (h : Range d P) : 9000 ≤ d := by rcases h with h|h <;> omega
theorem Range.consts (h : Range d P) : 0 < P ∧ P ≤ 25 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem exponent_ge (h : Range d P) : 21 ≤ exponent d P := by
  have he : (70/3:ℝ)^2 ≤ d/P := by
    rcases h with ⟨hd,rfl⟩|⟨hd,rfl⟩
    · have hh : (9000:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    · have hh : (14000:ℝ) ≤ d := by exact_mod_cast hd
      linarith
  have hp := h.consts.1
  have hs := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 70/3) (by positivity)).mpr he
  unfold exponent
  linarith

theorem exp21 : 1250000000 ≤ Real.exp 21 := by
  have h : 2.715 ≤ Real.exp 1 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hh := pow_le_pow_left₀ (by norm_num) h 21
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

/-- The same scalar controls both moderate-radius contributions. -/
theorem small_le (h : Range d P) : small d P ≤ 0.000000094 := by
  let t := exponent d P
  have ht : 21 ≤ t := exponent_ge h
  have hp := h.consts.1
  have hs : Real.sqrt P ≤ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [h.consts.2]⟩
  have hs' : 0.9*Real.sqrt d ≤ 5*t := by
    have he : t*Real.sqrt P = 0.9*Real.sqrt d := by
      unfold t exponent
      rw [Real.sqrt_div (by positivity)]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ t by linarith)]
  have hlt : 1250000000*(t/21) ≤ Real.exp t := by
    calc
      _ ≤ Real.exp 21 * Real.exp (t-21) :=
        mul_le_mul exp21 (by linarith [Real.add_one_le_exp (t-21)]) (by linarith)
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  change Real.sqrt d * Real.exp (-t) ≤ _
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos t)]
  linarith

theorem deep_le (hd : 9000 ≤ d) : deep d ≤ 0.000000001 := by
  have h : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hh := Real.pow_div_factorial_le_exp ((d:ℝ)/5) (by positivity) 40
  have he : (d:ℝ)^15 * 9000^25 ≤ (d:ℝ)^40 := by
    rw [show 40 = 15+25 by decide,pow_add]
    gcongr
  unfold deep
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  norm_num [Nat.factorial] at hh
  linarith only [hh,he,show 0 ≤ (d:ℝ)^15 by positivity]

theorem cover_le (hd : 9000 ≤ d) : cover d ≤ 0.000000001 := by
  have h : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hx : 60/(d:ℝ) ≤ 1 := (div_le_iff₀ hd₀).mpr (by linarith)
  have hh := pow_le_pow_of_le_one (by positivity) hx (show 40 ≤ d by omega)
  unfold cover
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [div_pow]
  have he : (d:ℝ)^15 * 9000^25 ≤ (d:ℝ)^40 := by
    rw [show 40 = 15+25 by decide,pow_add]
    gcongr
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he,show 0 ≤ (d:ℝ)^15 by positivity]

/-- Exactly the right side of formula (24). -/
theorem formula24 (h : Range d P) :
    120*Real.sqrt d*Real.exp (-(0.9*Real.sqrt ((d:ℝ)/P))) +
      64.8*d*Real.exp (-(1.8*Real.sqrt ((d:ℝ)/P))) +
      1.08*(d:ℝ)^15*(30*Real.exp (-((d:ℝ)/5))+4*(60/(d:ℝ))^d) < 0.000012 := by
  have hs := small_le h
  have hs₂ := pow_le_pow_left₀ (by unfold small; positivity) hs 2
  unfold small exponent at hs hs₂
  rw [mul_pow,Real.sq_sqrt (by positivity),sq,← Real.exp_add,
    show -(0.9*Real.sqrt ((d:ℝ)/P)) + -(0.9*Real.sqrt ((d:ℝ)/P)) =
      -(1.8*Real.sqrt ((d:ℝ)/P)) by ring] at hs₂
  have hd := deep_le h.dim
  have hc := cover_le h.dim
  unfold deep at hd
  unfold cover at hc
  linarith only [hs,hs₂,hd,hc]

end ConvexMix.AnchorTail

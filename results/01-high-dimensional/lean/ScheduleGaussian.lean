import Explicit
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Sections 5 and 9. The Gaussian interpolation length integral is bounded
directly, including its discretization. The $L^2$ velocity estimate and
transport theorem leading to that integral are separate analytic steps.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule.Gaussian

def speed (l s : ℝ) :=
  Real.sqrt ((2*l*s^2 + 2*(1-s^2)) / (2*l*s^2 + (l+1)*(1-s^2)))

private theorem den {l : ℝ} (hl : 2000 ≤ l) (s : ℝ) :
    0 < 2*l*s^2 + (l+1)*(1-s^2) := by
  linarith [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg s)]

theorem speed_cont {l : ℝ} (hl : 2000 ≤ l) : Continuous (speed l) := by
  unfold speed
  exact Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop)
    (fun s => (den hl s).ne'))

theorem speed_le {l s t : ℝ} (hl : 2000 ≤ l) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    speed l s ≤ speed 2000 t := by
  apply le_trans (b := speed 2000 s)
  · apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (den hl s) (den le_rfl s)).mpr
    have hx : 0 ≤ 1-s^2 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hx]
  · apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (den le_rfl s) (den le_rfl t)).mpr
    linarith only [pow_le_pow_left₀ hs hst 2]

def bound (i : ℕ) :=
  Nat.sqrt ((2*512^2+3998*i^2)*1000000000000^2/(2001*512^2+1999*i^2))+1

def sums : ℕ → ℕ
  | 0 => 0
  | n+1 => sums n + bound (n+1)

-- The exact sum in units of 10⁻¹².
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem sum512 : sums 512 = 301170799589646 := by decide +kernel

private theorem cap (i : ℕ) :
    speed 2000 ((i:ℝ)/512) ≤ (bound i:ℝ)/1000000000000 := by
  have h : (2*512^2+3998*i^2)*1000000000000^2 <
      bound i * bound i * (2001*512^2+1999*i^2) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_sqrt _)
  have h' : (2*512^2+3998*(i:ℝ)^2)*1000000000000^2 <
      (bound i:ℝ) * bound i * (2001*512^2+1999*(i:ℝ)^2) := by exact_mod_cast h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(div_le_iff₀ (den le_rfl _)).mpr ?_⟩
  linarith only [h']

def endpoint (i : ℕ) := (i:ℝ)/512

private theorem comparison (n : ℕ) :
    ∑ i ∈ Finset.range n, speed 2000 (endpoint (i+1))/512 ≤
    (sums n:ℝ)/1000000000000/512 := by
  induction n with
  | zero => simp [sums]
  | succ m ih =>
    rw [Finset.sum_range_succ,sums,Nat.cast_add,add_div,add_div]
    exact add_le_add ih (div_le_div_of_nonneg_right (cap (m+1)) (by norm_num))

theorem right_sum : ∑ i ∈ Finset.range 512, speed 2000 (endpoint (i+1))/512 < 0.588225 := by
  apply (comparison 512).trans_lt
  rw [sum512]
  norm_num

theorem length_bound {l : ℝ} (hl : 2000 ≤ l) :
    (∫ s in (0:ℝ)..1, speed l s) < 0.588225 := by
  have hc := speed_cont hl
  have hi : ∀ k < 512, IntervalIntegrable (speed l) volume (endpoint k) (endpoint (k+1)) :=
    fun _ _ => hc.intervalIntegrable _ _
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show endpoint 0 = 0 by norm_num [endpoint],show endpoint 512 = 1 by norm_num [endpoint]] at he
  rw [← he]
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) right_sum
  intro i hi'
  have hi₁ : endpoint i ≤ endpoint (i+1) := by unfold endpoint; gcongr; omega
  have hi₂ : endpoint (i+1) ≤ 1 := by
    have h : ((i+1:ℕ):ℝ) ≤ 512 := by
      exact_mod_cast (show i+1 ≤ 512 from Finset.mem_range.mp hi')
    unfold endpoint
    linarith
  have hsub : ∀ x ∈ Icc (endpoint i) (endpoint (i+1)), speed l x ≤ speed 2000 (endpoint (i+1)) :=
    fun _ hx => speed_le hl ((show 0 ≤ endpoint i from div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans hx.1)
      hx.2 hi₂
  have hb := intervalIntegral.integral_mono_on (g := fun _ => speed 2000 (endpoint (i+1)))
    hi₁ (hi i (Finset.mem_range.mp hi')) intervalIntegrable_const hsub
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show endpoint (i+1) - endpoint i = 1/512 by unfold endpoint; push_cast; ring] at hb
  exact hb.trans_eq (by ring)

theorem length_bound59 {l : ℝ} (hl : 2000 ≤ l) :
    (∫ s in (0:ℝ)..1, speed l s) < 0.59 :=
  (length_bound hl).trans (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A deterministic Hilbert-space identity. In the application the Hilbert space
is the space of square-integrable vectors on the common coupling space. -/
theorem row_identity (X Y G : E) {x y d : ℝ} (hG : ‖G‖^2 = d)
    (hX : ‖X‖^2 = x^2 * d) (hY : ‖Y‖^2 = y^2 * d) :
    x*y*‖X+Y‖^2 + x*y*‖(X-x • G)-(Y+y • G)‖^2 =
    x*y*(x-y)^2*d + y*(x+y)*‖X-x • G‖^2 + x*(x+y)*‖Y+y • G‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_sub_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm Y G,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hX,hY,hG]
  ring

private theorem gap {l k : ℝ} (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |l-k| ≤ 1) :
    2000 ≤ Real.sqrt l*Real.sqrt k ∧
    (Real.sqrt l-Real.sqrt k)^2 ≤ 1/(4*2000) := by
  have hl₀ : 0 ≤ l := by linarith
  have hk₀ : 0 ≤ k := by linarith
  have hxy : 2000 ≤ Real.sqrt l*Real.sqrt k := by
    rw [← Real.sqrt_mul hl₀]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hx := Real.sq_sqrt hl₀
  have hy := Real.sq_sqrt hk₀
  have hs : 4*2000 ≤ (Real.sqrt l+Real.sqrt k)^2 := by linarith
  have he : (Real.sqrt l-Real.sqrt k)^2*(Real.sqrt l+Real.sqrt k)^2 ≤ 1^2 := by
    rw [← mul_pow, show (Real.sqrt l-Real.sqrt k)*(Real.sqrt l+Real.sqrt k) = (Real.sqrt l)^2-(Real.sqrt k)^2 by ring, hx, hy, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  exact ⟨hxy, by linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.sqrt l-Real.sqrt k))]⟩

/-- The last implication in Lemma 5, for unequal row lengths as well.
The two individual approximation errors can be dependent. -/
theorem two_rows (X Y G : E) {l k d : ℝ} (hl : 2000 ≤ l) (hk : 2000 ≤ k)
    (hdiff : |l-k| ≤ 1) (hG : ‖G‖^2 = d)
    (hX : ‖X‖^2 = l*d) (hY : ‖Y‖^2 = k*d)
    (eX : ‖X-Real.sqrt l • G‖^2 ≤ 0.59^2*d) (eY : ‖Y+Real.sqrt k • G‖^2 ≤ 0.59^2*d) :
    ‖X+Y‖^2/4 ≤ 0.35*d := by
  let x := Real.sqrt l
  let y := Real.sqrt k
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hy : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 ≤ d := hG ▸ sq_nonneg _
  have ht := row_identity X Y G (x := x) (y := y) hG
    (by rw [show x^2 = l from Real.sq_sqrt (by linarith),hX])
    (by rw [show y^2 = k from Real.sq_sqrt (by linarith),hY])
  have hx' := mul_le_mul_of_nonneg_left eX (show 0 ≤ y*(x+y) by positivity)
  have hy' := mul_le_mul_of_nonneg_left eY (show 0 ≤ x*(x+y) by positivity)
  have hcost : x*y*‖X+Y‖^2 ≤ x*y*(x-y)^2*d + (x+y)^2*(0.59^2*d) := by
    have h0 : 0 ≤ x*y*‖(X-x • G)-(Y+y • G)‖^2 := by positivity
    linarith only [ht,hx',hy',h0]
  obtain ⟨hxy, hg⟩ := gap hl hk hdiff
  have hs : (x+y)^2 ≤ (4+1/(4*2000^2))*(x*y) := by linarith only [hxy,hg]
  apply le_of_mul_le_mul_left _ (show 0 < x*y by positivity)
  linarith only [hcost, mul_le_mul_of_nonneg_right hg (show 0 ≤ x*y*d by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 0.59^2*d by positivity),
    show 0 ≤ x*y*d by positivity]

end ConvexMix.Schedule.Gaussian

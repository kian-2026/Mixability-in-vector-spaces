import Probability
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group


/-! A dimension-free 64th moment estimate for sums of independent centered
bounded Hilbert-space variables. We use a finite power remainder and
independence of a fresh summand from the previous sum. This avoids a
formal expansion over partitions of 64 places. -/

/-- An elementary second-order remainder. The coefficient (n+1)^2
is deliberately larger than the binomial coefficient. -/
theorem power_remainder {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ham : a ≤ m) (hbm : b ≤ m) (n : ℕ) :
    a^(n+2) - b^(n+2) - ((n:ℝ)+2)*b^(n+1)*(a-b) ≤
    ((n:ℝ)+1)^2 * m^n * (a-b)^2 := by
  have hm := ha.trans ham
  induction n with
  | zero => norm_num; exact le_of_eq (by ring)
  | succ n ih =>
    have hi : 0 ≤ (n:ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 := mul_le_mul_of_nonneg_right ham
      (show 0 ≤ ((n:ℝ)+1)^2 * m^n * (a-b)^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbm (n+1))
        (show 0 ≤ (n:ℝ)+2 by positivity)) (sq_nonneg (a-b))
    have h4 := mul_le_mul_of_nonneg_right (show 0 ≤ (n:ℝ)+1 by positivity)
      (show 0 ≤ m^(n+1)*(a-b)^2 by positivity)
    push_cast
    simp only [pow_succ] at h1 h3 h4 ⊢
    linarith only [h1,h2,h3,h4]

def incrementConstant : ℝ := 32 + 31^2 * 4^30 * 9

theorem incrementConstant_pos : 0 < incrementConstant := by
  unfold incrementConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The only term which is first order in y is a centered inner product. -/
theorem increment64 (x y : E) :
    ‖x+y‖^64 ≤ ‖x‖^64 + 64*⟪‖x‖^62 • x,y⟫ +
      incrementConstant * (‖x‖^62 * ‖y‖^2 + ‖y‖^64) := by
  let m := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ m := le_max_left _ _
  have hy : ‖y‖ ≤ m := le_max_right _ _
  have hm := (norm_nonneg x).trans hx
  have hm' : ‖x+y‖ ≤ 2*m := (norm_add_le x y).trans (by linarith)
  have hx' : ‖x‖ ≤ 2*m := by linarith
  have he := power_remainder (sq_nonneg ‖x+y‖) (sq_nonneg ‖x‖)
    (pow_le_pow_left₀ (norm_nonneg _) hm' 2)
    (pow_le_pow_left₀ (norm_nonneg _) hx' 2) 30
  have hd : |‖x+y‖^2 - ‖x‖^2| ≤ 3*m*‖y‖ := by
    rw [norm_add_sq_real, show ‖x‖^2 + 2*⟪x,y⟫ + ‖y‖^2 - ‖x‖^2 =
      2*⟪x,y⟫ + ‖y‖^2 by ring]
    calc
      _ ≤ |2*⟪x,y⟫| + |‖y‖^2| := abs_add_le _ _
      _ ≤ 3*m*‖y‖ := by
        rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_of_nonneg (sq_nonneg ‖y‖)]
        nlinarith [abs_real_inner_le_norm x y, mul_le_mul_of_nonneg_right hx (norm_nonneg y),
          mul_le_mul_of_nonneg_right hy (norm_nonneg y)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq
  have hu : m^62 ≤ ‖x‖^62 + ‖y‖^62 := by
    cases le_total ‖x‖ ‖y‖ with
    | inl h => dsimp [m]; rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    | inr h => dsimp [m]; rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hrem := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ (31:ℝ)^2 * ((2*m)^2)^30 by positivity)
  have hi := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (31:ℝ)^2 * 4^30 * 9 * ‖y‖^2 by positivity)
  have hxy := congrArg (fun t : ℝ => 32*‖x‖^62 * t) (norm_add_sq_real x y)
  rw [real_inner_smul_left]
  unfold incrementConstant
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at he
  linarith only [he,hrem,hi,hxy,show 0 ≤ ‖y‖^64 by positivity]


variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → E} {ι : Type*} {V : ι → Ω → E}

def BoundedSample (P : Measure Ω) (X : Ω → E) : Prop :=
  Measurable X ∧ ∃ M : ℝ, ∀ᵐ w ∂P, ‖X w‖ ≤ M

omit [CompleteSpace E] [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
theorem BoundedSample.add (hx : BoundedSample P X) (hy : BoundedSample P Y) :
    BoundedSample P (X+Y) := by
  obtain ⟨a,M,ha⟩ := hx
  obtain ⟨b,N,hb⟩ := hy
  refine ⟨a.add b,M+N,?_⟩
  filter_upwards [ha,hb] with w h1 h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

omit [CompleteSpace E] [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
theorem BoundedSample.sum (h : ∀ i, BoundedSample P (V i)) (s : Finset ι) :
    BoundedSample P (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨measurable_const, 0, Eventually.of_forall (fun _ => by simp)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

omit [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem BoundedSample.pow_int (hx : BoundedSample P X) (k : ℕ) :
    Integrable (fun w => ‖X w‖^k) P := by
  obtain ⟨a,M,ha⟩ := hx
  refine Integrable.of_bound (a.norm.pow_const k).aestronglyMeasurable (M^k) ?_
  filter_upwards [ha] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw _

omit [CompleteSpace E] in
theorem BoundedSample.scaled_int (hx : BoundedSample P X) (k : ℕ) :
    Integrable (fun w => ‖X w‖^k • X w) P := by
  obtain ⟨a,M,ha⟩ := hx
  refine Integrable.of_bound ((a.norm.pow_const k).smul a).aestronglyMeasurable (M^(k+1)) ?_
  filter_upwards [ha] with w hw
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_succ]
  exact pow_le_pow_left₀ (norm_nonneg _) hw _

def mom (P : Measure Ω) (X : Ω → E) (k : ℕ) : ℝ := ∫ w, ‖X w‖^k ∂P

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
theorem mom_nonneg (P : Measure Ω) (X : Ω → E) (k : ℕ) : 0 ≤ mom P X k :=
  integral_nonneg (fun _w => pow_nonneg (norm_nonneg _) _)

/-- Each fresh vector has zero mean. Its 64th moment and second moment
are the only data needed in the induction. -/
theorem increment_expectation (hx : BoundedSample P X) (hy : BoundedSample P Y)
    (hxy : IndepFun X Y P) (hz : (∫ w, Y w ∂P) = 0) :
    mom P (X+Y) 64 ≤ mom P X 64 +
      incrementConstant * (mom P X 62 * mom P Y 2 + mom P Y 64) := by
  let Z := fun w => ‖X w‖^62 • X w
  have hi : IndepFun Z Y P :=
    hxy.comp (φ := fun x : E => ‖x‖^62 • x) (ψ := id)
      (by fun_prop) measurable_id
  have hxi : Integrable Z P := hx.scaled_int 62
  have hyi : Integrable Y P := by
    simpa using hy.scaled_int 0
  have hb : Integrable (fun w => ⟪Z w,Y w⟫) P :=
    hi.integrable_bilin hxi hyi (innerSL ℝ)
  have hzero : (∫ w, ⟪Z w,Y w⟫ ∂P) = 0 := by
    have hh := hi.integral_bilin hxi hyi (innerSL ℝ)
    rw [hz, map_zero] at hh
    exact hh
  have hind : IndepFun (fun w => ‖X w‖^62) (fun w => ‖Y w‖^2) P :=
    hxy.comp (φ := fun x : E => ‖x‖^62) (ψ := fun y : E => ‖y‖^2)
      (by fun_prop) (by fun_prop)
  have hmul : Integrable (fun w => ‖X w‖^62 * ‖Y w‖^2) P :=
    hind.integrable_mul (hx.pow_int 62) (hy.pow_int 2)
  have hm := hind.integral_fun_mul_eq_mul_integral
    (hx.pow_int 62).aestronglyMeasurable (hy.pow_int 2).aestronglyMeasurable
  have he := integral_mono ((hx.add hy).pow_int 64)
    (((hx.pow_int 64).add (hb.const_mul 64)).add
      ((hmul.add (hy.pow_int 64)).const_mul incrementConstant))
    (fun w => increment64 (X w) (Y w))
  rw [integral_add' ((hx.pow_int 64).add (hb.const_mul 64))
    ((hmul.add (hy.pow_int 64)).const_mul incrementConstant),
    integral_add' (hx.pow_int 64) (hb.const_mul 64), integral_const_mul,
    hzero, mul_zero, add_zero, integral_const_mul, integral_add' hmul (hy.pow_int 64), hm] at he
  exact he


omit [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem lower_moment {R : ℝ} (hR : 0 < R) (hx : BoundedSample P X)
    (h64 : mom P X 64 ≤ R^64) : mom P X 62 ≤ 2*R^62 := by
  have hdet (w : Ω) : R^2 * ‖X w‖^62 ≤ R^64 + ‖X w‖^64 := by
    rcases le_total ‖X w‖ R with h|h
    · calc
        _ ≤ R^2 * R^62 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h _) (sq_nonneg _)
        _ = R^64 := by ring
        _ ≤ _ := le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    · calc
        _ ≤ ‖X w‖^2 * ‖X w‖^62 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hR.le h _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖X w‖^64 := by ring
        _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hR.le _)
  have hi := integral_mono ((hx.pow_int 62).const_mul (R^2))
    ((integrable_const (R^64)).add (hx.pow_int 64)) hdet
  rw [integral_const_mul, integral_add' (integrable_const _) (hx.pow_int 64),
    integral_const,probReal_univ,one_smul] at hi
  apply (mul_le_mul_iff_right₀ (pow_pos hR 2)).mp
  unfold mom at *
  linarith only [hi,h64]

/-- A partial sum stays inside the same moment budget whenever the two
input sums fit the chosen scale. This is induction on the actual set of
independent terms; it does not require identical distributions. -/
theorem budget_induction (hV : ∀ i, BoundedSample P (V i))
    (hI : iIndepFun V P) (h0 : ∀ i, (∫ w, V i w ∂P) = 0)
    {R : ℝ} (hR : 0 < R) (s : Finset ι)
    (h2 : 4*incrementConstant * ∑ i ∈ s, mom P (V i) 2 ≤ R^2)
    (h64 : 2*incrementConstant * ∑ i ∈ s, mom P (V i) 64 ≤ R^64) :
    mom P (∑ i ∈ s, V i) 64 ≤
      incrementConstant *
      (2*R^62 * (∑ i ∈ s, mom P (V i) 2) + ∑ i ∈ s, mom P (V i) 64) ∧
    mom P (∑ i ∈ s, V i) 64 ≤ R^64 := by
  classical
  have hk := incrementConstant_pos
  have hdom : ∀ t : Finset ι,
      4*incrementConstant * (∑ i ∈ t, mom P (V i) 2) ≤ R^2 →
      2*incrementConstant * (∑ i ∈ t, mom P (V i) 64) ≤ R^64 →
      incrementConstant *
      (2*R^62 * (∑ i ∈ t, mom P (V i) 2) + ∑ i ∈ t, mom P (V i) 64) ≤ R^64 := by
    intro t h₂ h₆₄
    have hm := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hR.le 62)
    linarith only [hm,h₆₄]
  induction s using Finset.induction_on with
  | empty =>
    simp [mom, pow_nonneg hR.le]
  | @insert i s hi ih =>
    have hs2 : 4*incrementConstant * (∑ j ∈ s, mom P (V j) 2) ≤ R^2 := by
      rw [Finset.sum_insert hi] at h2
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mom_nonneg P (V i) 2)) (by positivity)) h2
    have hs64 : 2*incrementConstant * (∑ j ∈ s, mom P (V j) 64) ≤ R^64 := by
      rw [Finset.sum_insert hi] at h64
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mom_nonneg P (V i) 64)) (by positivity)) h64
    obtain ⟨hprev,hbudget⟩ := ih hs2 hs64
    suffices h : mom P (∑ j ∈ insert i s, V j) 64 ≤ incrementConstant *
        (2*R^62 * (∑ j ∈ insert i s, mom P (V j) 2) +
          ∑ j ∈ insert i s, mom P (V j) 64) from
      ⟨h,h.trans (hdom _ h2 h64)⟩
    have hx := BoundedSample.sum hV s
    have hind := hI.indepFun_finsetSum_of_notMem (fun j => (hV j).1) hi
    have step := increment_expectation hx (hV i) hind (h0 i)
    have hlow := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lower_moment hR hx hbudget)
        (mom_nonneg P (V i) 2)) hk.le
    rw [Finset.sum_insert hi, add_comm (V i), Finset.sum_insert hi, Finset.sum_insert hi]
    linarith only [hprev,step,hlow]

/-- A Rosenthal bound with an explicit, dimension-free constant.
The two budgets v and m can be chosen as deterministic upper bounds. -/
theorem rosenthal64 (hV : ∀ i, BoundedSample P (V i))
    (hI : iIndepFun V P) (h0 : ∀ i, (∫ w, V i w ∂P) = 0) (s : Finset ι)
    {v m : ℝ} (hv : 0 < v)
    (h2 : (∑ i ∈ s, mom P (V i) 2) ≤ v)
    (h64 : (∑ i ∈ s, mom P (V i) 64) ≤ m) :
    Moment P (∑ i ∈ s, V i)
      ((4*incrementConstant*v)^32 + 2*incrementConstant*m) := by
  have hk := incrementConstant_pos
  have hm : 0 ≤ m := (Finset.sum_nonneg fun i _ => mom_nonneg P (V i) 64).trans h64
  let B := (4*incrementConstant*v)^32 + 2*incrementConstant*m
  have hb : 0 < B := by dsimp [B]; positivity
  let R := B^(1/64:ℝ)
  have hr : 0 < R := Real.rpow_pos_of_pos hb _
  have hp : R^64 = B := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hb.le, show (1/64:ℝ) * ↑(64:ℕ) = 1 by norm_num,
      Real.rpow_one]
  have hr2 : 4*incrementConstant*v ≤ R^2 := by
    by_contra! hn
    have hx := pow_lt_pow_left₀ hn (sq_nonneg R) (by decide : (32:ℕ) ≠ 0)
    rw [← pow_mul,show 2*32 = (64:ℕ) by decide,hp] at hx
    exact not_lt_of_ge (le_add_of_nonneg_right
      (show 0 ≤ 2*incrementConstant*m by positivity)) hx
  have hu : 4*incrementConstant * (∑ i ∈ s, mom P (V i) 2) ≤ R^2 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hr2
  have ht : 2*incrementConstant * (∑ i ∈ s, mom P (V i) 64) ≤ R^64 := by
    rw [hp]
    exact (mul_le_mul_of_nonneg_left h64 (show 0 ≤ 2*incrementConstant by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  exact ⟨(BoundedSample.sum hV s).pow_int 64,
    (budget_induction hV hI h0 hr s hu ht).2.trans hp.le⟩


/-- An aggregate bound by the number of terms times a common local bound. -/
theorem sum_cap {L B : ℝ} {a : ι → ℝ} (s : Finset ι) (hs : (s.card:ℝ) ≤ L)
    (hB : 0 ≤ B) (h : ∀ i ∈ s, a i ≤ B) : (∑ i ∈ s, a i) ≤ L*B := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hB

def initialFactor (K : ℝ) :=
  (4*incrementConstant*K^2)^32 + 2*incrementConstant*K^2

theorem initialFactor_pos {K : ℝ} (hk : 0 < K) : 0 < initialFactor K := by
  have := incrementConstant_pos
  unfold initialFactor
  positivity

/-- One of the 512 groups. Each summand is a coupled pair of blocks
(or a single leftover point). Inputs are individual moment bounds. -/
theorem initial64 {D K : ℝ} (hD : 1 ≤ D) (hK : 0 < K)
    (hV : ∀ i, BoundedSample P (V i)) (hI : iIndepFun V P)
    (h0 : ∀ i, (∫ w, V i w ∂P) = 0) (s : Finset ι)
    (hs : (s.card:ℝ) ≤ K*D^(1/2:ℝ))
    (h2 : ∀ i ∈ s, mom P (V i) 2 ≤ K*D*Real.log (2*D))
    (h64 : ∀ i ∈ s, mom P (V i) 64 ≤ K*D^48) :
    Moment P (∑ i ∈ s, V i)
      (initialFactor K * (D^48 * (Real.log (2*D)^32 + D^(1/2:ℝ)))) := by
  have hd : 0 < D := by linarith
  have hl : 0 < Real.log (2*D) := Real.log_pos (by linarith)
  have hsum2 := sum_cap s hs (by positivity) h2
  have hsum64 := sum_cap s hs (by positivity) h64
  obtain ⟨hint,hm⟩ := rosenthal64 hV hI h0 s (by positivity) hsum2 hsum64
  refine ⟨hint,hm.trans ?_⟩
  have hr : (D^(1/2:ℝ))^32 = D^16 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast D 16]
    congr 1
    norm_num
  have hi := incrementConstant_pos
  have hnon : 0 ≤ (4*incrementConstant*K^2)^32*D^48*D^(1/2:ℝ) +
      2*incrementConstant*K^2*D^48*Real.log (2*D)^32 := by positivity
  unfold initialFactor
  simp only [mul_pow, hr]
  linarith only [hnon]

/-- The energy scale of a correction after subtracting its conditional
mean. A bound on the squared displacement implies both moments used below. -/
def correctionFactor (K : ℝ) :=
  ((4*incrementConstant)^32 + 2*incrementConstant)*K^32

theorem correctionFactor_pos {K : ℝ} (hk : 0 < K) : 0 < correctionFactor K := by
  have := incrementConstant_pos
  unfold correctionFactor
  positivity

theorem correction64 {D K : ℝ} (hD : 1 ≤ D) (hK : 0 < K) (i : ℕ)
    (hV : ∀ j, BoundedSample P (V j)) (hI : iIndepFun V P)
    (h0 : ∀ j, (∫ w, V j w ∂P) = 0) (s : Finset ι)
    (hs : (s.card:ℝ) ≤ D)
    (hstep : ∀ j ∈ s, ∀ᵐ w ∂P,
      ‖V j w‖^2 ≤ K*Real.log (2*D) * radius D i ^ 2 / D^2) :
    Moment P (∑ j ∈ s, V j)
      (correctionFactor K * (Real.log (2*D)^32 * radius D i ^ 64 / D^32)) := by
  have hd : 0 < D := by linarith
  have hl : 0 < Real.log (2*D) := Real.log_pos (by linarith)
  have hr : 0 < radius D i := Real.rpow_pos_of_pos hd _
  let H := K*Real.log (2*D) * radius D i ^ 2 / D^2
  have hh : 0 < H := by dsimp [H]; positivity
  have hv (j : ι) (hj : j ∈ s) : mom P (V j) 2 ≤ H := by
    have hn := integral_mono_ae ((hV j).pow_int 2) (integrable_const H) (hstep j hj)
    rwa [integral_const,probReal_univ,one_smul] at hn
  have hm (j : ι) (hj : j ∈ s) : mom P (V j) 64 ≤ H^32 := by
    have hb : (fun w => ‖V j w‖^64) ≤ᵐ[P] fun _ => H^32 := by
      filter_upwards [hstep j hj] with w hw
      exact (show ‖V j w‖^64 = (‖V j w‖^2)^32 by ring).le.trans
        (pow_le_pow_left₀ (sq_nonneg _) hw 32)
    have hn := integral_mono_ae ((hV j).pow_int 64) (integrable_const _) hb
    rwa [integral_const,probReal_univ,one_smul] at hn
  have hsum2 := sum_cap s hs hh.le hv
  have hsum64 : (∑ j ∈ s, mom P (V j) 64) ≤ (D*H)^32 := by
    refine (sum_cap s hs (by positivity) hm).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hD (show 1 ≤ 32 by decide)) (by positivity)
  obtain ⟨hint,he⟩ := rosenthal64 hV hI h0 s (by positivity) hsum2 hsum64
  refine ⟨hint,he.trans (le_of_eq ?_)⟩
  unfold correctionFactor H
  field_simp


/-- Local paired-block hypotheses, prior to the 64th moment estimate
of the initial group. -/
def InitialBlocks (P : Measure Ω) (Y : Ω → E) (D K : ℝ) : Prop :=
  ∃ (l : ℕ) (V : Fin l → Ω → E),
    Y = ∑ j, V j ∧ (∀ j, BoundedSample P (V j)) ∧
    iIndepFun V P ∧ (∀ j, (∫ w, V j w ∂P) = 0) ∧
    (l:ℝ) ≤ K*D^(1/2:ℝ) ∧
    (∀ j, mom P (V j) 2 ≤ K*D*Real.log (2*D)) ∧
    ∀ j, mom P (V j) 64 ≤ K*D^48

/-- Disintegration over the opposite group's original samples. Equality of
integrals for every integrable test is enough, without a specified target space. -/
def Disintegrates (P : Measure Ω) (Q : Ω → Measure Ω) : Prop :=
  ∀ f : Ω → ℝ, Integrable f P →
    Integrable (fun w => ∫ u, f u ∂(Q w)) P ∧
    (∫ u, f u ∂P) = ∫ w, (∫ u, f u ∂(Q w)) ∂P

/-- The error is a sum of fresh centered bounded displacements conditional
on the opposite group. No conditional moment of their sum is assumed. -/
def FreshMoves (P : Measure Ω) (Y : Ω → E) (D K : ℝ) (i : ℕ) : Prop :=
  ∃ (l : ℕ) (V : Fin l → Ω → E) (Q : Ω → Measure Ω),
    Y = ∑ j, V j ∧ (l:ℝ) ≤ D ∧ BoundedSample P Y ∧ Disintegrates P Q ∧
    ∀ᵐ w ∂P, IsProbabilityMeasure (Q w) ∧ (∀ j, BoundedSample (Q w) (V j)) ∧
      iIndepFun V (Q w) ∧ (∀ j, (∫ u, V j u ∂Q w) = 0) ∧
      ∀ j, ∀ᵐ u ∂Q w,
        ‖V j u‖^2 ≤ K*Real.log (2*D) * radius D i ^ 2 / D^2

theorem InitialBlocks.bound {D K C : ℝ} (hD : 1 ≤ D) (hK : 0 < K)
    (hC : initialFactor K ≤ C) (h : InitialBlocks P Y D K) :
    Moment P Y (C * (D^48 * (Real.log (2*D)^32 + D^(1/2:ℝ)))) := by
  obtain ⟨l,V,rfl,hV,hi,hz,hl,h₂,h₆₄⟩ := h
  have hs : (Finset.univ.card (α := Fin l) : ℝ) ≤ K*D^(1/2:ℝ) := by simpa using hl
  obtain ⟨hint,hm⟩ := initial64 hD hK hV hi hz Finset.univ hs
    (fun j _ => h₂ j) (fun j _ => h₆₄ j)
  have hd : 0 < D := by linarith
  exact ⟨hint,hm.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

theorem FreshMoves.bound {D K C : ℝ} {i : ℕ} (hD : 1 ≤ D) (hK : 0 < K)
    (hC : correctionFactor K ≤ C) (h : FreshMoves P Y D K i) :
    Moment P Y (C * (Real.log (2*D)^32 * radius D i ^ 64 / D^32)) := by
  obtain ⟨l,V,Q,rfl,hl,hb,hQ,hcond⟩ := h
  have hs : (Finset.univ.card (α := Fin l) : ℝ) ≤ D := by simpa using hl
  refine ⟨hb.pow_int 64,?_⟩
  obtain ⟨hint,he⟩ := hQ _ (hb.pow_int 64)
  rw [he]
  have hd : 0 < D := by linarith
  let M := C * (Real.log (2*D)^32 * radius D i ^ 64 / D^32)
  calc
    _ ≤ ∫ _ : Ω, M ∂P := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [hcond] with w hw
      obtain ⟨hp,hV,hi,hz,hstep⟩ := hw
      exact (correction64 hD hK i hV hi hz Finset.univ hs (fun j _ => hstep j)).2.trans
        (mul_le_mul_of_nonneg_right hC (by positivity))
    _ = _ := by simp [M]

variable {d : ℕ}

/-- One terminal draw. A measurable inner region with mass at least
(1-r)^d is always accepted. The proposal has density at most K.
The bound uses only containment, so the proposal may be translated by
a random vector determined before the draw. -/
def SafeRegion (P : Measure Ω) (J : Set Ω) (d : ℕ) (K : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (M : Measure Z) (A : Set Z) (Y : Ω → Z),
    IsProbabilityMeasure M ∧ MeasurableSet A ∧ Measurable Y ∧ J ⊆ Y ⁻¹' Aᶜ ∧
      (1 - radius d 8)^d ≤ M.real A ∧ P.real (Y ⁻¹' Aᶜ) ≤ K * M.real Aᶜ

theorem SafeRegion.bound {J : Set Ω} {K C : ℝ}
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hc : K ≤ C)
    (h : SafeRegion P J d K) :
    P.real J ≤ C * d * radius d 8 := by
  obtain ⟨Z,mZ,M,A,Y,hM,hA,_,hs,hm,he⟩ := h
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr : radius d 8 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  have hr' : 0 ≤ radius d 8 := Real.rpow_nonneg (by positivity) _
  have h1 := one_add_mul_le_pow (show -2 ≤ -radius d 8 by linarith) d
  rw [← sub_eq_add_neg] at h1
  rw [probReal_compl_eq_one_sub (μ := M) hA] at he
  calc
    _ ≤ P.real (Y ⁻¹' Aᶜ) := measureReal_mono hs
    _ ≤ K * (1 - M.real A) := he
    _ ≤ K * (d * radius d 8) := mul_le_mul_of_nonneg_left (by linarith) hK
    _ ≤ C * d * radius d 8 := by rw [← mul_assoc]; gcongr

/-- Each rejection has its own safe region under the conditional law. -/
def TerminalTrials (P : Measure Ω) (J : Fin 8 → Set Ω) (d : ℕ) (K : ℝ) : Prop :=
  ∃ Q : Ω → Measure Ω,
    Integrable (fun w => (Q w).real (⋂ i, J i)) P ∧
    P.real (⋂ i, J i) = ∫ w, (Q w).real (⋂ i, J i) ∂P ∧
    ∀ᵐ w ∂P, iIndepSet J (Q w) ∧ ∀ j, SafeRegion (Q w) (J j) d K

omit [IsProbabilityMeasure P] in
theorem TerminalTrials.fresh {J : Fin 8 → Set Ω} {K C : ℝ}
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hc : K ≤ C)
    (h : TerminalTrials P J d K) : Fresh P J (C * d * radius d 8) := by
  obtain ⟨Q,hi,he,hq⟩ := h
  refine ⟨Q,hi,he,?_⟩
  filter_upwards [hq] with w hw
  have := hw.1.isProbabilityMeasure
  exact ⟨hw.1, fun j => (hw.2 j).bound hd hK hc⟩


end ConvexMix.Group

namespace ConvexMix

def groupFactor (K : ℝ) := K + Group.initialFactor K + Group.correctionFactor K

theorem groupFactor_pos {K : ℝ} (hk : 0 < K) : 0 < groupFactor K :=
  add_pos (add_pos hk (Group.initialFactor_pos hk)) (Group.correctionFactor_pos hk)

theorem le_groupFactor {K : ℝ} (hk : 0 < K) : K ≤ groupFactor K := by
  unfold groupFactor
  linarith [Group.initialFactor_pos hk,Group.correctionFactor_pos hk]

namespace Group

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} {K : ℝ} {X : Type*} [MeasurableSpace X]

/-- This is upstream of Tree. All group and correction moments are derived
from their summands, and rejection estimates are derived from safe regions. -/
structure FreshTree (P : Measure Ω) (d : ℕ) (K : ℝ) where
  S : ℕ → ℕ → Ω → Space d
  U : ℕ → ℕ → Bool → Ω → Space d
  initial : ∀ j < width 0, InitialBlocks P (S 0 j) d K
  cross : ∀ i < 8, ∀ j < width (i+1), ∀ b : Bool,
    FreshMoves P (fun w => U i j b w - aim (radius d i)
      (S i (if b then 2*j else 2*j+1) w)) d K i
  update : ∀ i < 8, ∀ j < width (i+1), ∀ w,
    S (i+1) j w = S i (2*j) w + S i (2*j+1) w + U i j false w + U i j true w
  missed : Bool → Fin 8 → Set Ω
  trials : ∀ b, TerminalTrials P (missed b) d K
  finalMove : Bool → Ω → Space d
  final_eq : ∀ b w, w ∉ (⋂ i, missed b i) →
    finalMove b w = aim (radius d 8) (S 8 (if b then 0 else 1) w)

def FreshTree.total (T : FreshTree P d K) (w : Ω) :=
  T.S 8 0 w + T.S 8 1 w + T.finalMove false w + T.finalMove true w

def FreshTree.toTree [IsProbabilityMeasure P] (T : FreshTree P d K)
    (hk : 0 < K) (hd : 1 ≤ d) : Tree P (Space d) d (groupFactor K) where
  S := T.S
  U := T.U
  init64 := fun j hj => (T.initial j hj).bound (by exact_mod_cast hd) hk
    (by unfold groupFactor; linarith [correctionFactor_pos hk])
  cross64 := fun i hi j hj b => (T.cross i hi j hj b).bound (by exact_mod_cast hd) hk
    (by unfold groupFactor; linarith [initialFactor_pos hk])
  update := T.update
  missed := T.missed
  trials := fun b => (T.trials b).fresh hd hk.le (le_groupFactor hk)
  finalMove := T.finalMove
  final_eq := T.final_eq

theorem PositionBounds.enlarge {μ t : Measure X} {Y : Ω → Fin n → X}
    (h : PositionBounds P Y μ t d K) (hk : 0 < K) :
    PositionBounds P Y μ t d (groupFactor K) := by
  obtain ⟨B,hB,ho,ht⟩ := h
  refine ⟨B,hB,?_,?_⟩
  · intro j hj s hs
    exact (ho j hj s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_groupFactor hk) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      measureReal_nonneg)
  · intro j hj s hs
    exact (ht j hj s hs).trans (mul_le_mul_of_nonneg_right (le_groupFactor hk) measureReal_nonneg)

end Group

variable {d n : ℕ} {X : Type*} [MeasurableSpace X] {c : Fin d → X → ℝ}
    {μ : Measure X} {a b K : ℝ}

/-- Local hypotheses before summing the independent blocks. -/
def FreshSampler (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b K : ℝ) : Prop :=
  2*b ≤ K ∧
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → Fin n → X)
      (T : Group.FreshTree P d K), IsProbabilityMeasure P ∧ Measurable Y ∧
        (∃ L : (Fin d → ℝ) ≃L[ℝ] Group.Space d,
          ∀ w, L (fun j => ∑ i, c j (Y w i)) = T.total w) ∧
        Group.PositionBounds P Y μ t d K

theorem fresh_to_grouped (hk : 0 < K) (hd : 1 ≤ d) (hs : FreshSampler c n μ a b K) :
    GroupedSampler c n μ a b (groupFactor K) := by
  refine ⟨hs.1.trans (le_groupFactor hk), ?_⟩
  intro t ht hct bt
  obtain ⟨Ω,mΩ,P,Y,T,hP,hY,hacc,hpos⟩ := hs.2 t ht hct bt
  exact ⟨Ω,mΩ,P,Y,T.toTree hk hd,hP,hY,hacc,hpos.enlarge hk⟩

theorem blockEstimate_of_fresh (hK : 0 < K) (hd : 2 ≤ d) (hn : d ≤ n)
    (hlog : Real.log (2 * (d:ℝ)) ^ (32:ℕ) ≤ (d:ℝ)^2)
    (hc : Regular c) (hs : FreshSampler c n μ a b K) :
    BlockEstimate c n μ a b (blockConstant (groupFactor K)) :=
  blockEstimate_of_grouped (groupFactor_pos hK) hd hn hlog hc
    (fresh_to_grouped hK (by omega) hs)

end ConvexMix

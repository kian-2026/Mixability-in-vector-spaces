import Explicit

/-!
The finite certificate for the correction schedule in Sections 6 and 9.
A chain is read backwards, from the terminal radius to the initial radius.
Its last index is the exact sum of density charges, not a floating point bound.
-/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

def Kernel (a k : ℝ) : Prop :=
  (a = 1.482 ∧ k = 1.482) ∨ (a = 6.3 ∧ k = 1.04) ∨ (a = 1.5 ∧ k = 1.5)

def coef (P k z : ℝ) := 4*P*k^2/(1+Real.sqrt (1-z))^2

/-- A single use of (15) with the radius constraint (18). -/
def Step (P r b c : ℝ) : Prop :=
  0 < r ∧ r ≤ b ∧ ∃ a k s z : ℝ,
    Kernel a k ∧ 0 ≤ s ∧ a*s ≤ z ∧ z ≤ 1 ∧ c = a*s ∧
    (b-s)^2+(coef P k z-1)*s^2 ≤ r^2

inductive Chain (P : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | nil {r} (hr : 0 < r) : Chain P 0 r r 0
  | cons {n t r b c H} (st : Step P t r c) (tail : Chain P n r b H) :
      Chain P (n+1) t b (c+H)

variable {P r t b c h : ℝ} {n m : ℕ}

theorem Chain.trans (x : Chain P n t r c) (y : Chain P m r b h) :
    Chain P (n+m) t b (c+h) := by
  induction x with
  | nil _ => simpa using y
  | cons st _ ih =>
    rw [Nat.succ_add, add_assoc]
    exact .cons st (ih y)

theorem Chain.single (st : Step P r b c) : Chain P 1 r b c := by
  simpa using Chain.cons st (.nil (lt_of_lt_of_le st.1 st.2.1))

/-- Both certificate stages use this rational lower enclosure for the square root. -/
theorem coef_upper {k z w : ℝ} (hp : 0 ≤ P) (hw : 0 ≤ w) (hs : w^2 ≤ 1-z) :
    coef P k z ≤ 4*P*k^2/(1+w)^2 := by
  have he := Real.le_sqrt (by positivity) (by linarith [sq_nonneg w]) |>.mpr hs
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

namespace Raw

def D : ℕ := 1000000000000
def R (x : ℕ) : ℝ := (x:ℝ) / 1000000000000
def H (x : ℕ) : ℝ := (x:ℝ) / 1000000000000000

/-- The four integer fields, from low to high, are the shift, a lower
enclosure of the radical, the kernel tag, and the new radius. -/
def shift (x : ℕ) := x % D
def root (x : ℕ) := x / D % D
def tag (x : ℕ) := x / D / D % 2
def radius (x : ℕ) := x / D / D / 2
def a (x : ℕ) := if tag x = 0 then 1482 else 6300
def k (x : ℕ) := if tag x = 0 then 1482 else 1040
def charge (x : ℕ) := a x * shift x

/-- All comparisons below are polynomial inequalities on natural numbers.
The first comparison allows the incoming radius to grow by one rounding unit. -/
def valid (p i j s w α κ : ℕ) : Bool :=
  decide (i+1 ≤ j) &&
  decide (1000*w^2 + α*s*D ≤ 1000*D^2) &&
  decide (j^2*1000000*(D+w)^2 + 4*p*κ^2*(D*s)^2 ≤
    (i^2+2*j*s)*1000000*(D+w)^2)

set_option maxHeartbeats 800000 in
theorem valid_step {p i j s w α κ : ℕ} (hk : Kernel (α/1000:ℝ) (κ/1000:ℝ))
    (hv : valid p i j s w α κ = true) (hr : 0 < r) (h₁ : R i ≤ r)
    (h₂ : r ≤ R (i+1)) : Step p r (R j) (H (α*s)) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hj,hu⟩,hl⟩ := hv
  have hj' : r ≤ R j := h₂.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hj) (by norm_num))
  have hu' : 1000*(w:ℝ)^2 + α*s*1000000000000 ≤ 1000*1000000000000^2 := by
    unfold D at hu
    exact_mod_cast hu
  have hsq : (R w)^2 ≤ 1-(α/1000:ℝ)*R s := by
    unfold R
    linarith only [hu']
  refine ⟨hr,hj',α/1000,κ/1000,R s,(α/1000:ℝ)*R s,hk,by unfold R; positivity,
    le_rfl,by linarith [sq_nonneg (R w)],by unfold H R; push_cast; ring,?_⟩
  have ha := coef_upper (P := (p:ℝ)) (k := (κ/1000:ℝ)) (by positivity)
    (by unfold R; positivity) hsq
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub ha le_rfl) (sq_nonneg (R s))))
  apply le_trans _ (pow_le_pow_left₀ (by unfold R; positivity) h₁ 2)
  have hreal : (j:ℝ)^2*1000000*(1000000000000+w)^2 +
      4*p*(κ:ℝ)^2*(1000000000000*s)^2 ≤
      ((i:ℝ)^2+2*j*s)*1000000*(1000000000000+w)^2 := by
    unfold D at hl
    exact_mod_cast hl
  unfold R
  field_simp
  linarith only [hreal]

def check (p : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | x::xs, i, j, c =>
    valid p i (radius x) (shift x) (root x) (a x) (k x) &&
      if xs.isEmpty then decide (radius x = j) && decide (charge x = c)
      else decide (charge x ≤ c) && check p xs (radius x) j (c-charge x)

def Trace (p n i j c : ℕ) : Prop :=
  ∀ {r : ℝ}, 0 < r → R i ≤ r → r ≤ R (i+1) → Chain p n r (R j) (H c)

private theorem kernel (x : ℕ) : Kernel (a x/1000:ℝ) (k x/1000:ℝ) := by
  unfold Kernel a k
  split <;> norm_num

theorem check_sound (p : ℕ) (xs : List ℕ) {i j c : ℕ}
    (h : check p xs i j c = true) : Trace p xs.length i j c := by
  induction xs generalizing i c with
  | nil => simp [check] at h
  | cons x xs ih =>
    intro r hr h₁ h₂
    rw [check, Bool.and_eq_true] at h
    have st := valid_step (kernel x) h.1 hr h₁ h₂
    have ht := h.2
    split at ht
    · rename_i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hnil : xs = [] := by simpa using hx
      rw [hnil, ← ht.1, ← ht.2]
      exact .single st
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have ht' := ih ht.2 (hr.trans_le st.2.1) le_rfl
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by norm_num))
      have hh : H c = H (a x * shift x) + H (c-charge x) := by
        change H c = H (charge x) + _
        unfold H
        rw [Nat.cast_sub ht.1]
        ring
      rw [hh]
      exact .cons st ht'

theorem Trace.append {p n i j c m l e : ℕ} (x : Trace p n i j c)
    (y : Trace p m j l e) : Trace p (n+m) i l (c+e) := by
  intro r hr h₁ h₂
  have ch := x hr h₁ h₂
  have pos : ∀ {p n t r c}, Chain p n t r c → 0 < r := by
    intro p n t r c z
    induction z with
    | nil hr => exact hr
    | cons _ _ ih => exact ih
  have ch' := y (pos ch) le_rfl
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by norm_num))
  rw [show H (c+e) = H c + H e by unfold H; push_cast; ring]
  exact ch.trans ch'

end Raw
end ConvexMix.Schedule

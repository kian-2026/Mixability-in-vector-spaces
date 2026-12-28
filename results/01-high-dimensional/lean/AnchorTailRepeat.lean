import AnchorTailPrice

/-!
The integer anchor choices in Lemma 7. The remaining geometric input is
the price bound after averaging over partners on each admissible cut.
-/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.AnchorTail

/-- k equal anchors with target distance at most 2/3 have a half-volume
cut. For a single anchor the general depth estimate always applies. -/
def Repeat (n : ℕ) (r g H : ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k < n → 0.995*(n:ℝ) ≤ (n:ℝ)-k →
    (k:ℝ)*r ≤ (2/3)*((n:ℝ)-k) → (k:ℝ)*g ≤ 1.08*((n:ℝ)-k)) ∧
  g ≤ 0.54*((n:ℝ)-1)*H

variable {d n : ℕ} {r g H : ℝ}

private theorem choose {a b c w : ℝ} (h : Repeat n r g H) (hn : (d:ℝ) ≤ n)
    (hd : 9000 ≤ (d:ℝ)) (ha : 0 ≤ a) (ha' : a ≤ 0.44)
    (hb : 0 < b) (hab : 1 ≤ 94*(a-b)) (hc : 0 ≤ c) (hac : c*a ≤ 0.66)
    (hw : 0 ≤ w) (hbw : 1.08 ≤ w*b) (hr : r ≤ c*Real.sqrt d) :
    g ≤ w*Real.sqrt d := by
  let u := Real.sqrt d
  have hu : 94 ≤ u := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hp : 0 < u := by linarith
  have hn' : (0:ℝ) < n := by linarith
  let k := ⌊a*n/u⌋₊
  have hk : (k:ℝ)*u ≤ a*n := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have ht : a*n < ((k:ℝ)+1)*u := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hab' : 1 ≤ (a-b)*u := by nlinarith
  have hup : u ≤ (a-b)*n := by
    have hu2 : u^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hab' hp.le,
      mul_le_mul_of_nonneg_left (show u^2 ≤ (n:ℝ) by linarith) (show 0 ≤ a-b by linarith)]
  have hlo : b*n < (k:ℝ)*u := by linarith
  have hk₀ : (0:ℝ) < k := pos_of_mul_pos_left (lt_trans (by positivity) hlo) hp.le
  have hk' : (k:ℝ) ≤ 0.005*n := by
    nlinarith [mul_le_mul_of_nonneg_left hu hk₀.le,mul_le_mul_of_nonneg_right ha' hn'.le]
  have hm := h.1 k (by exact_mod_cast (show (0:ℝ) < k from hk₀))
    (by exact_mod_cast (show (k:ℝ) < n by linarith)) (by linarith)
    (by
      change r ≤ c*u at hr
      linarith only [mul_le_mul_of_nonneg_left hr hk₀.le,
        mul_le_mul_of_nonneg_left hk hc,mul_le_mul_of_nonneg_right hac hn'.le,hk',hn'])
  apply le_of_mul_le_mul_left _ hk₀
  change (k:ℝ)*g ≤ (k:ℝ)*(w*u)
  linarith only [hm,hk₀,mul_le_mul_of_nonneg_left hlo.le hw,
    mul_le_mul_of_nonneg_right hbw hn'.le]

theorem Repeat.bound (h : Repeat n r g H) (hd : 9000 ≤ d)
    (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1) (hH : 0 ≤ H) : Bound d r g H := by
  have hd' : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have hn₁ : (d:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hn₂ : (n:ℝ) ≤ 2*d+1 := by exact_mod_cast hn'
  have hn₀ : (d:ℝ) ≤ n := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · apply choose (a := 0.44) (b := 0.429) h hn₀ hd' <;> norm_num
  · apply choose (a := 0.32) (b := 0.309) h hn₀ hd' <;> norm_num
  · intro hr
    have hm := h.1 1 (by decide) (by omega) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at hm
    linarith
  · intro _
    linarith only [h.2,mul_le_mul_of_nonneg_right hn₂ hH]

open MeasureTheory

/-- The complete passage from the radial deviation estimate and the two
cut bounds to the strict price tail in (23), for every admissible count. -/
theorem truncated_of_repeat (K : Body d) {P : ℝ} (h : Range d P)
    (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1) {f r : K.K → ℝ}
    (hm : Measurable r) (hc : Continuous f) (ht : Concentrated K.uniform r d P)
    (ha : ∀ᵐ x ∂K.uniform, Repeat n (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹)) :
    (∫ x, max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ∂K.uniform) < 1/20000 := by
  apply truncated_strict K h hn hm hc ht
  filter_upwards [ha,(K.depth_unconditional (m := n-1) h.dim (by omega)).1] with x hx hx'
  exact hx.bound h.dim hn hn' (inv_pos.mpr hx').le

end ConvexMix.AnchorTail

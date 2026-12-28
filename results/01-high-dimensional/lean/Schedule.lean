import ScheduleData

/-!
Extension of both base schedules to every larger number of inputs.
On the last short step at the small-radius end we shorten the shift as
well. This makes the exact charge telescope and saves the last rounding unit.
-/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-- A schedule for the correction positions of a single row, including (20). -/
def Fits (P : ℝ) (D : ℕ) (F B C : ℝ) (n : ℕ) : Prop :=
  ∃ (k : ℕ) (b h : ℝ), Chain P k (1/n) b h ∧
    (k:ℝ) ≤ (1-F)*n/4-3 ∧ B*n/D ≤ b ∧ h ≤ C*b

/-- The table in Section 6 with outward rounding. -/
theorem base14 : ∃ b h, Chain 14 1637 (1/9000) b h ∧ 673.9976 ≤ b ∧ h ≤ 1221.545 := by
  have h := Raw.table14 (r := 1/9000) (by norm_num) (by norm_num [Raw.R]) (by norm_num [Raw.R])
  exact ⟨_,_,h,by norm_num [Raw.R],by norm_num [Raw.H]⟩

theorem base25 : ∃ b h, Chain 25 2655 (1/14000) b h ∧ 992.7662 ≤ b ∧ h ≤ 1851.688 := by
  have h := Raw.table25 (r := 1/14000) (by norm_num) (by norm_num [Raw.R]) (by norm_num [Raw.R])
  exact ⟨_,_,h,by norm_num [Raw.R],by norm_num [Raw.H]⟩

variable {P r u b : ℝ}

theorem small_step (hP : 0 ≤ P) (hP' : P ≤ 25)
    (hr : 0 < r) (hr' : r ≤ 1/9000) (hb : r ≤ b) (hb' : b ≤ 61*r/60) :
    Step P r b (12.6*(b-r)) := by
  have hA : coef P 1.04 0.001 ≤ 28 := by
    refine (coef_upper (w := 0.999) hP (by norm_num) (by norm_num)).trans ?_
    apply (div_le_iff₀ (by norm_num)).mpr; linarith
  refine ⟨hr,hb,6.3,1.04,2*(b-r),0.001,Or.inr (Or.inl ⟨rfl,rfl⟩),
    by linarith,by linarith,by norm_num,by ring,?_⟩
  have he := mul_le_mul_of_nonneg_right hA (sq_nonneg (2*(b-r)))
  have hx := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*r-109*(b-r) by linarith)
  linarith only [he,hx]

theorem small_chain (hP : 0 ≤ P) (hP' : P ≤ 25) (hu : u ≤ 1/9000)
    (j : ℕ) (hr : 0 < r) (hr' : r ≤ u) (hj : u ≤ (1+(j:ℝ)/60)*r) :
    ∃ m ≤ j, Chain P m r u (12.6*(u-r)) := by
  induction j generalizing r with
  | zero =>
    have he : u = r := le_antisymm (by simpa using hj) hr'
    subst u
    exact ⟨0,le_rfl,by simpa using (Chain.nil (P := P) hr)⟩
  | succ j ih =>
    let b := min u (61*r/60)
    have hb : r ≤ b := le_min hr' (by linarith)
    have hu' : u ≤ (1+(j:ℝ)/60)*b := by
      unfold b
      rcases le_total u (61*r/60) with h|h
      · rw [min_eq_left h]
        exact le_mul_of_one_le_left (by linarith) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
      rw [min_eq_right h]
      push_cast at hj
      linarith [show 0 ≤ (j:ℝ)*r by positivity]
    obtain ⟨m,hm,hh⟩ := ih (hr.trans_le hb) (min_le_left _ _) hu'
    refine ⟨m+1, Nat.succ_le_succ hm,?_⟩
    rw [show 12.6*(u-r) = 12.6*(b-r) + 12.6*(u-b) by ring]
    exact .cons (small_step hP hP' hr (hr'.trans hu) hb (min_le_right _ _)) hh

theorem large_chain (B : ℝ) (hB : (B-1/15)^2+(9*P-1)*4/9 ≤ B^2)
    (hr : 0 < r) (hr' : B ≤ r) (k : ℕ) :
    Chain P k r (r + 3*(k:ℝ)/5) k := by
  induction k with
  | zero => simpa using (Chain.nil (P := P) hr)
  | succ k ih =>
    let a := r + 3*(k:ℝ)/5
    have hra : r ≤ a := le_add_of_nonneg_right (by positivity)
    have ha : 0 < a := hr.trans_le hra
    have st : Step P a (a+3/5) 1 := by
      refine ⟨ha,by linarith,1.5,1.5,2/3,1,Or.inr (Or.inr ⟨rfl,rfl⟩),
        by norm_num,by norm_num,le_rfl,by norm_num,?_⟩
      norm_num [coef]
      linarith
    have hh := ih.trans (.single st)
    rw [Nat.cast_succ, show r + 3*((k:ℝ)+1)/5 = a+3/5 by unfold a; ring]
    exact hh

/-- A quantitative extension argument for both rows of the table. -/
theorem extend {d N n : ℕ} {F B C : ℝ}
    (hP : 0 ≤ P) (hP' : P ≤ 25) (hd : 9000 ≤ d)
    (hF : 1/150+1/8 ≤ (1-F)/4) (hN : (N:ℝ)+5 ≤ (1-F)*d/4)
    (hB : 0 < B) (hBd : B ≤ 3*(d:ℝ)/40) (hC : 5/3 ≤ C)
    (hstep : (B-1/15)^2+(9*P-1)*4/9 ≤ B^2)
    (base : ∃ r h, Chain P N (1/d) r h ∧ B ≤ r ∧ h+0.002 ≤ C*B)
    (hn : d ≤ n) : Fits P d F B C n := by
  let e := n-d
  let j := (e+149)/150
  let k := (e+7)/8
  have hnd : (n:ℝ) = (d:ℝ) + e := by
    unfold e
    rw [Nat.cast_sub hn]
    ring
  have hj : (e:ℝ) ≤ 150*(j:ℝ) := by exact_mod_cast (show e ≤ 150*j by unfold j; omega)
  have hj' : 150*(j:ℝ) ≤ e+149 := by exact_mod_cast (show 150*j ≤ e+149 by unfold j; omega)
  have hk : (e:ℝ) ≤ 8*(k:ℝ) := by exact_mod_cast (show e ≤ 8*k by unfold k; omega)
  have hk' : 8*(k:ℝ) ≤ e+7 := by exact_mod_cast (show 8*k ≤ e+7 by unfold k; omega)
  have hd' : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by have := Nat.cast_nonneg (α := ℝ) e; linarith
  have hud : (1:ℝ)/d ≤ 1/9000 := by gcongr
  have hun : (1:ℝ)/n ≤ 1/d := by gcongr
  have hju : (1:ℝ)/d ≤ (1+(j:ℝ)/60)*(1/n) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) j)]
  obtain ⟨m,hm,hs⟩ := small_chain hP hP' hud j (by positivity) hun hju
  obtain ⟨r,h,hbase,hr,hh⟩ := base
  have hl := large_chain B hstep (hB.trans_le hr) hr k
  refine ⟨_,_,_,(hs.trans hbase).trans hl,?_,?_,?_⟩
  · have hm' : (m:ℝ) ≤ j := by exact_mod_cast hm
    rw [Nat.cast_add,Nat.cast_add,hnd]
    linarith [mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) e)]
  · apply (div_le_iff₀ hd₀).mpr
    rw [hnd]
    linarith [mul_le_mul_of_nonneg_right hBd (Nat.cast_nonneg (α := ℝ) e),
      mul_le_mul_of_nonneg_right hk hd₀.le, mul_le_mul_of_nonneg_right hr hd₀.le]
  · have hc : 0 ≤ C := by linarith
    linarith [mul_le_mul_of_nonneg_left hr hc,
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) k),
      show 0 < (1:ℝ)/n by positivity]

theorem for9000 (n : ℕ) (hn : 9000 ≤ n) : Fits 14 9000 0.27 673.9 1.8127 n := by
  apply extend (N := 1637) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ hn
  obtain ⟨b,h,hs,hb,hh⟩ := base14
  exact ⟨b,h,hs,by norm_num; linarith,by norm_num; linarith⟩

theorem for14000 (n : ℕ) (hn : 14000 ≤ n) : Fits 25 14000 0.24 992.7 1.8654 n := by
  apply extend (N := 2655) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ hn
  obtain ⟨b,h,hs,hb,hh⟩ := base25
  exact ⟨b,h,hs,by norm_num; linarith,by norm_num; linarith⟩

end ConvexMix.Schedule

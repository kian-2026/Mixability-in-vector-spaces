import Schedule

/-!
The scalar part of Proposition 2. Each row has a deterministic list of
density coefficients. Record describes only the local expectation inequalities
of that row. The existence of the stochastic replacement kernels and the
filtration argument furnishing a record are not assumed by the schedule.
-/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-- In reverse chronological order, list the coefficients alpha*s in (19).
The input radius is b, the terminal radius t. -/
inductive Route (P : ℝ) : List ℝ → ℝ → ℝ → Prop where
  | nil {t} (ht : 0 < t) : Route P [] t t
  | cons {t r b c xs} (st : Step P t r c) (tail : Route P xs r b) :
      Route P (c::xs) t b

/-- Record xs u p h is a scalar ledger. Initially the expected normalized
charge is at most u. At every correction it drops from at most v to at most
p and the new expected density cost is at most c * sqrt v. A last reduction
to the failure probability during the terminal attempts is allowed. -/
inductive Record : List ℝ → ℝ → ℝ → ℝ → Prop where
  | nil {u p} (hp : p ≤ u) : Record [] u p 0
  | cons {xs u v h c p a} (rest : Record xs u v h)
      (drop : p ≤ v) (cost : a ≤ c * Real.sqrt v) : Record (c::xs) u p (a+h)

variable {P F B C t b h u p : ℝ} {D n k : ℕ} {xs : List ℝ}

theorem Chain.route (x : Chain P k t b h) :
    ∃ xs : List ℝ, Route P xs t b ∧ xs.length = k ∧ xs.sum = h := by
  induction x with
  | nil ht => exact ⟨[],.nil ht,rfl,rfl⟩
  | cons st _ ih =>
    obtain ⟨xs,hxs,hn,hh⟩ := ih
    exact ⟨_ :: xs,.cons st hxs,by simp [hn],by simp [hh]⟩

theorem Step.coefficient {c : ℝ} (hc : Step P t b c) : 0 ≤ c ∧ c ≤ 1 := by
  obtain ⟨_,_,a,k,s,z,hk,hs,haz,hz,rfl,_⟩ := hc
  refine ⟨mul_nonneg ?_ hs,haz.trans hz⟩
  rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem Route.total (x : Route P xs t b) : 0 ≤ xs.sum := by
  induction x with
  | nil => exact le_rfl
  | cons st _ ih => rw [List.sum_cons]; exact add_nonneg st.coefficient.1 ih

theorem Record.bound (y : Record xs u p h) (x : Route P xs t b) :
    p ≤ u ∧ h ≤ xs.sum * Real.sqrt u := by
  induction y generalizing t with
  | nil hp => exact ⟨hp,by simp⟩
  | cons _ drop cost ih =>
    cases x with
    | cons st rest =>
      obtain ⟨hp,hh⟩ := ih rest
      rw [List.sum_cons,add_mul]
      exact ⟨drop.trans hp,add_le_add (cost.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) st.coefficient.1)) hh⟩

/-- A usable schedule. The cost list and radius are fixed before sampling. -/
structure RowPlan (P : ℝ) (D : ℕ) (F B C : ℝ) (n : ℕ) where
  costs : List ℝ
  radius : ℝ
  steps : Route P costs (1/n) radius
  count : (costs.length:ℝ) ≤ (1-F)*n/4-3
  cap : B*n/D ≤ radius
  total : costs.sum ≤ C*radius

theorem Fits.plan (s : Fits P D F B C n) : Nonempty (RowPlan P D F B C n) := by
  obtain ⟨k,b,h,hk,hc,hb,ht⟩ := s
  obtain ⟨xs,hxs,hn,hh⟩ := hk.route
  exact ⟨⟨xs,b,hxs,hn.symm ▸ hc,hb,hh.symm ▸ ht⟩⟩

theorem plan9000 (n : ℕ) (hn : 9000 ≤ n) : Nonempty (RowPlan 14 9000 0.27 673.9 1.8127 n) :=
  (for9000 n hn).plan

theorem plan14000 (n : ℕ) (hn : 14000 ≤ n) : Nonempty (RowPlan 25 14000 0.24 992.7 1.8654 n) :=
  (for14000 n hn).plan

namespace RowPlan

variable (s : RowPlan P D F B C n)

/-- Either a tilted ordinary row or an untilted partner row. In the former,
j may for instance be the floor of F*n/4. -/
theorem space {l j : ℕ} (hn : 9000 ≤ n) (hF : 1-F ≤ 0.995)
    (hl : ((n:ℝ)/4-1 ≤ l ∧ (j:ℝ) ≤ F*n/4) ∨
      (0.995*(n:ℝ)/4-1 ≤ l ∧ j = 0)) :
    2000 ≤ l ∧ s.costs.length + j + 2 ≤ l := by
  have hn' : (9000:ℝ) ≤ n := by exact_mod_cast hn
  have h := s.count
  have ht : (2000:ℝ) ≤ l ∧ (s.costs.length:ℝ) + j + 2 ≤ l := by
    rcases hl with ⟨hl,hj⟩ | ⟨hl,rfl⟩
    · constructor <;> linarith
    · push_cast
      constructor <;> linarith [mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast ht

/-- From the per-step bounds in (19) to the two bounds for a single row. -/
theorem budget {V : ℝ} (hD : 0 < D) (hn : D ≤ n) (hB : 0 < B) (hV : 0 ≤ V)
    (hu : u ≤ V*n/s.radius^2) (row : Record s.costs u p h) :
    p ≤ V*D/B^2 ∧ h ≤ C*Real.sqrt (V*n) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hdn : (D:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := hd.trans_le hdn
  have hb : 0 < s.radius := lt_of_lt_of_le (by positivity) s.cap
  obtain ⟨hp,hh⟩ := row.bound s.steps
  constructor
  · apply (hp.trans hu).trans
    apply le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ (by positivity) s.cap 2))
    field_simp
    exact mul_le_mul_of_nonneg_left hdn hV
  · apply hh.trans
    apply le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) s.steps.total)
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq hb.le]
    apply (mul_le_mul_of_nonneg_right s.total (by positivity)).trans
    exact le_of_eq (by field_simp)

/-- Add the row failure probabilities, and charge two final positions per
row. This does not require independence of the four records. -/
theorem four {V : ℝ} (hD : 0 < D) (hn : D ≤ n) (hB : 0 < B) (hV : 0 ≤ V)
    {q g : Fin 4 → ℝ}
    (rows : ∀ i, ∃ a ≤ V*n/s.radius^2, Record s.costs a (q i) (g i)) :
    ∑ i, q i ≤ 4*V*D/B^2 ∧ ∑ i, g i + 8 ≤ 4*C*Real.sqrt (V*n)+8 := by
  have hpair (i : Fin 4) : q i ≤ V*D/B^2 ∧ g i ≤ C*Real.sqrt (V*n) := by
    obtain ⟨a,ha,hrec⟩ := rows i
    exact s.budget hD hn hB hV ha hrec
  constructor
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hpair i).1)).trans_eq
    simp
    ring
  · apply add_le_add_left
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hpair i).2)).trans_eq
    simp
    ring
end RowPlan
/-- Denominator positivity and (21), for the appropriate parameter triple. -/
def PartnerCap (D B C : ℝ) : Prop :=
  0 < 1-1.4*D/B^2 ∧
  (1+(4*C*Real.sqrt (0.35/D)+8/D)/0.995)/(1-1.4*D/B^2) < 1.08

private theorem cap_aux {d y : ℝ} (hC : 0 ≤ C)
    (hy : 0 ≤ y ∧ 0.35/d ≤ y^2) (hd : 0 < 1-1.4*d/B^2)
    (hh : (1+(4*C*y+8/d)/0.995)/(1-1.4*d/B^2) < 1.08) : PartnerCap d B C := by
  refine ⟨hd,lt_of_le_of_lt ?_ hh⟩
  have hv := Real.sqrt_le_iff.mpr hy
  gcongr

theorem partner9000 : PartnerCap 9000 673.9 1.8127 := by
  apply cap_aux (y := 0.0062361) <;> norm_num

theorem partner14000 : PartnerCap 14000 992.7 1.8654 := by
  apply cap_aux (y := 0.005) <;> norm_num

/-- Divide by the success probability after taking a union bound. The
numerator charges the two terminal candidates in every row. -/
theorem RowPlan.partners (s : RowPlan P D F B C n)
    (hD : 0 < D) (hn : D ≤ n) (hB : 0 < B) (hC : 0 ≤ C)
    (cap : PartnerCap D B C) {q g : Fin 4 → ℝ} {m : ℕ}
    (hm : 0.995*(n:ℝ) ≤ m) (hp : p ≤ ∑ i, q i)
    (rows : ∀ i, ∃ a ≤ 0.35*n/s.radius^2, Record s.costs a (q i) (g i)) :
    0 < 1-p ∧ (1+((∑ i, g i)+8)/m)/(1-p) < 1.08 := by
  obtain ⟨hq,hg⟩ := s.four (V := 0.35) hD hn hB (by norm_num) rows
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hdn : (D:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := hd.trans_le hdn
  have hden : 1-1.4*(D:ℝ)/B^2 ≤ 1-p := by linarith only [hp,hq]
  refine ⟨cap.1.trans_le hden,lt_of_le_of_lt ?_ cap.2⟩
  apply div_le_div₀ (by positivity) _ cap.1 hden
  apply add_le_add le_rfl
  apply le_trans (div_le_div₀ (by positivity) hg (by positivity) hm)
  rw [show (4*C*Real.sqrt (0.35*n)+8)/(0.995*(n:ℝ)) =
    (4*C*Real.sqrt (0.35/n)+8/n)/0.995 by
      have he : Real.sqrt (0.35/(n:ℝ)) = Real.sqrt (0.35*n)/n := by
        rw [show 0.35/(n:ℝ) = (0.35*n)/((n:ℝ)^2) by field_simp,
          Real.sqrt_div (by positivity),Real.sqrt_sq hn'.le]
      rw [he]
      field_simp]
  gcongr
end ConvexMix.Schedule

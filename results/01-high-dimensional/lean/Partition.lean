import PairMoments

/-! Integer bookkeeping for the initial 512 groups and both columns.
All positions are accounted for, including short final blocks and odd points. -/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group
variable {d n : ℕ}

/-- A partition of n points into nearly equal groups. In group j the
two columns both have length col j, and extra j is the possible odd point. -/
structure Sized (d n : ℕ) where
  col : Fin 512 → ℕ
  extra : Fin 512 → ℕ
  count : Fin 512 → ℕ
  len : ∀ j, Fin (count j) → ℕ
  total : ∑ j, (2*col j + extra j) = n
  even_split : ∀ j, 2*col j + extra j = n/512 + if j.val < n%512 then 1 else 0
  leftover : ∀ j, extra j ≤ 1
  reserve : ∀ j, 8*(d/16384)+8 ≤ col j
  col_sum : ∀ j, ∑ i, len j i = col j
  pos : ∀ j i, 1 ≤ len j i
  short : ∀ j i, (len j i : ℝ) ≤ 2*(d:ℝ)^(1/2:ℝ)
  full : ∀ j i, i.val + 1 < count j → len j i = ⌈Real.sqrt d⌉₊
  blocks : ∀ j, ((count j + extra j : ℕ) : ℝ) ≤ 3*(d:ℝ)^(1/2:ℝ)

private def sizeAt (n : ℕ) (j : Fin 512) : ℕ :=
  n/512 + if j.val < n%512 then 1 else 0

private theorem sizeAt_sum (n : ℕ) : ∑ j, sizeAt n j = n := by
  have hq : (Finset.range 512).filter (fun i => i < n%512) = Finset.range (n%512) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  unfold sizeAt
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => if i < n%512 then 1 else 0),
    Finset.sum_boole,hq,Finset.card_range]
  simpa using Nat.div_add_mod n 512

/-- Use blocks of size m until fewer than m points remain. A zero
remainder creates no block at all. -/
private theorem cut_column (k m : ℕ) (hm : 0 < m) :
    ∃ (u : ℕ) (len : Fin u → ℕ), u ≤ k/m + 1 ∧ (∑ i, len i) = k ∧
      (∀ i, 1 ≤ len i ∧ len i ≤ m) ∧ (∀ i, i.val + 1 < u → len i = m) := by
  by_cases h : k%m = 0
  · refine ⟨k/m,fun _ => m,by omega,?_,fun _ => ⟨hm,le_rfl⟩,fun _ _ => rfl⟩
    simpa [h,mul_comm] using Nat.div_add_mod k m
  let len : Fin (k/m + 1) → ℕ := Fin.snoc (fun _ => m) (k%m)
  refine ⟨k/m+1,len,le_rfl,?_,?_,?_⟩
  · rw [Fin.sum_univ_castSucc]
    simpa [len,mul_comm] using Nat.div_add_mod k m
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [len] using And.intro (Nat.one_le_iff_ne_zero.mpr h) (Nat.mod_lt k hm).le
    | cast i => simpa [len] using (show 1 ≤ m from hm)
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [len]

theorem sized (hd : 32768 ≤ d) (hl : d ≤ n) (hu : n ≤ 2*d+1) :
    Nonempty (Sized d n) := by
  let col := fun j => sizeAt n j / 2
  let extra := fun j => sizeAt n j % 2
  have he (j) : 2*col j + extra j = sizeAt n j := Nat.div_add_mod _ _
  have hr (j) : 8*(d/16384)+8 ≤ col j ∧ col j ≤ d := by
    unfold col sizeAt
    split <;> omega
  let m := ⌈Real.sqrt d⌉₊
  have hroot : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hm : Real.sqrt d ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*Real.sqrt d := by
    have h : (m:ℝ) < Real.sqrt d + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  choose u len hn hsum hlen hfull using fun j => cut_column (col j) m hm0
  refine ⟨⟨col,extra,u,len,?_,he,fun j => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < 2)),
    fun j => (hr j).1,hsum,fun j i => (hlen j i).1,?_,hfull,?_⟩⟩
  · simp_rw [he]
    exact sizeAt_sum n
  · intro j i
    rw [← Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr (hlen j i).2).trans hm'
  · intro j
    rw [← Real.sqrt_eq_rpow]
    have hc : ((col j / m : ℕ) : ℝ) * m ≤ d := by
      exact_mod_cast (Nat.div_mul_le_self (col j) m).trans (hr j).2
    have hq : ((col j / m : ℕ) : ℝ) ≤ Real.sqrt d := by
      apply (mul_le_mul_iff_left₀ (show 0 < Real.sqrt d by linarith)).mp
      rw [← sq,Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans hc
    have hx : u j + extra j ≤ col j / m + 2 := by
      have hx : extra j ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < 2))
      have := hn j
      omega
    refine (Nat.cast_le.mpr hx).trans ?_
    push_cast
    linarith

end ConvexMix.Group

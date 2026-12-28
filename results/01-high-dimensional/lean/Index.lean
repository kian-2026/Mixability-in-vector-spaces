import History

/-! Reindex the reserved positions of the merge tree.  A branch uses the
leftmost leaf of its child subtree. Different levels at that leaf use
different batches. All other positions are enumerated by the complement. -/

set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group
variable {d n m l : ℕ}

def terminalLeaf (b : Bool) : Fin 512 := if b then 256 else 0

theorem terminalLeaf_val (b : Bool) :
    (terminalLeaf b).val = if b then 256 else 0 := by cases b <;> rfl

def branchLeaf (i : Fin 8) (j : Fin (width (i.val+1))) (b : Bool) : Fin 512 :=
  ⟨2^i.val * (2*j.val + if b then 1 else 0), by
    have hu : 2*j.val + (if b then 1 else 0) < width i.val := by
      rw [width_step i.val i.isLt]
      have := j.isLt
      split <;> omega
    refine (Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < 2^i.val)).trans_le ?_
    rw [width, ← pow_add, Nat.add_sub_of_le (show i.val ≤ 9 by omega)]
    decide⟩

theorem branchLeaf_val (i : Fin 8) (j : Fin (width (i.val+1))) (b : Bool) :
    (branchLeaf i j b).val = 2^i.val * (2*j.val + if b then 1 else 0) := rfl

private abbrev Active (m : ℕ) := (Bool × Fin 8) ⊕ (Branch × Fin m)

private def chosen (S : Sized d n) : Active m → Original S m
  | .inl (b,k) => ⟨terminalLeaf b, .inr (.inl k)⟩
  | .inr (⟨i,j,b⟩,k) => ⟨branchLeaf i j b, .inl (i,k)⟩

/-- Erase the dependent type of unused positions to compare reserved labels. -/
private def eraseUnused (S : Sized d n) : Original S m → Fin 512 × Option (Fin 8 ⊕ Fin 8 × Fin m)
  | ⟨a, .inl k⟩ => (a, some (.inr k))
  | ⟨a, .inr (.inl k)⟩ => (a, some (.inl k))
  | ⟨a, .inr (.inr _)⟩ => (a, none)

private theorem chosen_injective (S : Sized d n) :
    Function.Injective (chosen (m:=m) S) := by
  rintro (⟨b,k⟩ | ⟨⟨i,j,b⟩,k⟩) (⟨b',k'⟩ | ⟨⟨i',j',b'⟩,k'⟩) hh
  all_goals
    have h := congrArg (eraseUnused S) hh
    simp only [chosen, eraseUnused, Prod.mk.injEq, Option.some.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at h
  · obtain ⟨ha, rfl⟩ := h
    have : b = b' := by
      have hv := congrArg Fin.val ha
      rw [terminalLeaf_val, terminalLeaf_val] at hv
      cases b <;> cases b' <;> simp_all
    subst b'
    rfl
  · obtain ⟨ha, rfl, rfl⟩ := h
    have hv := congrArg Fin.val ha
    rw [branchLeaf_val,branchLeaf_val] at hv
    have he := Nat.mul_left_cancel (by positivity : 0 < 2^i.val) hv
    have : j = j' ∧ b = b' := by
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he <;> simp <;> omega
    obtain ⟨rfl,rfl⟩ := this
    rfl

theorem original_card (S : Sized d n) :
    Fintype.card (Original S (d/16384)) = n := by
  unfold Original Positions
  rw [Fintype.card_sigma]
  refine Eq.trans ?_ S.total
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have := S.reserve j
  omega

private theorem complete_injection {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → C) (hf : Function.Injective f)
    (hc : Fintype.card (A ⊕ B) = Fintype.card C) :
    ∃ e : (A ⊕ B) ≃ C, ∀ x, e (.inl x) = f x := by
  classical
  let e := Equiv.ofInjective f hf
  let g := Equiv.Set.sumCompl (Set.range f)
  have hg := Fintype.card_congr g
  rw [Fintype.card_sum, ← Fintype.card_congr e] at hg
  rw [Fintype.card_sum] at hc
  let b : B ≃ ↥((Set.range f)ᶜ) := Fintype.equivOfCardEq (by omega)
  exact ⟨(e.sumCongr b).trans g, fun _ => rfl⟩

/-- Enumerate the remaining untouched points without changing either reserved family. -/
theorem reindex (S : Sized d n) (he : Nonempty (Fin n ≃ Slot (d/16384) l)) :
    ∃ e : Slot (d/16384) l ≃ Original S (d/16384),
      (∀ b k, e (.inl (b,k)) = ⟨terminalLeaf b, .inr (.inl k)⟩) ∧
      (∀ i j b k, e (.inr (.inl (⟨i,j,b⟩,k))) = ⟨branchLeaf i j b, .inl (i,k)⟩) := by
  let a : (Active (d/16384) ⊕ Fin l) ≃ Slot (d/16384) l := Equiv.sumAssoc _ _ _
  have hc : Fintype.card (Active (d/16384) ⊕ Fin l) =
      Fintype.card (Original S (d/16384)) := by
    rw [original_card, Fintype.card_congr (a.trans he.some.symm), Fintype.card_fin]
  obtain ⟨e, h⟩ := complete_injection (chosen S) (chosen_injective S) hc
  exact ⟨a.symm.trans e, fun b k => h (.inl (b,k)), fun i j b k => h (.inr (⟨i,j,b⟩,k))⟩

end ConvexMix.Group

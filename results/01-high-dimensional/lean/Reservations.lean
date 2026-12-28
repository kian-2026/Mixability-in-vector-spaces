import TreeView
import Index
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body.Tower
open ConvexMix.Group
variable {d n m : ℕ} {K : Body d} {t : Measure K.K} {C : ℝ}
    {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Sized d n}
    (T : K.Tower L t m C S)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The leftmost leaf of a height-i subtree has absolute index 2^i j.
Keeping its array in the history does not mean reusing a position. -/
theorem leftmost (i : ℕ) (hi : i ≤ 8) (j : ℕ) (w : T.Ω) :
    (∀ h k, (T.N i j).U h k (T.view i j w) =
      (T.N 0 (2^i*j)).U h k (T.view 0 (2^i*j) w)) ∧
    ∀ k, (T.N i j).Y k (T.view i j w) =
      (T.N 0 (2^i*j)).Y k (T.view 0 (2^i*j) w) := by
  induction i generalizing j with
  | zero => rw [pow_zero,one_mul]; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | succ i ih =>
    have h : i < 8 := by omega
    have hp := T.vl i h j
    have he : (T.edge ⟨i,h⟩ j).left (T.view (i+1) j w) = T.view i (2*j) w :=
      (congrFun hp w).symm
    rw [pow_succ,mul_assoc]
    obtain ⟨hu,hy⟩ := ih (by omega) (2*j)
    constructor
    · intro a k
      exact ((T.edge ⟨i,h⟩ j).Uleft a k _).trans
        ((congrArg ((T.N i (2*j)).U a k) he).trans (hu a k))
    · intro k
      exact ((T.edge ⟨i,h⟩ j).Yleft k _).trans
        ((congrArg ((T.N i (2*j)).Y k) he).trans (hy k))

theorem terminal_slot (b : Bool) (k : Fin 8) (w : T.Ω) :
    T.Y b k w = T.orig ⟨terminalLeaf b,.inr (.inl k)⟩ w := by
  change T.Y b k w = (T.base (terminalLeaf b)).x (.inr (.inl k))
    (T.view 0 (terminalLeaf b).val w)
  rw [(T.base _).cand,terminalLeaf_val]
  cases b
  · have h := (T.leftmost 8 le_rfl 0 w).2 k
    rw [T.view0] at h
    exact h
  · have h := (T.leftmost 8 le_rfl 1 w).2 k
    rw [T.view1] at h
    exact h

theorem branch_slot (i : Fin 8) (j : Fin (width (i.val+1))) (b : Bool)
    (k : Fin m) (w : T.Ω) :
    (T.Z i.val j.val b k w).1 = T.orig ⟨branchLeaf i j b,.inl (i,k)⟩ w := by
  change _ = (T.base (branchLeaf i j b)).x (.inl (i,k)) (T.view 0 (branchLeaf i j b).val w)
  rw [(T.base _).batch,branchLeaf_val,Z,dite_eq_left i.isLt,Function.comp_apply]
  cases b
  · have h := (T.leftmost i.val i.isLt.le (2*j.val) w).1 i k
    rw [T.vl i.val i.isLt] at h
    exact ((T.edge i j.val).zleft k _).trans h
  · have h := (T.leftmost i.val i.isLt.le (2*j.val+1) w).1 i k
    rw [T.vr i.val i.isLt] at h
    exact ((T.edge i j.val).zright k _).trans h

theorem occupy {l : ℕ} (e : Slot m l ≃ Original S m)
    (hy : ∀ b k, e (.inl (b,k)) = ⟨terminalLeaf b,.inr (.inl k)⟩)
    (hz : ∀ i j b k, e (.inr (.inl (⟨i,j,b⟩,k))) = ⟨branchLeaf i j b,.inl (i,k)⟩)
    (w : T.Ω) :
    (∑ p, K.white L (before T.Y T.Z (fun j => T.orig (e (.inr (.inr j)))) p w)) =
      ∑ p, K.white L (T.orig p w) := by
  rw [← Equiv.sum_comp e (fun p => K.white L (T.orig p w))]
  refine Finset.sum_congr rfl ?_
  rintro (⟨b,k⟩| (⟨⟨i,j,b⟩,k⟩|j)) _
  · rw [hy]
    exact congrArg (K.white L) (T.terminal_slot b k w)
  · rw [hz]
    exact congrArg (K.white L) (T.branch_slot i j b k w)
  · rfl
end ConvexMix.Body.Tower

import History
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body.Tower
open ConvexMix.Group
variable {d n m : ℕ} {K : Body d} {t : Measure K.K} {C : ℝ}
    {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Sized d n}
    (T : K.Tower L t m C S)
local notation "E" => EuclideanSpace ℝ (Fin d)

abbrev Ω := (T.N 8 0).Ω × (T.N 8 1).Ω
abbrev law : Measure T.Ω := (T.N 8 0).P.prod (T.N 8 1).P

private def splitNat {F : ℕ → Type} (a : ∀ j, F (2*j)) (b : ∀ j, F (2*j+1))
    (j : ℕ) : F j :=
  if h : j = 2*(j/2) then h.symm ▸ a (j/2)
  else (show 2*(j/2)+1=j by omega) ▸ b (j/2)

private theorem split_left {F : ℕ → Type} (a : ∀ j, F (2*j)) (b : ∀ j, F (2*j+1))
    (j : ℕ) : splitNat a b (2*j) = a j := by
  rw [splitNat, dite_eq_left (by omega)]
  have aux (k : ℕ) (he : k=j) (hk : 2*k=2*j) : (hk ▸ a k : F (2*j)) = a j := by subst k; rfl
  exact aux _ (by omega) (by omega)

private theorem split_right {F : ℕ → Type} (a : ∀ j, F (2*j)) (b : ∀ j, F (2*j+1))
    (j : ℕ) : splitNat a b (2*j+1) = b j := by
  rw [splitNat, dite_eq_right (by omega)]
  have aux (k : ℕ) (he : k=j) (hk : 2*k+1=2*j+1) : (hk ▸ b k : F (2*j+1)) = b j := by subst k; rfl
  exact aux _ (by omega) (by omega)

private def junk (N : K.History t m) : N.Ω :=
  Classical.choice (nonempty_of_isProbabilityMeasure N.P)

private def topView (j : ℕ) : T.Ω → (T.N 8 j).Ω :=
  match j with
  | 0 => Prod.fst
  | 1 => Prod.snd
  | k+2 => fun _ => junk (T.N 8 (k+2))

/-- Read any earlier experiment from the two surviving histories. -/
def view (i j : ℕ) : T.Ω → (T.N i j).Ω :=
  if hi : i < 8 then
    splitNat (F := fun k => T.Ω → (T.N i k).Ω)
      (fun k => (T.edge ⟨i,hi⟩ k).left ∘ view (i+1) k)
      (fun k => (T.edge ⟨i,hi⟩ k).right ∘ view (i+1) k) j
  else if h : i = 8 then h.symm ▸ T.topView j else fun _ => junk (T.N i j)
termination_by 8-i

theorem view0 : T.view 8 0 = Prod.fst := by
  rw [view]; simp [topView]
theorem view1 : T.view 8 1 = Prod.snd := by
  rw [view]; simp [topView]

theorem vl (i : ℕ) (hi : i < 8) (j : ℕ) :
    T.view i (2*j) = (T.edge ⟨i,hi⟩ j).left ∘ T.view (i+1) j := by
  rw [view,dite_eq_left hi,split_left]

theorem vr (i : ℕ) (hi : i < 8) (j : ℕ) :
    T.view i (2*j+1) = (T.edge ⟨i,hi⟩ j).right ∘ T.view (i+1) j := by
  rw [view,dite_eq_left hi,split_right]

theorem preserved (i j : ℕ) (hi : i ≤ 8) (hj : j < width i) :
    MeasurePreserving (T.view i j) T.law (T.N i j).P := by
  by_cases h : i = 8
  · subst i
    rw [show width 8 = 2 by decide] at hj
    interval_cases j
    · rw [T.view0]; exact measurePreserving_fst
    · rw [T.view1]; exact measurePreserving_snd
  have hi' : i < 8 := by omega
  rw [width_step i hi'] at hj
  have hp := preserved (i+1) (j/2) (by omega) (by omega)
  have he : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
  rcases he with he|he
  · rw [he,T.vl i hi']
    exact (T.edge ⟨i,hi'⟩ (j/2)).pl.comp hp
  · rw [he,T.vr i hi']
    exact (T.edge ⟨i,hi'⟩ (j/2)).pr.comp hp
termination_by 8-i

def score (i j : ℕ) : T.Ω → E :=
  if j < width i ∧ i ≤ 8 then (T.N i j).score ∘ T.view i j else fun _ => 0

def Y (b : Bool) (k : Fin 8) : T.Ω → K.K :=
  fun w => if b then (T.N 8 1).Y k w.2 else (T.N 8 0).Y k w.1

def Z (i j : ℕ) (b : Bool) (k : Fin m) : T.Ω → K.K × K.K :=
  if hi : i < 8 then (T.edge ⟨i,hi⟩ j).Z b k ∘ T.view (i+1) j
  else fun w => (T.Y false 0 w,T.Y false 0 w)

def orig (p : Original S m) : T.Ω → K.K :=
  (T.base p.1).x p.2 ∘ T.view 0 p.1.val

theorem score_eq {i j : ℕ} (hi : i ≤ 8) (hj : j < width i) :
    T.score i j = (T.N i j).score ∘ T.view i j := ite_eq_left ⟨hj,hi⟩
end ConvexMix.Body.Tower

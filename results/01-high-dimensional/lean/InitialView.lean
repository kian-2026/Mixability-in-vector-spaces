import TreeView
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body.Tower
open ConvexMix.Group
variable {d n m : ℕ} {K : Body d} {t : Measure K.K} {C : ℝ}
    {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Sized d n}
    (T : K.Tower L t m C S)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Each block retains its local estimate, and blocks in one group retain
their independence, when the entire experiment is read from the two roots. -/
theorem initial : ∀ j < width 0, ∃ (u : ℕ) (W : Fin u → T.Ω → E),
    T.score 0 j = ∑ k, W k ∧ (∀ k, LocalPair T.law (W k) d C) ∧
      iIndepFun W T.law ∧ (u:ℝ) ≤ C*(d:ℝ)^(1/2:ℝ) := by
  intro j hj
  obtain ⟨u,W,he,hl,hi,hcount⟩ := (T.base ⟨j,hj⟩).init
  have hp := T.preserved 0 j (by decide) hj
  have hm (i) : Measurable (W i) := by
    rcases hl i with h | ⟨X,Y,G,hXY,hX,hY,_⟩
    · exact h.1.1
    · have row {V : (T.N 0 j).Ω → E} (hv : ShortRow (T.N 0 j).P V d C) :
          BoundedSample (T.N 0 j).P V := by
        obtain ⟨k,R,rfl,hR,_⟩ := hv
        exact BoundedSample.sum hR _
      rw [hXY]
      exact ((row hX).add (row hY)).1
  refine ⟨u,fun i => W i ∘ T.view 0 j,?_,fun i => (hl i).pull hp,pull_indep hp hm hi,hcount⟩
  rw [T.score_eq (by decide) hj]
  funext x
  simp [he,Finset.sum_apply]

/-- Every original coordinate still has the stipulated marginal. -/
theorem orig_law (p : Original S m) :
    Measurable (T.orig p) ∧ T.law.map (T.orig p) = t := by
  have hl := (T.base p.1).law p.2
  have hmp : MeasurePreserving ((T.base p.1).x p.2) (T.N 0 p.1.val).P t := ⟨hl.1,hl.2⟩
  have h := hmp.comp (T.preserved 0 p.1.val (by decide) p.1.isLt)
  exact ⟨h.measurable,h.map_eq⟩

/-- The weighted sum of all original positions is the sum of the initial scores. -/
theorem orig_sum (w : T.Ω) :
    (∑ p, K.white L (T.orig p w)) = ∑ j ∈ Finset.range (width 0), T.score 0 j w := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range (fun j => T.score 0 j w) (width 0)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [T.score_eq (by decide) j.isLt]
  exact (T.base j).total (T.view 0 j.val w)

end ConvexMix.Body.Tower

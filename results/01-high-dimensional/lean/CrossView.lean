import TreeView

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body.Tower
open ConvexMix.Group
variable {d n m : ℕ} {K : Body d} {t : Measure K.K} {C : ℝ}
    {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Sized d n}
    (T : K.Tower L t m C S)

/-- Every active score is read from a measurable earlier history. -/
theorem sMeas (i j : ℕ) : Measurable (T.score i j) := by
  by_cases ha : j < width i ∧ i ≤ 8
  · rw [T.score_eq ha.2 ha.1]
    exact (T.N i j).hm.comp (T.preserved i j ha.2 ha.1).measurable
  · rw [score,ite_eq_right ha]
    exact measurable_const

private theorem child_width (i j : ℕ) (hi : i < 8) (hj : j < width (i+1)) :
    2*j < width i ∧ 2*j+1 < width i := by
  rw [width_step i hi]
  omega

private theorem z_restrict (i j : ℕ) (hi : i < 8) (b : Bool) :
    T.Z i j b = fun k => (T.edge ⟨i,hi⟩ j).Z b k ∘ T.view (i+1) j :=
  funext fun _ => dite_eq_left hi

/-- Lift the local resampling law to the common space of the two
surviving histories, retaining all original conditional statistics. -/
theorem cross : ∀ i < 8, ∀ j < width (i+1), ∀ b, ∃ δ r Q,
    Group.Cross T.law K.uniform t (K.chart L) δ r (T.Z i j b) (request T.score i j b) Q ∧
    δ ≤ C*(d:ℝ)^(-(1/8:ℝ)) ∧
    (2*r)^2 ≤ C*Real.log (2*d) * radius d i ^ 2 / (d:ℝ)^2 := by
  intro i hi j hj b
  obtain ⟨δ,r,Q,hQ,hc,hδ,hr⟩ := (T.edge ⟨i,hi⟩ j).cross b
  obtain ⟨J,_,hJ⟩ := hc.pull (T.preserved (i+1) j hi hj)
  obtain ⟨hl,hr'⟩ := child_width i j hi hj
  refine ⟨δ,r,J,?_,hδ,hr⟩
  rw [T.z_restrict i j hi b]
  unfold request
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    rw [T.score_eq hi.le hr',T.vr i hi j]
    exact hJ
  · simp only [ite_true]
    rw [T.score_eq hi.le hl,T.vl i hi j]
    exact hJ

/-- The score identity is pointwise, including draws on which an earlier
test failed. -/
theorem update : ∀ i < 8, ∀ j < width (i+1), ∀ w,
    T.score (i+1) j w = T.score i (2*j) w + T.score i (2*j+1) w +
      displacement (K.chart L) (T.Z i j false) w +
      displacement (K.chart L) (T.Z i j true) w := by
  intro i hi j hj w
  obtain ⟨hl,hr⟩ := child_width i j hi hj
  rw [T.score_eq hi hj,T.score_eq hi.le hl,T.score_eq hi.le hr,T.vl i hi j,T.vr i hi j]
  rw [T.z_restrict i j hi false,T.z_restrict i j hi true]
  exact (T.edge ⟨i,hi⟩ j).update (T.view (i+1) j w)

end ConvexMix.Body.Tower

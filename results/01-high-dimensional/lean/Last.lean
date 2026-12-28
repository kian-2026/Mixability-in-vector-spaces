import TreeView

/-! Resampling one whole terminal history fixes the requested shift and
retains the iid law of all eight candidates on the resampled side. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body.Tower
open ConvexMix.Group
variable {d n m : ℕ} {K : Body d} {t : Measure K.K} {C : ℝ}
    {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Sized d n}
    (T : K.Tower L t m C S)

theorem yMeas (b : Bool) (k : Fin 8) : Measurable (T.Y b k) := by
  cases b
  · exact ((T.N 8 0).yLaw k).1.comp measurable_fst
  · exact ((T.N 8 1).yLaw k).1.comp measurable_snd

theorem last (b : Bool) :
    ∃ Q : T.Ω → Measure T.Ω, Disintegrates T.law Q ∧
      ∀ᵐ w ∂T.law, iIndepFun (T.Y b) (Q w) ∧
        (∀ᵐ u ∂Q w, lastRequest T.score b u = lastRequest T.score b w) ∧
        ∀ j, (Q w).map (T.Y b j) = t := by
  cases b
  · refine ⟨fixedSecond (T.N 8 0).P, fixedSecond_dis, Eventually.of_forall ?_⟩
    intro w
    refine ⟨indep_map measurable_prodMk_right (T.yMeas false) (T.N 8 0).yInd, ?_, ?_⟩
    · filter_upwards [ae_map_mem_range (μ := (T.N 8 0).P) (f := fun x : (T.N 8 0).Ω => (x,w.2))
        (measurableEmbedding_prod_mk_right w.2).measurableSet_range measurable_prodMk_right.aemeasurable] with u hu
      obtain ⟨x,rfl⟩ := hu
      simp only [lastRequest, Bool.false_eq_true, ite_false,
        T.score_eq (by decide : 8 ≤ 8) (by decide : 1 < width 8), T.view1]
      rfl
    · intro j
      rw [fixedSecond, Measure.map_map (T.yMeas _ j) measurable_prodMk_right]
      exact ((T.N 8 0).yLaw j).2
  · refine ⟨fixedFirst (T.N 8 1).P, fixedFirst_dis, Eventually.of_forall ?_⟩
    intro w
    refine ⟨indep_map measurable_prodMk_left (T.yMeas true) (T.N 8 1).yInd, ?_, ?_⟩
    · simp only [lastRequest, ite_true,
        T.score_eq (by decide : 8 ≤ 8) (by decide : 0 < width 8), T.view0]
      exact fixedFirst_const (fun x => aim (radius d 8) ((T.N 8 0).score x)) w
    · intro j
      rw [fixedFirst, Measure.map_map (T.yMeas _ j) measurable_prodMk_left]
      exact ((T.N 8 1).yLaw j).2

end ConvexMix.Body.Tower

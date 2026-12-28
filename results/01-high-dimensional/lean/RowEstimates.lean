import CompletedRows
import RowTransport

/-! Proposition 2. Construct the two concrete sample types needed by the
numerical proof. The cost of a tilted input is obtained by a coupling,
and every row uses the same measurable schedule without looking at its
partner row. -/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Schedule
variable {d D : ℕ} {P F B C : ℝ} (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem four_rows_transport (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (h : RowTransport (K.uniform.map (K.white L))) (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995) :
    K.FourRowEstimates P D F B C := by
  intro n hn _ s f hf u hu hu' σ hσ
  obtain ⟨V⟩ := seed_of_transport K L (by omega) hi h (m := n) (by omega)
  exact K.tilted_from_seed L hd hi hp hP hF hF' hn s V hf hu hu' hσ

theorem untilted_rows_transport (hd : 9000 ≤ d) (hp : 0 ≤ P)
    (h : ∀ Q : Body d, Q.K ⊆ K.K → ∃ L, Geometry.Iso Q.uniform (Q.white L) ∧
      Poincare Q.uniform (Q.white L) P ∧ RowTransport (Q.uniform.map (Q.white L)))
    (hF' : 1-F ≤ 0.995) : K.UntiltedEstimates P D F B C := by
  intro n hn _ s m hm _ Q hQ
  obtain ⟨A,hi,hP,ht⟩ := h Q hQ
  have hn' : (9000:ℝ) ≤ n := by exact_mod_cast (show 9000 ≤ n by omega)
  have hm' : (8000:ℝ) ≤ m := by linarith
  obtain ⟨V⟩ := seed_of_transport Q A (by omega) hi ht (m := m) (by exact_mod_cast hm')
  exact Q.untilted_from_seed A hd hi hp hP hF' hn s hm V

theorem four_rows (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (h : SteinInput (K.uniform.map (K.white L))) (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995) :
    K.FourRowEstimates P D F B C :=
  K.four_rows_transport L hd hi hp hP (RowTransport.of_stein K L (by omega) hi h) hF hF'

theorem untilted_rows (hd : 9000 ≤ d) (hp : 0 ≤ P)
    (h : ∀ Q : Body d, Q.K ⊆ K.K → ∃ L, Geometry.Iso Q.uniform (Q.white L) ∧
      Poincare Q.uniform (Q.white L) P ∧ SteinInput (Q.uniform.map (Q.white L)))
    (hF' : 1-F ≤ 0.995) : K.UntiltedEstimates P D F B C := by
  apply K.untilted_rows_transport hd hp _ hF'
  intro Q hQ
  obtain ⟨A,hi,hP,ht⟩ := h Q hQ
  exact ⟨A,hi,hP,RowTransport.of_stein Q A (by omega) hi ht⟩
end ConvexMix.Body

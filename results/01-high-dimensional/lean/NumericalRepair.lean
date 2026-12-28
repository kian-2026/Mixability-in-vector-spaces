import ExactRepair
import VolumeRows

/-! Exact replacement at the explicit thresholds. The anchor law has
a special first marginal; the other positions are symmetrized. -/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open Schedule AnchorTail

variable {d m : ℕ} {P : ℝ} (K : Body d)

theorem numerical_partners (hr : Range d P) (h : VolumeGap d P) (hm : d ≤ m) :
    ∃ t : Measure K.K, Mix K.coords m t ∧
      ∀ S, MeasurableSet S → t.real S ≤ 2*K.uniform.real S := by
  have hd : 9000 ≤ d := by rcases hr with h | h <;> omega
  have hf : 0.995*((m+1:ℕ):ℝ) ≤ m := by
    have : (9000:ℝ) ≤ m := by exact_mod_cast (show 9000 ≤ m by omega)
    push_cast
    linarith
  obtain ⟨A,hi,hp⟩ := h K
  have hx : ∃ q : Measure (Row K.coords m), IsProbabilityMeasure q ∧
      ∀ S, MeasurableSet S → ∑ i, q.real (ev i ⁻¹' S) ≤ (m:ℝ)*1.08*K.uniform.real S := by
    rcases hr with ⟨hD,rfl⟩|⟨hD,rfl⟩
    · obtain ⟨s⟩ := plan9000 (m+1) (by omega)
      exact K.proposition2_partners A hd hi (by norm_num) hp (by omega)
        (by norm_num) hD (by norm_num) (by norm_num) (by norm_num) s partner9000 hf
    · obtain ⟨s⟩ := plan14000 (m+1) (by omega)
      exact K.proposition2_partners A hd hi (by norm_num) hp (by omega)
        (by norm_num) hD (by norm_num) (by norm_num) (by norm_num) s partner14000 hf
  obtain ⟨q,hq,h⟩ := hx
  obtain ⟨t,_,ht,he⟩ := rotate q (by omega) one_pos (by simp)
  refine ⟨t,ht,fun S hS => ?_⟩
  rw [he S hS,div_one,marg]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply (div_le_iff₀ hm').mpr
  exact (h S hS).trans (by nlinarith [mul_nonneg hm'.le (measureReal_nonneg (μ := K.uniform) (s := S))])

theorem numerical_repair (hr : Range d P) (h : VolumeGap d P) (hm : d ≤ m) :
    ∀ β : Measure K.K, IsFiniteMeasure β → β ≪ K.uniform →
      Integrable (fun x => (K.atRay m x)⁻¹) β →
      ∃ (R : Measure (Row K.coords (m+1))) (γ : Measure K.K),
        IsFiniteMeasure R ∧ R.real univ = (↑(m+1 : ℕ) : ℝ) * β.real univ ∧
        IsFiniteMeasure γ ∧ γ.real univ = m * β.real univ ∧
        ∀ s, MeasurableSet s → marg R s = β.real s + γ.real s ∧
          γ.real s ≤ 2*(m:ℝ)*(∫ x, (K.atRay m x)⁻¹ ∂β)*K.uniform.real s := by
  have hd : 9000 ≤ d := by rcases hr with h | h <;> omega
  have := K.rowsCompact (m+1)
  have hpos := (K.depth_unconditional hd hm).1
  apply anchored_replacement (hpos.mono (fun _ hi => (inv_pos.mpr hi).le))
  filter_upwards [hpos] with x hx
  obtain ⟨Q,hi,hy,hv⟩ := K.positive_depth_cut (y := K.reflected m x) hx
  obtain ⟨t,ht,hu⟩ := Q.numerical_partners hr h hm
  apply lift_cut hi hv _ ht hu
  rw [hy]
  exact K.reflected_eq (by omega) x

end ConvexMix.Body

import WangHigh
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
  [BorelSpace X] {d m : ℕ} {c : Fin d → X → ℝ}

theorem anchored_replacement [CompactSpace (Row c (m+1))]
    {μ : Measure X} [IsProbabilityMeasure μ] {H : X → ℝ}
    (hp : ∀ᵐ x ∂μ, 0 ≤ H x) (ha : ∀ᵐ x ∂μ, AnchorAt c m μ x (H x)) :
    ∀ β : Measure X, IsFiniteMeasure β → β ≪ μ → Integrable H β →
      ∃ (R : Measure (Row c (m+1))) (γ : Measure X),
        IsFiniteMeasure R ∧ R.real univ = (↑(m+1 : ℕ) : ℝ) * β.real univ ∧
        IsFiniteMeasure γ ∧ γ.real univ = m * β.real univ ∧
        ∀ s, MeasurableSet s → marg R s = β.real s + γ.real s ∧
          γ.real s ≤ 2*(m:ℝ)*(∫ x, H x ∂β)*μ.real s := by
  intro β hβ ac hint
  obtain ⟨W,hW,mass,first,rest⟩ := aggregate_anchors (c := c) (μ := μ) (m := m)
    hint (ac hp) (ac ha)
  let R := (↑(m+1 : ℕ) : ENNReal) • W
  let γ := ∑ i : Fin m, W.map (ev i.succ)
  have hR : IsFiniteMeasure R :=
    ⟨lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by simp : (↑(m+1 : ℕ) : ENNReal) ≠ ⊤)
      (measure_ne_top W univ))⟩
  have eq (U) : R.real U = (↑(m+1 : ℕ) : ℝ)*W.real U := by
    simp only [R,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have hγ : IsFiniteMeasure γ := by unfold γ; infer_instance
  refine ⟨R,γ,hR,?_,hγ,?_,?_⟩
  · rw [eq]
    simp only [Measure.real_def, mass]
  · unfold γ
    rw [Measure.real_def, Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    simp [Measure.map_apply (mev _) MeasurableSet.univ, mass, Measure.real_def]
  intro s hs
  have hg : γ.real s = ∑ i : Fin m, W.real (ev i.succ ⁻¹' s) := by
    unfold γ
    rw [Measure.real_def, Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg ENNReal.toReal (Measure.map_apply (mev i.succ) hs)
  rw [hg]
  constructor
  · have h0 : W.real (ev 0 ⁻¹' s) = β.real s := by
      rw [Measure.real_def, ← Measure.map_apply (mev 0) hs, first, Measure.real_def]
    simp only [marg, eq, ← Finset.mul_sum, Fin.sum_univ_succ, h0]
    field_simp
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => rest i s hs)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)


namespace Body
open ConvexMix.Group

/-- Replacement with the prescribed inverse depth, including the total mass
of the non-anchor positions. No integral of a different envelope is used. -/
theorem lemma4_repair :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ m, d ≤ m → m ≤ 2*d →
      ∀ β : Measure K.K, IsFiniteMeasure β → β ≪ K.uniform →
        Integrable (fun x => (K.atRay m x)⁻¹) β →
        ∃ (R : Measure (Row K.coords (m+1))) (γ : Measure K.K),
          IsFiniteMeasure R ∧ R.real univ = (↑(m+1 : ℕ) : ℝ) * β.real univ ∧
          IsFiniteMeasure γ ∧ γ.real univ = m * β.real univ ∧
          ∀ s, MeasurableSet s → marg R s = β.real s + γ.real s ∧
            γ.real s ≤ 2*(m:ℝ)*(∫ x, (K.atRay m x)⁻¹ ∂β)*K.uniform.real s := by
  obtain ⟨H,hH,hx⟩ := analysis_of_estimates boundary_verified.functional gaussian_estimate
  have hC : 3 ≤ jointBudget 1 1 H := (le_max_left _ _).trans (le_max_left _ _)
  have hC' : 0 < jointBudget 1 1 H := by linarith
  have ht := sampling_data hC' (sampling_from_parts one_pos le_rfl hH hx joint_assembly)
  have hA := groupFactor_pos (by linarith [le_pairFactor hC'] : 0 < pairFactor (jointBudget 1 1 H))
  have hs := (rate_zero (blockConstant (groupFactor (pairFactor (jointBudget 1 1 H))))).eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)
  apply eventually_atTop.1
  filter_upwards [ht,hs,eventually_group_log,eventually_ge_atTop 9000] with d h₁ h₂ h₃ hd
  intro K m hm hu
  have := K.rowsCompact (m+1)
  have hpos := (K.depth_unconditional hd hm).1
  apply anchored_replacement (hpos.mono (fun _ hi => (inv_pos.mpr hi).le))
  filter_upwards [hpos] with x hx
  obtain ⟨Q,hi,hy,hv⟩ := K.positive_depth_cut (y := K.reflected m x) hx
  have block := blockEstimate_of_grouped hA (by omega) hm h₃ Q.reg ((h₁ Q).2 m hm (by omega))
  apply anchor_of_blocks (by omega) le_rfl le_rfl (blockConstant_pos hA) (by omega)
    hm (by omega) h₂ hi hv _ block
  rw [hy]
  exact K.reflected_eq (by omega) x

end Body
end ConvexMix

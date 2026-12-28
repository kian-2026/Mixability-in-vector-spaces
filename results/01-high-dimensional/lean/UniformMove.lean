import WangHigh

/-! Uniform constants and joint measurability for every prescribed
displacement, independently of the number of rows or their lengths. -/
open MeasureTheory ProbabilityTheory Metric
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Group

theorem lemma3_shift :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ (K : Body d)
      (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      Geometry.Iso K.uniform (K.white L) →
      ∀ {a b R : ℝ}, 0 < a → 0 < R → 8*R ≤ a*(1/128:ℝ)^3 →
      ∀ ν : Measure K.K, IsProbabilityMeasure ν → Band K.uniform a b ν →
      ∃ W : Kernel ((closedBall (0:EuclideanSpace ℝ (Fin d)) R) × K.K) K.K,
        IsMarkovKernel W ∧ ∀ w, OneMove K.uniform ν (K.white L)
          (4*R/(1/128:ℝ)^3) (8*(c*Real.sqrt (Real.log (2*d)))*R/(a*(1/128:ℝ)^3)) w.val
          (ν.compProd (W.comap (Prod.mk w) measurable_prodMk_left)) := by
  obtain ⟨b₀,hb₀,hh⟩ := KLS.klsConjecture
  let c := (b₀*Real.sqrt (Real.log 2))⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro d hd K L iso a b R ha hR hs ν hν ht
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hi : Function.Injective (K.white L) :=
    fun _ _ he => Subtype.ext (sub_left_inj.mp (L.injective he))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_pos (show 1 < (2*(d:ℝ)) by linarith)
  have hψ : 0 < c * Real.sqrt (Real.log (2*d)) := by positivity
  have hg : Shift.CompactGrowth K.uniform (K.white L) (c * Real.sqrt (Real.log (2*d))) := by
    refine K.growth_of_cheeger L hψ (le_trans ?_ (hh d (by omega) _ (K.kls_measure L iso)))
    rw [← ENNReal.ofReal_inv_of_pos hψ]
    apply ENNReal.ofReal_le_ofReal
    unfold c
    field_simp
    exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith))
  have hac := K.white_ac L (ν := K.uniform) (a := 1) (b := 1) (fun s _ => by simp)
  have cheeg := (hg.functional hψ.le hf hac).one.localized hf hψ.le
  exact oneMove_kernel hf hi (K.centered_chart L K.center) ha hψ (by norm_num)
    hR hs (Shift.cheeger_expansion hf hψ (by positivity) cheeg)
    ht (K.caps_iso L iso (BM.all_volumes d))

end ConvexMix.Body

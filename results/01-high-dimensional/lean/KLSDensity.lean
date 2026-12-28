import KLSBridge

/-!
# Compatibility with the density-based Cheeger statement

A body has the extended convex potential log |K| on K and infinity
off K. We verify the exact density convention of KLS.IsKLSMeasure.
-/
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem kls_density : KLS.HasLogConcaveDensity (K.uniform.map (K.white L)) := by
  classical
  let S := K.imageBody L
  let c := Real.log (volume.real S)
  let V := fun z : E => if z ∈ S then (c : WithTop ℝ) else ⊤
  have hc : IsCompact S := K.imageBody_compact L
  have hv : 0 < volume.real S := K.imageBody_pos L
  have hep (z : E × ℝ) : V z.1 ≤ (z.2 : WithTop ℝ) ↔ z.1 ∈ S ∧ c ≤ z.2 := by
    by_cases hz : z.1 ∈ S <;> simp [V,hz]
  have he : (fun x => KLS.expNegPotential (V x)) =
      S.indicator (fun _ => ENNReal.ofReal ((volume.real S)⁻¹)) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      simp [V,hx,KLS.expNegPotential,c,Real.exp_neg,Real.exp_log hv]
    · simp [V,hx,KLS.expNegPotential]
  refine ⟨V,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hs
    have hx' := (hep x).mp hx
    have hy' := (hep y).mp hy
    refine (hep _).mpr ⟨K.imageBody_convex L hx'.1 hy'.1 ha hb hs,?_⟩
    change c ≤ a*x.2 + b*y.2
    calc
      _ = a*c+b*c := by rw [← add_mul,hs,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
  · rw [he]
    exact measurable_const.indicator hc.measurableSet
  rw [he,withDensity_indicator hc.measurableSet,withDensity_const]
  have hm : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  ext A hA
  rw [Measure.map_apply hm hA,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA]
  have hn : volume (A ∩ S) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt hc.measure_lt_top).ne
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← Measure.real_def,
    K.white_volume L A hA,inter_comm,div_eq_mul_inv,mul_comm]
  rfl

theorem kls_measure (hi : Geometry.Iso K.uniform (K.white L)) :
    KLS.IsKLSMeasure (K.uniform.map (K.white L)) :=
  ⟨(K.kls_admissible L hi).isProb,
    K.white_ac L (ν := K.uniform) (a := 1) (b := 1) (fun s _ => by simp),
    K.kls_density L,(K.kls_admissible L hi).isotropic⟩

end ConvexMix.Body
namespace ConvexMix

/-- The geometric KLS statement is sufficient. The Poincaré endpoint
alone does not supply this input by definitional reduction. -/
theorem boundary_of_kls (h : KLS.KLSConjecture) : BoundaryEstimate := by
  obtain ⟨b,hb,hh⟩ := h
  let c := (b*Real.sqrt (Real.log 2))⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.sqrt (Real.log 2) := by positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun d hd K L hi => ?_⟩
  have hs := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ d by exact_mod_cast hd))
  have hp := h₂.trans_le hs
  refine K.growth_of_cheeger L (by positivity) (le_trans ?_ (hh d (by omega) _ (K.kls_measure L hi)))
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold c
  field_simp
  exact hs
end ConvexMix

import HalfVolume
import CheegerGap
import ShiftedMAD

/-!
Apply the one-dimensional shifted mean deviation estimate to each linear
projection. Nonzero projections are atomless. Consequently a median splits
the two strict half-lines into equal masses. The centered variance is
computed in the original isotropic chart, before shifting by the median.
-/
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem projection_no_atoms (v : E →L[ℝ] ℝ) (hv : v ≠ 0) (m : ℝ) :
    ∀ᵐ x ∂K.uniform, v (K.white L x) ≠ m := by
  let w := v.comp L.toContinuousLinearMap
  have hw : w ≠ 0 := by
    intro h
    apply hv
    ext z
    have he : w (L.symm z) = 0 := by rw [h]; rfl
    simpa [w] using he
  rw [ae_iff,← measureReal_eq_zero_iff,uniform_real]
  have hs : Subtype.val '' {x : K.K | ¬ v (K.white L x) ≠ m} ⊆
      {z : V | w (z-K.centroid) = m} := by
    rintro _ ⟨x,hx,rfl⟩
    exact not_not.mp hx
  rw [Measure.real_def,measure_mono_null hs (plane_null K.centroid hw m)]
  simp

theorem projection_median (v : E →L[ℝ] ℝ) (hv : v ≠ 0) :
    ∃ m : ℝ, Tail.surv K.uniform (fun x => v (K.white L x) - m) 0 = 1/2 ∧
      Tail.surv K.uniform (fun x => -(v (K.white L x) - m)) 0 = 1/2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let g (x : K.K) := v (K.white L x)
  have hg : Continuous g :=
    v.continuous.comp (L.continuous.comp (continuous_subtype_val.sub continuous_const))
  obtain ⟨m,h₁,h₂⟩ := Shift.median (μ := K.uniform) hg
  have he : {x | m ≤ g x} =ᵐ[K.uniform] {x | g x ≤ m}ᶜ := by
    filter_upwards [K.projection_no_atoms L v hv m] with x hx
    apply propext
    change m ≤ g x ↔ ¬ g x ≤ m
    exact ⟨fun h => not_le.mpr (lt_of_le_of_ne h hx.symm),fun h => (lt_of_not_ge h).le⟩
  have hl : MeasurableSet {x | g x ≤ m} := measurableSet_le hg.measurable measurable_const
  have hu : MeasurableSet {x | m ≤ g x} := measurableSet_le measurable_const hg.measurable
  have hsum := (measureReal_congr he).trans (probReal_compl_eq_one_sub (μ := K.uniform) hl)
  have hp : {x | 0 < g x - m} = {x | g x ≤ m}ᶜ := by ext; simp [sub_pos]
  have hn : {x | 0 < -(g x - m)} = {x | m ≤ g x}ᶜ := by ext; simp
  refine ⟨m,?_,?_⟩
  · change K.uniform.real {x | 0 < g x - m} = _
    rw [hp,probReal_compl_eq_one_sub (μ := K.uniform) hl]
    linarith
  · change K.uniform.real {x | 0 < -(g x - m)} = _
    rw [hn,probReal_compl_eq_one_sub (μ := K.uniform) hu]
    linarith

theorem projection_variance (iso : Geometry.Iso K.uniform (K.white L))
    (v : E →L[ℝ] ℝ) (m : ℝ) :
    (∫ x, (v (K.white L x)-m)^2 ∂K.uniform) -
    (∫ x, v (K.white L x)-m ∂K.uniform)^2 = ‖v‖^2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let g (x : K.K) := v (K.white L x)
  let u := (InnerProductSpace.toDual ℝ E).symm v
  have hu (x : K.K) : g x = ⟪K.white L x,u⟫ := by
    rw [real_inner_comm]
    simp [u,g,InnerProductSpace.toDual_symm_apply]
  have he : (∫ x, g x ∂K.uniform) = 0 := by simp_rw [hu]; exact K.white_mean L u
  have hs : (∫ x, g x^2 ∂K.uniform) = ‖v‖^2 := by
    simp_rw [hu]
    rw [iso.all_sq u,(show ‖u‖ = ‖v‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map v)]
  have hg : Continuous g :=
    v.continuous.comp (L.continuous.comp (continuous_subtype_val.sub continuous_const))
  have hi : Integrable g K.uniform :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => g x^2) K.uniform :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (x : K.K) : (g x-m)^2 = g x^2 - (2*m)*g x + m^2 := by ring
  change (∫ x, (g x-m)^2 ∂K.uniform) - (∫ x, g x-m ∂K.uniform)^2 = _
  simp_rw [eq]
  rw [integral_add (f := fun x => g x^2 - (2*m)*g x)
    (hj.sub (hi.const_mul (2*m))) (integrable_const _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_sub hi (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul,he,hs]
  ring

theorem white_mad1482 (iso : Geometry.Iso K.uniform (K.white L))
    (v : E →L[ℝ] ℝ) (t : ℝ) :
    ‖v‖ / 1.482 ≤ ∫ x, |v (K.white L x) - t| ∂K.uniform := by
  have hn : 0 ≤ ∫ x, |v (K.white L x) - t| ∂K.uniform :=
    integral_nonneg (fun _ => abs_nonneg _)
  by_cases hv : v = 0
  · rw [hv,norm_zero,zero_div]
    rw [hv] at hn; exact hn
  obtain ⟨m,h₀,h₁⟩ := K.projection_median L v hv
  let w := v.comp L.toContinuousLinearMap
  let f (x : K.K) := v (K.white L x) - m
  have hl : Tail.LC K.uniform f := by
    simpa only [f,white,w,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,sub_eq_add_neg] using K.log_affine (BM.all_volumes d) w (-m)
  have hr : Tail.LC K.uniform (fun x => -f x) := by
    have eq : (fun x => -f x) = (fun x : K.K => (-w) (x.val-K.centroid)+m) := by
      funext x
      change -(v (K.white L x)-m) = -v (K.white L x)+m
      ring
    rw [eq]
    exact K.log_affine (BM.all_volumes d) (-w) m
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf : Continuous f :=
    (v.continuous.comp (L.continuous.comp (continuous_subtype_val.sub continuous_const))).sub
      continuous_const
  have hi : Integrable f K.uniform :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ x, |f x| ≤ M := fun x => by simpa using hM x (mem_univ x)
  have hs := Tail.shifted_mad1482 hl hr h₀ h₁ hf.measurable hi hb (t-m)
  have he (x : K.K) : f x-(t-m) = v (K.white L x)-t := by unfold f; ring
  simp_rw [he] at hs
  have hvar : (∫ x, f x ^2 ∂K.uniform) - (∫ x, f x ∂K.uniform)^2 = ‖v‖^2 :=
    K.projection_variance L iso v m
  rw [hvar] at hs
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1.482)).mpr
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (by norm_num))).mp
  rw [mul_pow,mul_comm]
  exact hs

theorem white_mad (iso : Geometry.Iso K.uniform (K.white L))
    (v : E →L[ℝ] ℝ) (t : ℝ) :
    ‖v‖ * 2/3 ≤ ∫ x, |v (K.white L x) - t| ∂K.uniform := by
  refine le_trans ?_ (K.white_mad1482 L iso v t)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.482)]
  norm_num
  linarith [norm_nonneg v]

theorem white_half_cuts (iso : Geometry.Iso K.uniform (K.white L))
    : K.HalfCuts (fun x => ‖K.white L x‖) :=
  K.halfCuts_of_mad L iso (K.white_mad L iso)

end ConvexMix.Body

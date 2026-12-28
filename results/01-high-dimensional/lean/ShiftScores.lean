import WhiteMAD
import KLSBridge
import KLS.FullQuadraticVarianceBound

/-!
# Two directional density perturbations

For each unit direction in an isotropic body the median sign gives the
pair (1.482, 1.482). Centering a clipped linear functional gives (6.3, 1.04).
The fourth moment used in clipping follows from the rank-one instance of
the KLS quadratic variance theorem, independently of a Poincaré bound.
-/

open MeasureTheory Filter Set
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

namespace ConvexMix

variable {X : Type*} [MeasurableSpace X]

/-- A centered bounded scalar perturbation with the specified L² budget
and unit or better expectation against a given projection. -/
def DirectionalScore (μ : Measure X) (Z : X → ℝ) (α κ : ℝ) : Prop :=
  ∃ q : X → ℝ, Measurable q ∧ (∫ x, q x ∂μ) = 0 ∧ (∀ x, |q x| ≤ α) ∧
    (∫ x, q x ^ 2 ∂μ) ≤ κ ^ 2 ∧ 1 ≤ ∫ x, q x * Z x ∂μ

namespace DirectionalScore

variable {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → ℝ}

/-- A strict upper half of mass one half suffices. On the level set itself
we choose the lower sign. -/
theorem of_median (hz : Measurable Z) (hi : Integrable Z μ) {m a : ℝ}
    (ha : 0 < a) (hm : μ.real {x | 0 < Z x - m} = 1/2)
    (hd : 1/a ≤ ∫ x, |Z x - m| ∂μ) : DirectionalScore μ Z a a := by
  classical
  let S := {x | 0 < Z x - m}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hz.sub measurable_const)
  let q (x : X) := S.indicator (fun _ => 2*a) x - a
  have hq : Measurable q := (measurable_const.indicator hS).sub measurable_const
  have hqi : Integrable q μ := ((integrable_const _).indicator hS).sub (integrable_const _)
  have hq0 : (∫ x, q x ∂μ) = 0 := by
    unfold q
    rw [integral_sub ((integrable_const _).indicator hS) (integrable_const _),
      integral_indicator_const _ hS, integral_const, probReal_univ, one_smul, smul_eq_mul]
    change μ.real S = 1/2 at hm
    rw [hm]
    ring
  have hqa (x : X) : |q x| = a := by
    by_cases hx : x ∈ S
    · simp [q, hx, two_mul, abs_of_pos ha]
    · simp [q, hx, abs_of_pos ha]
  have hprod (x : X) : q x * Z x = a * |Z x - m| + q x * m := by
    by_cases hx : x ∈ S
    · rw [abs_of_pos (show 0 < Z x - m from hx)]
      simp only [q, indicator_of_mem hx]
      ring
    · rw [abs_of_nonpos (not_lt.mp (show ¬0 < Z x - m from hx))]
      simp only [q, indicator_of_notMem hx]
      ring
  refine ⟨q, hq, hq0, fun x => (hqa x).le, ?_, ?_⟩
  · have he (x : X) : q x ^ 2 = a ^ 2 := by rw [← sq_abs, hqa]
    simp_rw [he]
    rw [integral_const, probReal_univ, one_smul]
  · simp_rw [hprod]
    rw [integral_add (f := fun x => a * |Z x - m|) ((hi.sub (integrable_const m)).abs.const_mul a) (hqi.mul_const m),
      integral_const_mul, integral_mul_const, hq0, zero_mul, add_zero]
    exact (div_le_iff₀' ha).mp hd

private def clip6 (z : ℝ) := max (-6) (min 6 z)

private theorem clip6_bounds (z : ℝ) :
    |clip6 z| ≤ 6 ∧ clip6 z ^ 2 ≤ z ^ 2 ∧ |clip6 z - z| ≤ z ^ 2 / 24 ∧
    z ^ 2 - z ^ 4 / 243 ≤ clip6 z * z := by
  rcases le_or_gt z (-6) with h | h
  · have he : clip6 z = -6 :=
      max_eq_left ((min_le_right (6:ℝ) z).trans h)
    rw [he, abs_of_nonneg (sub_nonneg.mpr h)]
    have ht : 0 ≤ (-z)*(-z+18)*(-z-9)^2 := by
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · nlinarith
    · linarith [sq_nonneg (z+12)]
    · linarith only [ht]
  rcases le_or_gt z 6 with h' | h'
  · rw [show clip6 z = z from (by simp [clip6, min_eq_right h', max_eq_right h.le])]
    exact ⟨abs_le.mpr ⟨h.le,h'⟩, le_rfl, by rw [sub_self,abs_zero]; positivity,
      by nlinarith [show 0 ≤ z^4 by positivity]⟩
  · rw [show clip6 z = 6 from (by simp [clip6, min_eq_left h'.le]),
      abs_of_nonpos (sub_nonpos.mpr h'.le)]
    have ht : 0 ≤ z*(z+18)*(z-9)^2 := by
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · nlinarith
    · linarith [sq_nonneg (z-12)]
    · linarith only [ht]

omit [IsProbabilityMeasure μ] in
theorem mono {α κ A K : ℝ} (h : DirectionalScore μ Z α κ)
    (hα : α ≤ A) (hκ : κ ^ 2 ≤ K ^ 2) : DirectionalScore μ Z A K := by
  obtain ⟨q, hq, h0, h1, h2, hp⟩ := h
  exact ⟨q, hq, h0, fun x => (h1 x).trans hα, h2.trans hκ, hp⟩

variable [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]

private theorem cint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The clipped linear choice only uses the first, second and fourth moments. -/
theorem of_fourth_margin (hz : Continuous Z) (h0 : (∫ x, Z x ∂μ) = 0)
    (h2 : (∫ x, Z x ^ 2 ∂μ) = 1) (h4 : (∫ x, Z x ^ 4 ∂μ) ≤ 9) :
    DirectionalScore μ Z 6.28 1.039 := by
  let f (x : X) := clip6 (Z x)
  let m := ∫ x, f x ∂μ
  have hf : Continuous f := continuous_const.max (continuous_const.min hz)
  have hb : |m| ≤ 1/24 := by
    have h := integral_mono (μ := μ) (cint (hf.sub hz).abs) (cint ((hz.pow 2).div_const 24))
      (fun x => (clip6_bounds (Z x)).2.2.1)
    have h' := abs_integral_le_integral_abs.trans h
    simp only [Pi.sub_apply,Pi.pow_apply] at h'
    rw [integral_sub (cint hf) (cint hz), h0, sub_zero, integral_div, h2] at h'
    exact h'
  have hv : (∫ x, (f x - m)^2 ∂μ) ≤ 1 := by
    have hf2 : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ht := integral_mono (μ := μ) (cint (hf.pow 2)) (cint (hz.pow 2))
      (fun x => (clip6_bounds (Z x)).2.1)
    simp only [Pi.pow_apply] at ht
    rw [h2] at ht
    unfold m
    rw [← ProbabilityTheory.variance_eq_integral hf.aemeasurable,
      ProbabilityTheory.variance_eq_sub hf2]
    exact (sub_le_self _ (sq_nonneg _)).trans ht
  have hp : 26/27 ≤ ∫ x, f x * Z x ∂μ := by
    have h := integral_mono (μ := μ) (cint ((hz.pow 2).sub ((hz.pow 4).div_const 243)))
      (cint (hf.mul hz)) (fun x => (clip6_bounds (Z x)).2.2.2)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (cint (hz.pow 2)) (cint ((hz.pow 4).div_const _)), integral_div] at h
    simp only [Pi.pow_apply, Pi.mul_apply, h2] at h
    linarith
  refine ⟨fun x => (27/26)*(f x - m),
    (measurable_const.mul (hf.measurable.sub measurable_const)), ?_, ?_, ?_, ?_⟩
  · rw [integral_const_mul, integral_sub (cint hf) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    simp [m]
  · intro x
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 27/26)]
    have h : |f x| ≤ 6 := (clip6_bounds (Z x)).1
    linarith only [abs_sub (f x) m, hb, h]
  · simp_rw [mul_pow]
    rw [integral_const_mul]
    linarith
  · have he (x : X) : 27/26*(f x - m)*Z x = 27/26*(f x*Z x - m*Z x) := by ring
    simp_rw [he]
    rw [integral_const_mul, integral_sub (f := fun x => f x * Z x) (cint (hf.mul hz)) ((cint hz).const_mul m),
      integral_const_mul, h0]
    linarith

theorem of_fourth (hz : Continuous Z) (h0 : (∫ x, Z x ∂μ) = 0)
    (h2 : (∫ x, Z x ^ 2 ∂μ) = 1) (h4 : (∫ x, Z x ^ 4 ∂μ) ≤ 9) :
    DirectionalScore μ Z 6.3 1.04 :=
  (of_fourth_margin hz h0 h2 h4).mono (by norm_num) (by norm_num)

end DirectionalScore

namespace Body
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem white_continuous_score : Continuous (K.white L) :=
  L.continuous.comp (continuous_subtype_val.sub continuous_const)

/-- Rank-one quadratic variance is the fourth moment minus one. -/
theorem projection_fourth_le_nine (hi : Geometry.Iso K.uniform (K.white L))
    (u : E) (hu : ‖u‖ = 1) :
    (∫ x, ⟪K.white L x, u⟫ ^ 4 ∂K.uniform) ≤ 9 := by
  let ν := K.uniform.map (K.white L)
  have ha : KLS.admissibleMeasure ν := K.kls_admissible L hi
  have : IsProbabilityMeasure ν := ha.isProb
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j => u i * u j
  have hs : M.IsSymm := Matrix.IsSymm.ext fun i j => mul_comm _ _
  have hnorm : KLS.matrixFrobeniusSq M = 1 := by
    unfold KLS.matrixFrobeniusSq M
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
      ← EuclideanSpace.real_norm_sq_eq, hu, one_pow, one_mul]
  have hform : KLS.matrixQuadratic M = (fun x : E => ⟪x, u⟫ ^ 2) := by
    funext x
    rw [KLS.matrixQuadratic, KLS.inner_eq_coordinate_sum, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [M]
    ring
  obtain ⟨ht, hv⟩ := ha.quadraticVarianceEight_unconditional M hs
  rw [ProbabilityTheory.variance_eq_sub ht, hform, hnorm] at hv
  simp only [Pi.pow_apply, ← pow_mul, show 2*2 = 4 by decide,
    ha.isotropic.integral_inner_sq, hu] at hv
  have h4 : (∫ x, ⟪x, u⟫ ^ 4 ∂ν) ≤ 9 := by linarith
  have hc : Continuous (fun x : E => ⟪x, u⟫ ^ 4) := by fun_prop
  unfold ν at h4
  rwa [integral_map (K.white_continuous_score L).aemeasurable hc.aestronglyMeasurable] at h4


/-- Retain enough slack in the ratio estimate to permit a finite cover
of the unit sphere in the subsequent vector argument. -/
theorem median_score_margin (hi : Geometry.Iso K.uniform (K.white L))
    (u : E) (hu : ‖u‖ = 1) :
    DirectionalScore K.uniform (fun x => ⟪K.white L x, u⟫) 1.48199 1.48199 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let v := InnerProductSpace.toDual ℝ E u
  have hv : ‖v‖ = 1 := (InnerProductSpace.toDual ℝ E).norm_map u |>.trans hu
  have hv' : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  obtain ⟨m, hm, hn⟩ := K.projection_median L v hv'
  have hc := v.continuous.comp (K.white_continuous_score L)
  let w := v.comp L.toContinuousLinearMap
  let f (x : K.K) := v (K.white L x) - m
  have hl : Tail.LC K.uniform f := by
    simpa only [f, white, w, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, sub_eq_add_neg] using K.log_affine (BM.all_volumes d) w (-m)
  have hr : Tail.LC K.uniform (fun x => -f x) := by
    have eq : (fun x => -f x) = (fun x : K.K => (-w) (x.val-K.centroid)+m) := by
      funext x
      change -(v (K.white L x)-m) = -v (K.white L x)+m
      ring
    rw [eq]
    exact K.log_affine (BM.all_volumes d) (-w) m
  have hf : Continuous f := hc.sub continuous_const
  have hfi : Integrable f K.uniform :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ x, |f x| ≤ B := fun x => by simpa using hB x (mem_univ x)
  have hs : (∫ x, f x ^ 2 ∂K.uniform) - (∫ x, f x ∂K.uniform)^2 ≤
      1.48199^2 * (∫ x, |f x - 0| ∂K.uniform)^2 := by
    apply Tail.median_mad_of_bound hl hr hm hn hf.measurable hfi hb (sq_nonneg 1.48199) _ 0
    intro a b ea eb
    have ha : 0 ≤ a := ea.symm ▸ integral_nonneg fun _ => le_max_right _ _
    have hb' : 0 ≤ b := eb.symm ▸ integral_nonneg fun _ => le_max_right _ _
    have hlog : 0.386 ≤ 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
    have h₁ : 0.386 * a ≤ b := by
      refine (mul_le_mul_of_nonneg_right hlog ha).trans ?_
      rw [ea, eb]
      exact Tail.median_ratio_sharp hl hm hf.measurable hfi
    have h₂ : 0.386 * b ≤ a := by
      refine (mul_le_mul_of_nonneg_right hlog hb').trans ?_
      rw [ea, eb]
      simpa only [neg_neg] using Tail.median_ratio_sharp hr hn hf.measurable.neg hfi.neg
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), sq_nonneg (a+b)]
  have hvar : (∫ x, f x ^ 2 ∂K.uniform) - (∫ x, f x ∂K.uniform)^2 = ‖v‖^2 :=
    K.projection_variance L hi v m
  rw [hvar, hv] at hs
  simp only [sub_zero] at hs
  have hd : 1/1.48199 ≤ ∫ x, |f x| ∂K.uniform := by
    apply (div_le_iff₀' (by norm_num : (0:ℝ) < 1.48199)).mpr
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _))
    rw [mul_pow]
    exact hs
  have h : DirectionalScore K.uniform (v ∘ K.white L) 1.48199 1.48199 :=
    DirectionalScore.of_median hc.measurable
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (m := m) (by norm_num) hm hd
  have he : v ∘ K.white L = fun x => ⟪K.white L x, u⟫ := by
    funext x
    exact real_inner_comm (K.white L x) u
  rwa [he] at h

/-- The first directional choice in the density-change lemma. -/
theorem median_score (hi : Geometry.Iso K.uniform (K.white L))
    (u : E) (hu : ‖u‖ = 1) :
    DirectionalScore K.uniform (fun x => ⟪K.white L x, u⟫) 1.482 1.482 :=
  (K.median_score_margin L hi u hu).mono (by norm_num) (by norm_num)

/-- Smaller budgets suffice before selecting finitely many directions. -/
theorem truncated_score_margin (hi : Geometry.Iso K.uniform (K.white L))
    (u : E) (hu : ‖u‖ = 1) :
    DirectionalScore K.uniform (fun x => ⟪K.white L x, u⟫) 6.28 1.039 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  exact DirectionalScore.of_fourth_margin ((K.white_continuous_score L).inner continuous_const)
    (hi u hu).1 (hi u hu).2 (K.projection_fourth_le_nine L hi u hu)

/-- The second directional choice in the density-change lemma. -/
theorem truncated_score (hi : Geometry.Iso K.uniform (K.white L))
    (u : E) (hu : ‖u‖ = 1) :
    DirectionalScore K.uniform (fun x => ⟪K.white L x, u⟫) 6.3 1.04 :=
  (K.truncated_score_margin L hi u hu).mono (by norm_num) (by norm_num)

end Body
end ConvexMix

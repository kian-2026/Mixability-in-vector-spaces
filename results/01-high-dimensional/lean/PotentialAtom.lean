import SteinDual
import PotentialCut

/-!
# Bounded smooth approximations to backward quadratic potentials

A positive time slack keeps the denominator away from zero. The ramp
makes spatial derivatives vanish outside one compact ball, uniformly
over the closed time interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem atom_parseval (z : E) : (∑ i, ⟪z,axis i⟫^2) = ‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [axis,EuclideanSpace.inner_single_right]

theorem atom_dot (x z : E) : (∑ i, ⟪z,axis i⟫ * ⟪x,axis i⟫) = ⟪x,z⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [axis,EuclideanSpace.inner_single_right,dotProduct]

theorem compact_bounded_test {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    BoundedTest f := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  refine ⟨hf,max B C,fun x => ⟨(hB x).trans (le_max_left _ _),?_⟩⟩
  rw [grad,LinearIsometryEquiv.norm_map]
  exact (hC x).trans (le_max_right _ _)

theorem atom_hj (z : E) (D r : ℝ) (hD : 0 < D) (hr : 0 ≤ r ∧ r ≤ 1) :
    -(r * ‖z‖^2 / D^2) + (∑ i, (-2*r/D * ⟪z,axis i⟫)^2)/4 ≤ 0 := by
  simp_rw [mul_pow]
  rw [← Finset.mul_sum,atom_parseval]
  have h : r^2 ≤ r := by nlinarith [hr.1,hr.2]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖)]


set_option maxHeartbeats 800000 in
theorem potential_atom (y : E) (b l δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ P : Potential d, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      P.φ t x = l + ramp ε (b - ‖x-y‖^2/(1+δ-t) - l) := by
  let D := fun t : ℝ => 1+δ-t
  let q := fun (t : ℝ) (x : E) => b - ‖x-y‖^2 / D t - l
  let φ := fun t x => l + ramp ε (q t x)
  let a := fun t x => ramp' ε (q t x)
  let A := fun t x => -(a t x * ‖x-y‖^2 / (D t)^2)
  let V := fun t (i : Fin d) x => -2 * a t x / D t * ⟪x-y,axis i⟫
  have hd {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < D t := by
    dsimp [D]
    linarith [ht.2]
  have ha : Continuous (ramp ε) := continuous_iff_continuousAt.mpr
    (fun x => (ramp_deriv hε x).continuousAt)
  have hq (t : ℝ) : ContDiff ℝ 1 (q t) :=
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)).sub
      contDiff_const
  have hv (t : ℝ) : ContDiff ℝ 1 (a t) := (ramp'_smooth hε).comp (hq t)
  let R := Real.sqrt ((1+δ) * max (b-l) 0)
  have hout {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : E} (hx : x ∉ Metric.closedBall y R) :
      q t x ≤ 0 := by
    by_contra! h
    dsimp [q] at h
    have h1 : ‖x-y‖^2 / D t ≤ max (b-l) 0 := by
      apply le_trans _ (le_max_left _ _)
      linarith
    have h2 : D t ≤ 1+δ := by dsimp [D]; linarith [ht.1]
    apply hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    rw [mul_comm]
    exact ((div_le_iff₀ (hd ht)).mp h1).trans
      (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
  refine ⟨⟨φ,A,V,?_,?_,?_,?_,?_,?_,?_⟩,fun _ _ _ => rfl⟩
  · have hc : ContinuousOn (Function.uncurry q) (Icc (0:ℝ) 1 ×ˢ univ) := by
      have hc₁ : Continuous (fun p : ℝ × E => ‖p.2-y‖^2) := by fun_prop
      have hc₂ : Continuous (fun p : ℝ × E => D p.1) := by unfold D; fun_prop
      exact (continuousOn_const.sub (hc₁.continuousOn.div hc₂.continuousOn
        (fun _ hp => (hd hp.1).ne'))).sub continuousOn_const
    exact continuousOn_const.add (ha.comp_continuousOn hc)
  · intro t _
    have hc := (hv t).continuous
    exact ((hc.mul ((continuous_id.sub continuous_const).norm.pow 2)).div_const _).neg
  · intro t ht
    have hr : ContDiff ℝ 1 (ramp ε) := by
      refine contDiff_one_iff_deriv.mpr ⟨fun x => (ramp_deriv hε x).differentiableAt,?_⟩
      rw [show deriv (ramp ε) = ramp' ε from funext (fun x => (ramp_deriv hε x).deriv)]
      exact (ramp'_smooth hε).continuous
    let f := ramp ε ∘ q t
    have hs : HasCompactSupport f := by
      apply HasCompactSupport.intro (isCompact_closedBall y R)
      intro x hx
      simp [f,ramp,hout (Ioo_subset_Icc_self ht) hx]
    obtain ⟨hc,B,hB⟩ := compact_bounded_test (hr.comp (hq t)) hs
    refine ⟨contDiff_const.add hc,‖l‖+B,fun x => ⟨?_,?_⟩⟩
    · exact (norm_add_le l (f x)).trans (add_le_add le_rfl (hB x).1)
    · change ‖grad (fun y => l + f y) x‖ ≤ _
      rw [grad,fderiv_const_add]
      exact (hB x).2.trans (le_add_of_nonneg_left (norm_nonneg _))
  · intro t ht i
    apply compact_bounded_test
    · exact ((contDiff_const.mul (hv t)).div_const _).mul
        ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
    · apply HasCompactSupport.intro (isCompact_closedBall y R)
      intro x hx
      simp [V,a,ramp'_zero (ε := ε) (hout (Ioo_subset_Icc_self ht) hx)]
  · let B := max (|l| + 2*ε + max (b-l) 0) (max (R^2/δ^2) (2*R/δ))
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨B,hB,?_,?_⟩
    · intro t ht x
      have h1 : q t x ≤ b-l := by
        unfold q
        linarith [div_nonneg (sq_nonneg ‖x-y‖) (hd ht).le]
      have h3 := max_le_max_right (0:ℝ) h1
      have hr := ramp_bounds hε (q t x)
      apply le_trans _ (le_max_left _ _)
      rw [Real.norm_eq_abs,abs_le]
      unfold φ
      constructor
      · linarith [neg_abs_le l, le_max_right (q t x) 0, le_max_right (b-l) 0]
      · linarith [le_abs_self l]
    · intro t ht x
      by_cases hx : x ∈ Metric.closedBall y R
      · rw [Metric.mem_closedBall,dist_eq_norm] at hx
        have hD : δ ≤ D t := by unfold D; linarith [ht.2]
        have hD' : 0 < D t := hδ.trans_le hD
        have hr : 0 ≤ a t x ∧ a t x ≤ 1 := ramp'_range hε _
        constructor
        · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
          unfold A
          rw [Real.norm_eq_abs,abs_neg,
            abs_of_nonneg (div_nonneg (mul_nonneg hr.1 (sq_nonneg _)) (sq_nonneg _))]
          apply div_le_div₀ (sq_nonneg _) _ (by positivity) (pow_le_pow_left₀ hδ.le hD 2)
          simpa using mul_le_mul hr.2 (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (sq_nonneg _) zero_le_one
        · intro i
          apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
          unfold V
          rw [Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
            abs_of_nonneg hr.1,abs_of_pos hD',div_mul_eq_mul_div]
          have h0 := abs_real_inner_le_norm (x-y) (axis i)
          have hu : ‖axis i‖ = 1 := by simp [axis]
          rw [hu,mul_one] at h0
          apply div_le_div₀ (by positivity) _ hδ hD
          exact mul_le_mul (by linarith [hr.2]) (h0.trans hx) (abs_nonneg _) (by norm_num)
      · have hz : a t x = 0 := ramp'_zero (hout (Ioo_subset_Icc_self ht) hx)
        simpa [A,V,hz] using (show 0 ≤ B ∧ ∀ _i : Fin d, (0:ℝ) ≤ B from ⟨hB,fun _ => hB⟩)
  · intro t ht x
    exact atom_hj (x-y) (D t) (a t x) (hd (Ioo_subset_Icc_self ht)) (ramp'_range hε _)
  · intro t ht u w hu
    have hD := hd (Ioo_subset_Icc_self ht)
    have hD' : HasDerivAt D (-1) t := (hasDerivAt_id' t).const_sub (1+δ)
    have hsq := (hu.sub_const y).norm_sq
    have hq' := ((hsq.div hD' hD.ne').const_sub b).sub_const l
    have h := ((ramp_deriv hε (q t (u t))).comp t hq').const_add l
    convert h using 1 <;> try rfl
    have eq : (∑ i, ⟪w,axis i⟫ * V t i (u t)) =
        -2 * a t (u t) / D t * ⟪u t-y,w⟫ := by
      rw [← atom_dot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold V
      ring
    rw [eq]
    unfold A a
    field_simp
    ring

end ConvexMix.Stein

import PotentialCut
import SteinDual

/-! Smooth approximate maxima of bounded Hamilton--Jacobi subsolutions. -/
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
variable {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem bounded_iff :
    BoundedTest f ↔ ContDiff ℝ 1 f ∧
      ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B := by
  simp [BoundedTest,grad]

theorem BoundedTest.add (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x + g x) := by
  obtain ⟨h, A,ha⟩ := bounded_iff.mp hf
  obtain ⟨k, B,hb⟩ := bounded_iff.mp hg
  refine bounded_iff.mpr ⟨h.add k,A+B,fun x => ⟨(norm_add_le _ _).trans
    (add_le_add (ha x).1 (hb x).1),?_⟩⟩
  rw [fderiv_fun_add (h.differentiable one_ne_zero x) (k.differentiable one_ne_zero x)]
  exact (norm_add_le _ _).trans (add_le_add (ha x).2 (hb x).2)

theorem BoundedTest.sub (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x - g x) := by
  obtain ⟨h, A,ha⟩ := bounded_iff.mp hf
  obtain ⟨k, B,hb⟩ := bounded_iff.mp hg
  refine bounded_iff.mpr ⟨h.sub k,A+B,fun x => ⟨(norm_sub_le _ _).trans
    (add_le_add (ha x).1 (hb x).1),?_⟩⟩
  rw [fderiv_fun_sub (h.differentiable one_ne_zero x) (k.differentiable one_ne_zero x)]
  exact (norm_sub_le _ _).trans (add_le_add (ha x).2 (hb x).2)

theorem BoundedTest.mul (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x * g x) := by
  obtain ⟨h, A,ha⟩ := bounded_iff.mp hf
  obtain ⟨k, B,hb⟩ := bounded_iff.mp hg
  have hA := (norm_nonneg _).trans (ha 0).1
  have hB := (norm_nonneg _).trans (hb 0).1
  refine bounded_iff.mpr ⟨h.mul k,A*B+B*A,fun x => ⟨?_,?_⟩⟩
  · rw [norm_mul]
    exact (mul_le_mul (ha x).1 (hb x).1 (norm_nonneg _) hA).trans
      (le_add_of_nonneg_right (by positivity))
  rw [fderiv_fun_mul (h.differentiable one_ne_zero x) (k.differentiable one_ne_zero x)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
  · exact mul_le_mul (ha x).1 (hb x).2 (norm_nonneg _) hA
  · exact mul_le_mul (hb x).1 (ha x).2 (norm_nonneg _) hB

theorem BoundedTest.post (hf : BoundedTest f) {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) :
    BoundedTest (fun x => q (f x)) := by
  obtain ⟨h,A,ha⟩ := bounded_iff.mp hf
  have hp := (norm_nonneg _).trans (ha 0).1
  have hi (x) : f x ∈ Icc (-A) A := abs_le.mp (ha x).1
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (hq.continuous_fderiv (by simp)).continuousOn
  refine bounded_iff.mpr ⟨hq.comp h,max B (C*A),fun x => ⟨(hb _ (hi x)).trans
    (le_max_left _ _),?_⟩⟩
  change ‖fderiv ℝ (q ∘ f) x‖ ≤ _
  rw [fderiv_comp x (hq.differentiable one_ne_zero _) (h.differentiable one_ne_zero _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hc _ (hi x)) (ha x).2 (norm_nonneg _)
      ((norm_nonneg _).trans (hc _ (hi x)))).trans (le_max_right _ _))

theorem ramp_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (ramp ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (ramp_deriv hε x).differentiableAt,?_⟩
  rw [show deriv (ramp ε) = ramp' ε from funext fun x => (ramp_deriv hε x).deriv]
  exact (ramp'_smooth hε).continuous


private theorem interpolate_norm {s a b A B : ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a+s*(b-a)‖ ≤ A+B := by
  rw [show a+s*(b-a) = (1-s)*a+s*b by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans ha)
    ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hb)

private theorem interpolate_HJ {s a b : ℝ} {u v : Fin d → ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    (ha : a + (∑ i, (u i)^2)/4 ≤ 0) (hb : b + (∑ i, (v i)^2)/4 ≤ 0) :
    a+s*(b-a) + (∑ i, (u i + s*(v i-u i))^2)/4 ≤ 0 := by
  have hl : (∑ i, (u i+s*(v i-u i))^2) ≤
      (1-s)*(∑ i, (u i)^2) + s*(∑ i, (v i)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    linarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (u i-v i))]
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) ha,
    mul_nonpos_of_nonneg_of_nonpos hs.1 hb]

theorem potential_join (P Q : Potential d) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Potential d, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      max (P.φ t x) (Q.φ t x) - 2*ε ≤ R.φ t x ∧ R.φ t x ≤ max (P.φ t x) (Q.φ t x) := by
  let z := fun t x => Q.φ t x - P.φ t x
  let w := fun t x => ramp' ε (z t x)
  have hs (t x) : 0 ≤ w t x ∧ w t x ≤ 1 := ramp'_range hε _
  have ht (t) (h : t ∈ Ioo (0:ℝ) 1) : BoundedTest (w t) :=
    ((Q.testφ t h).sub (P.testφ t h)).post (ramp'_smooth hε)
  have hmax (t x) : max (P.φ t x) (Q.φ t x) - 2*ε ≤ P.φ t x + ramp ε (z t x) ∧
      P.φ t x + ramp ε (z t x) ≤ max (P.φ t x) (Q.φ t x) := by
    have he : max (P.φ t x) (Q.φ t x) = P.φ t x + max (z t x) 0 := by
      unfold z
      rcases le_total (P.φ t x) (Q.φ t x) with h|h
      · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
        ring
      rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    rw [he]
    constructor <;> linarith [(ramp_bounds hε (z t x)).1,(ramp_bounds hε (z t x)).2]
  refine ⟨{ φ := fun t x => P.φ t x + ramp ε (z t x)
            dt := fun t x => P.dt t x + w t x * (Q.dt t x-P.dt t x)
            dx := fun t i x => P.dx t i x + w t x * (Q.dx t i x-P.dx t i x)
            cont := ?_
            dt_cont := ?_
            testφ := ?_
            test := ?_
            bounded := ?_
            subsolution := ?_
            along := ?_ }, fun t _ x => hmax t x⟩
  · exact P.cont.add ((ramp_smooth hε).continuous.comp_continuousOn (Q.cont.sub P.cont))
  · exact fun t h => (P.dt_cont t h).add ((ht t h).1.continuous.mul
      ((Q.dt_cont t h).sub (P.dt_cont t h)))
  · exact fun t h => (P.testφ t h).add (((Q.testφ t h).sub (P.testφ t h)).post (ramp_smooth hε))
  · exact fun t h i => (P.test t h i).add ((ht t h).mul ((Q.test t h i).sub (P.test t h i)))
  · obtain ⟨A,ha,hp,hp'⟩ := P.bounded
    obtain ⟨B,hb,hq,hq'⟩ := Q.bounded
    refine ⟨A+B+2*ε,by positivity,fun t h x => ?_,fun t h x => ⟨?_,fun i => ?_⟩⟩
    · rw [Real.norm_eq_abs,abs_le]
      have hf := abs_le.mp (hp t h x)
      have hg := abs_le.mp (hq t h x)
      have he := hmax t x
      exact ⟨by linarith [he.1,le_max_left (P.φ t x) (Q.φ t x)],
        he.2.trans (max_le (by linarith [hf.2]) (by linarith [hg.2]))⟩
    · exact (interpolate_norm (hs _ _) (hp' t h x).1 (hq' t h x).1).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (interpolate_norm (hs _ _) ((hp' t h x).2 i) ((hq' t h x).2 i)).trans
        (le_add_of_nonneg_right (by positivity))
  · intro t h x
    exact interpolate_HJ (u := fun i => P.dx t i x) (v := fun i => Q.dx t i x)
      (hs t x) (P.subsolution t h x) (Q.subsolution t h x)
  · intro t h u y hu
    have hp := P.along t h u y hu
    have hq := Q.along t h u y hu
    have hv := hp.add ((ramp_deriv hε (z t (u t))).comp t (hq.sub hp))
    convert hv using 1 <;> try rfl
    unfold w
    rw [show (∑ i, ⟪y,axis i⟫ * (P.dx t i (u t) +
        ramp' ε (z t (u t)) * (Q.dx t i (u t)-P.dx t i (u t)))) =
        (∑ i, ⟪y,axis i⟫ * P.dx t i (u t)) + ramp' ε (z t (u t)) *
        ((∑ i, ⟪y,axis i⟫ * Q.dx t i (u t)) - ∑ i, ⟪y,axis i⟫ * P.dx t i (u t)) by
          rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
end ConvexMix.Stein

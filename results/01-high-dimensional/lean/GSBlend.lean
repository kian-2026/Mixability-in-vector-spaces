import SpeedWitness

/-!
# Orthogonal velocity representatives in the Gaussian interpolation

The representatives below already include the common minus sign in the
Stein identities. Only their sum of mixed second moments must vanish.
-/
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule.Gaussian

/-- Relative mean-square bound for the second representative. -/
def ratio (l s : ℝ) := (2*l*s^2/(1-s^2)+2)/(l-1)

variable {l s : ℝ}

theorem ratio_pos (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < ratio l s := by
  have h1 : 0 < l := by linarith
  have h2 : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have h3 : 0 < l-1 := by linarith
  unfold ratio
  positivity

theorem speed_sq (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1) :
    speed l s ^ 2 = ratio l s / (1 + ratio l s) := by
  have h1 : 0 < l := by linarith
  have h2 : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have h3 : 0 < l-1 := by linarith
  have h4 := ratio_pos hl hs
  unfold speed
  rw [Real.sq_sqrt (by positivity)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  unfold ratio
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- Weighted combination with variance ratio r. -/
def blend (r : ℝ) (U V : Ω → ℝ) (w : Ω) := (1+r)⁻¹ * (r * U w + V w)

theorem blend_mem {U V : Ω → ℝ} (hu : MemLp U 2 P) (hv : MemLp V 2 P) (r : ℝ) :
    MemLp (blend r U V) 2 P :=
  ((hu.const_mul r).add hv).const_mul (1+r)⁻¹

private theorem blend_moment {U V : Ω → ℝ} (hu : MemLp U 2 P) (hv : MemLp V 2 P) (r : ℝ) :
    (∫ w, blend r U V w ^ 2 ∂P) = ((1+r)⁻¹)^2 *
      (r^2*(∫ w, U w ^ 2 ∂P) + 2*r*(∫ w, U w * V w ∂P) + ∫ w, V w ^ 2 ∂P) := by
  have hx : Integrable (fun w => U w * V w) P := hu.integrable_mul hv
  have h1 := hu.integrable_sq.const_mul (r^2)
  have h2 := hx.const_mul (2*r)
  have he (w : Ω) : blend r U V w ^ 2 =
      ((1+r)⁻¹)^2 * (r^2*U w^2 + 2*r*(U w * V w) + V w^2) := by
    unfold blend
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_add (f := fun w => r^2*U w^2 + 2*r*(U w * V w))
      (h1.add h2) hv.integrable_sq, integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- Exact gain in the sum of the coordinate energies from L² orthogonality. -/
theorem blend_action {U V : Fin d → Ω → ℝ} (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : ∀ i, MemLp (U i) 2 P) (hv : ∀ i, MemLp (V i) 2 P)
    (ho : (∑ i, ∫ w, U i w * V i w ∂P) = 0)
    (ha : (∑ i, ∫ w, U i w ^ 2 ∂P) ≤ d/l)
    (hb : (∑ i, ∫ w, V i w ^ 2 ∂P) ≤ d/l * ratio l s) :
    (∑ i, ∫ w, blend (ratio l s) (U i) (V i) w ^ 2 ∂P) ≤ d/l * speed l s ^ 2 := by
  have hr := ratio_pos hl hs
  simp_rw [fun i => blend_moment (hu i) (hv i), ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ho, mul_zero, add_zero]
  rw [speed_sq hl hs]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (sq_nonneg (ratio l s))) hb)
      (sq_nonneg ((1+ratio l s)⁻¹))).trans
  exact le_of_eq (by field_simp; ring)

/-- The combination preserves each common weak derivative identity. -/
theorem blend_match {U V f : Ω → ℝ} {r b : ℝ} (hr : 0 < r)
    (hu : Integrable (fun w => U w * f w) P) (hv : Integrable (fun w => V w * f w) P)
    (ha : b = ∫ w, U w * f w ∂P) (hb : b = ∫ w, V w * f w ∂P) :
    b = ∫ w, blend r U V w * f w ∂P := by
  have he (w : Ω) : blend r U V w * f w = (1+r)⁻¹ * (r * (U w * f w) + V w * f w) := by
    unfold blend
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_add (hu.const_mul r) hv, integral_const_mul, ← ha, ← hb]
  field_simp
  ring

end ConvexMix.Schedule.Gaussian

namespace ConvexMix.Stein
open Schedule.Gaussian
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {XG : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {l s : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Signed representatives combine into a speed witness. All action tests
refer to the very same interpolation point and probability space. -/
theorem speedWitness_of_orthogonal {U V : Fin d → Ω → ℝ}
    (hm : Measurable XG) (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : ∀ i, MemLp (U i) 2 ρ) (hv : ∀ i, MemLp (V i) 2 ρ)
    (hU : ∀ i, ∀ f : E → ℝ, BoundedTest f →
      (∫ w, ⟪tangent s (XG w),axis i⟫ * f (path s (XG w)) ∂ρ) =
        ∫ w, U i w * f (path s (XG w)) ∂ρ)
    (hV : ∀ i, ∀ f : E → ℝ, BoundedTest f →
      (∫ w, ⟪tangent s (XG w),axis i⟫ * f (path s (XG w)) ∂ρ) =
        ∫ w, V i w * f (path s (XG w)) ∂ρ)
    (ho : (∑ i, ∫ w, U i w * V i w ∂ρ) = 0)
    (ha : (∑ i, ∫ w, U i w ^ 2 ∂ρ) ≤ d/l)
    (hb : (∑ i, ∫ w, V i w ^ 2 ∂ρ) ≤ d/l * ratio l s) :
    SpeedWitness ρ XG l s := by
  refine ⟨fun i => blend (ratio l s) (U i) (V i),
    fun i => blend_mem (hu i) (hv i) _, ?_, blend_action hl hs hu hv ho ha hb⟩
  intro i f hf
  obtain ⟨B, hB⟩ := hf.2
  have hp : Continuous (path (d := d) s) := by unfold path; fun_prop
  have ht {W : Ω → ℝ} (hw : MemLp W 2 ρ) :
      Integrable (fun w => W w * f (path s (XG w))) ρ :=
    (hw.integrable (by norm_num)).mul_bdd
      (((hf.1.continuous.comp hp).measurable.comp hm).aestronglyMeasurable)
      (Eventually.of_forall fun w => (hB _).1)
  exact blend_match (f := fun w => f (path s (XG w))) (ratio_pos hl hs)
    (ht (hu i)) (ht (hv i)) (hU i f hf) (hV i f hf)

omit [IsProbabilityMeasure ρ] in
private theorem negative_coordinates_dot {U V : Ω → E} (hu : MemLp U 2 ρ) (hv : MemLp V 2 ρ) :
    (∑ i, ∫ w, (-⟪U w,axis i⟫) * (-⟪V w,axis i⟫) ∂ρ) = ∫ w, ⟪U w,V w⟫ ∂ρ := by
  have hi (i : Fin d) : Integrable (fun w => (-⟪U w,axis i⟫) * (-⟪V w,axis i⟫)) ρ :=
    (hu.inner_const (𝕜 := ℝ) (axis i)).neg.integrable_mul (hv.inner_const (𝕜 := ℝ) (axis i)).neg
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with w
  simp [axis, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

omit [IsProbabilityMeasure ρ] in
private theorem negative_coordinates_sq {U : Ω → E} (hu : MemLp U 2 ρ) :
    (∑ i, ∫ w, (-⟪U w,axis i⟫)^2 ∂ρ) = ∫ w, ‖U w‖^2 ∂ρ := by
  simpa only [sq, real_inner_self_eq_norm_mul_norm] using negative_coordinates_dot hu hu

/-- R₁ and R₂ have the sign convention of the two-row lemma. The velocity
is the weighted combination of their negatives. Orthogonality is needed
only in the Hilbert space of square-integrable vectors. -/
theorem speedWitness_of_pair {R₁ R₂ : Ω → E}
    (hm : Measurable XG) (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : MemLp R₁ 2 ρ) (hv : MemLp R₂ 2 ρ)
    (hU : ∀ i, ∀ f : E → ℝ, BoundedTest f →
      (∫ w, ⟪tangent s (XG w),axis i⟫ * f (path s (XG w)) ∂ρ) =
        ∫ w, (-⟪R₁ w,axis i⟫) * f (path s (XG w)) ∂ρ)
    (hV : ∀ i, ∀ f : E → ℝ, BoundedTest f →
      (∫ w, ⟪tangent s (XG w),axis i⟫ * f (path s (XG w)) ∂ρ) =
        ∫ w, (-⟪R₂ w,axis i⟫) * f (path s (XG w)) ∂ρ)
    (ho : (∫ w, ⟪R₁ w,R₂ w⟫ ∂ρ) = 0)
    (ha : (∫ w, ‖R₁ w‖ ^ 2 ∂ρ) ≤ d/l)
    (hb : (∫ w, ‖R₂ w‖ ^ 2 ∂ρ) ≤ d/l * ratio l s) :
    SpeedWitness ρ XG l s := by
  apply speedWitness_of_orthogonal (U := fun i w => -⟪R₁ w,axis i⟫)
    (V := fun i w => -⟪R₂ w,axis i⟫) hm hl hs
    (fun i => (hu.inner_const (𝕜 := ℝ) (axis i)).neg)
    (fun i => (hv.inner_const (𝕜 := ℝ) (axis i)).neg) hU hV
  · exact (negative_coordinates_dot hu hv).trans ho
  · exact (negative_coordinates_sq hu).le.trans ha
  · exact (negative_coordinates_sq hv).le.trans hb

end ConvexMix.Stein

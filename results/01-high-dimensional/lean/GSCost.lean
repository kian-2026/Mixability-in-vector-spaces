import GSFields
import GSBlend
import SteinMoments

/-!
# Rescaling the two ordered-pair fields

Isotropy and zero matrix mean center the kernels in both independent
arguments. Orthogonality eliminates the mixed terms in the rescaled costs.
-/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
open Schedule.Gaussian

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E

theorem gaussian_iso : Geometry.Iso γ id := by
  intro u hu
  simp only [id_eq]
  simp_rw [real_inner_comm u]
  refine ⟨integral_strongDual_stdGaussian (InnerProductSpace.toDual ℝ E u), ?_⟩
  rw [gauss_sq,hu,one_pow]

theorem iso_zero {μ : Measure E} (hi : Geometry.Iso μ id) : (∫ x, x ∂μ) = 0 := by
  by_cases h : Integrable (fun x => x) μ
  · apply PiLp.ext
    intro i
    have he := (hi (axis i) (by simp [axis])).1
    simp only [id_eq] at he
    simp_rw [real_inner_comm (axis i)] at he
    rw [integral_inner h] at he
    simpa [axis,EuclideanSpace.inner_single_left] using he
  · exact integral_undef h

theorem centered_action {μ : Measure E} {U : E → M} (hu : Integrable U μ)
    (h0 : (∫ x, U x ∂μ) = 0) (v : E) : (∫ x, toEuclideanLin (U x) v ∂μ) = 0 := by
  let A : M →L[ℝ] E :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toLinearMap.flip v).toContinuousLinearMap
  change (∫ x, A (U x) ∂μ) = 0
  rw [A.integral_comp_comm hu,h0,map_zero]

theorem centered_matrix_left {μ : Measure E} {U : E → M} (hu : Integrable U μ)
    (h0 : (∫ x, U x ∂μ) = 0) (B : M) (z : E) :
    (∫ x, toEuclideanLin (U x * B) z ∂μ) = 0 := by
  let A : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip B
  exact centered_action (U := fun x => A (U x)) (A.integrable_comp hu)
    (by rw [A.integral_comp_comm hu,h0,map_zero]) z

theorem centered_matrix_right {μ : Measure E} {U : E → M} (hu : Integrable U μ)
    (h0 : (∫ x, U x ∂μ) = 0) (B : M) (z : E) :
    (∫ x, toEuclideanLin (B * U x) z ∂μ) = 0 := by
  let A : M →L[ℝ] M := ContinuousLinearMap.mul ℝ M B
  exact centered_action (U := fun x => A (U x)) (A.integrable_comp hu)
    (by rw [A.integral_comp_comm hu,h0,map_zero]) z

theorem iso_action_zero {μ : Measure E} (hi : Geometry.Iso μ id)
    (hm : Integrable (fun x => x) μ) (B : M) : (∫ x, toEuclideanLin B x ∂μ) = 0 := by
  exact ((toEuclideanLin B).toContinuousLinearMap.integral_comp_comm hm).trans
    (by rw [iso_zero hi,map_zero])

variable {l s : ℝ}

private theorem second_scale (D : ℝ) (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1) :
    (s / (scale s * Real.sqrt l * (l-1)))^2 * (2*l*(l-1)*D) +
      (1/(l*(l-1)))^2 * (2*l*(l-1)*D) = D/l * ratio l s := by
  have hl' : 0 < l := by linarith
  have hu : 0 < l-1 := by linarith
  have ht : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  unfold scale ratio
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hl'.le]
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {A B C : Ω → EuclideanSpace ℝ (Fin d)}

private theorem scaled_moment (ha : MemLp A 2 ρ) (hb : MemLp B 2 ρ)
    (ho : (∫ w, ⟪A w,B w⟫ ∂ρ) = 0) (a b : ℝ) :
    (∫ w, ‖a • A w - b • B w‖^2 ∂ρ) =
      a^2 * (∫ w, ‖A w‖^2 ∂ρ) + b^2 * (∫ w, ‖B w‖^2 ∂ρ) := by
  have hi := ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).const_mul (a^2)
  have hj := ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb).const_mul (b^2)
  have hk := (inner_int ha hb).const_mul (2*a*b)
  have he (w : Ω) : ‖a • A w - b • B w‖^2 =
      a^2 * ‖A w‖^2 + b^2 * ‖B w‖^2 - 2*a*b*⟪A w,B w⟫ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp_rw [he]
  rw [integral_sub (f := fun w => a^2 * ‖A w‖^2 + b^2 * ‖B w‖^2) (hi.add hj) hk,
    integral_add hi hj, integral_const_mul, integral_const_mul, integral_const_mul,
    ho, mul_zero, sub_zero]

/-- All numerical factors of the first and second representatives,
including cancellation of the three mixed integrals. -/
theorem scale_fields (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hc : MemLp C 2 ρ) (ha : MemLp A 2 ρ) (hb : MemLp B 2 ρ)
    (hca : (∫ w, ⟪C w,A w⟫ ∂ρ) = 0)
    (hcb : (∫ w, ⟪C w,B w⟫ ∂ρ) = 0)
    (hab : (∫ w, ⟪A w,B w⟫ ∂ρ) = 0)
    (hc' : (∫ w, ‖C w‖^2 ∂ρ) ≤ l*d)
    (ha' : (∫ w, ‖A w‖^2 ∂ρ) ≤ 2*l*(l-1)*d)
    (hb' : (∫ w, ‖B w‖^2 ∂ρ) ≤ 2*l*(l-1)*d) :
    let v := fun w => l⁻¹ • C w
    let u := fun w => (s / (scale s * Real.sqrt l * (l-1))) • A w - (1/(l*(l-1))) • B w
    MemLp v 2 ρ ∧ MemLp u 2 ρ ∧ (∫ w, ⟪v w,u w⟫ ∂ρ) = 0 ∧
      (∫ w, ‖v w‖^2 ∂ρ) ≤ d/l ∧ (∫ w, ‖u w‖^2 ∂ρ) ≤ d/l * ratio l s := by
  let a := s / (scale s * Real.sqrt l * (l-1))
  let b := 1/(l*(l-1))
  have hl' : 0 < l := by linarith
  refine ⟨hc.const_smul l⁻¹, (ha.const_smul a).sub (hb.const_smul b), ?_, ?_, ?_⟩
  · change (∫ w, ⟪l⁻¹ • C w,a • A w - b • B w⟫ ∂ρ) = 0
    simp_rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right]
    rw [integral_const_mul, integral_sub ((inner_int hc ha).const_mul a)
        ((inner_int hc hb).const_mul b), integral_const_mul, integral_const_mul, hca, hcb]
    ring
  · change (∫ w, ‖l⁻¹ • C w‖^2 ∂ρ) ≤ _
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hc' (sq_nonneg _)).trans_eq (by field_simp)
  · change (∫ w, ‖a • A w - b • B w‖^2 ∂ρ) ≤ _
    rw [scaled_moment ha hb hab]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha' (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hb' (sq_nonneg _))).trans_eq (second_scale _ hl hs)

end ConvexMix.Stein

import SteinAction
import SteinSwap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The mean matrix from linear Stein tests

A row-wise Stein identity and the isotropic covariance identity imply
that the expected matrix is the identity. Combining this step with the
matrix estimates gives both row costs from the hypotheses of Lemma 5.
-/
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.SteinMoments
variable {d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {μ : Measure X} {ν : Measure Y}

/-- Covariance polarisation. For a nonzero direction the prescribed
positive integral already entails square integrability. -/
theorem iso_product {V : X → E} (hi : Geometry.Iso μ V) (u v : E) :
    (∫ x, ⟪V x,u⟫ * ⟪V x,v⟫ ∂μ) = ⟪u,v⟫ := by
  have h (w : E) : Integrable (fun x => ⟪V x,w⟫^2) μ := by
    by_cases hw : w = 0
    · simp [hw]
    by_contra hn
    have he := hi.all_sq w
    rw [integral_undef hn] at he
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)).ne he
  have he (x : X) : 2 * (⟪V x,u⟫ * ⟪V x,v⟫) =
      ⟪V x,u+v⟫^2 - ⟪V x,u⟫^2 - ⟪V x,v⟫^2 := by
    rw [inner_add_right]
    ring
  have ht := integral_const_mul (μ := μ) (2 : ℝ) (fun x => ⟪V x,u⟫ * ⟪V x,v⟫)
  simp_rw [he] at ht
  rw [integral_sub (f := fun x => ⟪V x,u+v⟫^2 - ⟪V x,u⟫^2)
       ((h _).sub (h _)) (h _), integral_sub (h _) (h _), hi.all_sq, hi.all_sq, hi.all_sq,
       norm_add_sq_real] at ht
  linarith only [ht]

/-- Matrix mean forced by the coordinate-linear tests in Stein's identity. -/
theorem mean_identity {V : X → E} {T : X → M} (hi : Geometry.Iso μ V)
    (ht : Integrable T μ)
    (hs : ∀ i : Fin d, Stein.Identity μ V (EuclideanSpace.single i 1)
      (fun x => WithLp.toLp 2 (T x i))) :
    (∫ x, T x ∂μ) = 1 := by
  ext i j
  let e (k : Fin d) : E := EuclideanSpace.single k 1
  let f : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have he : (∫ x, T x i j ∂μ) = (∫ x, T x ∂μ) i j := L.integral_comp_comm ht
  rw [← he]
  calc
    _ = ∫ x, ⟪Stein.grad f (V x),WithLp.toLp 2 (T x i)⟫ ∂μ := by
      simp_rw [Stein.grad_apply, f.hasFDerivAt.fderiv]
      rfl
    _ = ∫ x, ⟪V x,e i⟫ * f (V x) ∂μ := (hs i f f.contDiff).symm
    _ = ∫ x, ⟪V x,e i⟫ * ⟪V x,e j⟫ ∂μ := by
      simp [e, f, EuclideanSpace.inner_single_right]
    _ = ⟪e i,e j⟫ := iso_product hi _ _
    _ = (1 : M) i j := by
      simp [e, Matrix.one_apply, EuclideanSpace.inner_single_left]

/-- The trace estimates with no assumption on the mean matrix. -/
theorem matrix_bounds_of_stein [IsProbabilityMeasure μ] {V : X → E} {T : X → M}
    (hi : Geometry.Iso μ V) (hLp : MemLp T 2 μ)
    (hId : ∀ i : Fin d, Stein.Identity μ V (EuclideanSpace.single i 1)
      (fun x => WithLp.toLp 2 (T x i)))
    (hs : ∀ᵐ x ∂μ, (T x).IsHermitian)
    (h : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2)) :
    (∫ x, T x - 1 ∂μ) = 0 ∧ (∫ x, trace ((T x - 1)^2) ∂μ) ≤ (d : ℝ) ∧
      trace ((∫ x, (T x - 1)^2 ∂μ)^2) ≤ (d : ℝ) := by
  have ht := hLp.integrable (by norm_num)
  have hm := mean_identity hi ht hId
  refine ⟨?_, matrix_bounds hLp hs hm h⟩
  rw [integral_sub ht (integrable_const _), hm, integral_const, probReal_univ,
    one_smul, sub_self]

end ConvexMix.SteinMoments

namespace ConvexMix.Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
variable {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Symmetry converts the identity in the paper to its adjoint formulation. -/
theorem matrixIBP_of_symmetric (hs : ∀ᵐ x ∂μ, (T x).IsHermitian)
    (hLp : MemLp T 2 μ) (h : ∀ v : E, Identity μ id v (fun x => toEuclideanLin (T x) v)) :
    MatrixIBP μ T := by
  intro v
  let L : M →L[ℝ] E :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toLinearMap.flip v).toContinuousLinearMap
  have he : (fun x => toEuclideanLin (T x) v) =ᵐ[μ]
      fun x => LinearMap.adjoint (toEuclideanLin (T x)) v := by
    filter_upwards [hs] with x hx
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hx.eq]
  constructor
  · exact (memLp_congr_ae he).mp (hLp.continuousLinearMap_comp L)
  · intro f hf
    refine (h v f hf).trans (integral_congr_ae ?_)
    filter_upwards [he] with x hx
    exact congrArg (fun z => ⟪grad f (id x),z⟫) hx

private theorem adjoint_axis (A : M) (i : Fin d) :
    LinearMap.adjoint (toEuclideanLin A) (EuclideanSpace.single i 1) =
      WithLp.toLp 2 (A i) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change WithLp.toLp 2 (Aᴴ *ᵥ Pi.single i 1) = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- The row estimates implicit in MatrixIBP give L² integrability of the
whole matrix. -/
theorem MatrixIBP.memLp (hibp : MatrixIBP μ T) : MemLp T 2 μ := by
  let L : (Fin d → E) →ₗ[ℝ] M := {
    toFun := fun r => Matrix.of (fun i j => r i j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let R : E → Fin d → E := fun x i => WithLp.toLp 2 (T x i)
  have hr : MemLp R 2 μ := by
    refine memLp_pi_iff.mpr fun i => ?_
    have h := (hibp (EuclideanSpace.single i 1)).1
    simp_rw [adjoint_axis] at h
    exact h
  exact hr.continuousLinearMap_comp L.toContinuousLinearMap

/-- The projected identity supplies every row needed to identify E[T]. -/
theorem MatrixIBP.mean_identity (hi : Geometry.Iso μ id) (ht : Integrable T μ)
    (hibp : MatrixIBP μ T) : (∫ x, T x ∂μ) = 1 := by
  refine SteinMoments.mean_identity hi ht fun i => ?_
  have h := (hibp (EuclideanSpace.single i 1)).2
  simp_rw [adjoint_axis] at h
  exact h

/-- In a probability space no further integrability hypothesis is needed. -/
theorem MatrixIBP.mean_eq_one [IsProbabilityMeasure μ] (hibp : MatrixIBP μ T)
    (hi : Geometry.Iso μ id) : (∫ x, T x ∂μ) = 1 :=
  hibp.mean_identity hi (hibp.memLp.integrable (by norm_num))

end ConvexMix.Stein

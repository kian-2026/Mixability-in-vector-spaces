import SimplexTilt
import AmbientBalanced
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Full-dimensional simplices given by their vertices

The barycentric coordinate data used by the cyclic and perturbation proofs
are constructed from Mathlib's affine simplex. This also supplies positive
volume and compactness directly from affine independence.
-/

open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} {K : Body d}
local notation "V" => (Fin d → ℝ)

def SimplexFrame.ofBasis (B : AffineBasis (Fin (d+1)) ℝ V)
    (h : K.K = convexHull ℝ (range B)) : SimplexFrame K := by
  have he (i : Fin (d+1)) (x : V) :
      (B.coord i).linear x + (B.coord i) 0 = B.coord i x :=
    (congrFun (B.coord i).decomp x).symm
  refine ⟨fun i => (B.coord i).linear,fun i => B.coord i 0,B,?_,?_,?_,?_⟩
  · intro x
    simp only [he,B.sum_coord_apply_eq_one]
  · intro i j
    rw [he,B.coord_apply]
  · intro x
    rw [h,B.convexHull_eq_nonneg_coord]
    simp only [mem_ofPred_eq,he]
  · intro x y hxy
    apply B.ext_elem
    simpa only [he] using hxy

variable (T : Affine.Simplex ℝ (Fin d → ℝ) d)

def vertexBasis : AffineBasis (Fin (d+1)) ℝ V :=
  ⟨T.points,T.independent,T.affineSpan_eq_top (by simp)⟩

def vertexBody : Body d where
  K := convexHull ℝ (range T.points)
  compact := (finite_range _).isCompact_convexHull ℝ
  convex := convex_convexHull _ _
  pos := (isOpen_interior.measure_pos volume
      ⟨_,(vertexBasis T).centroid_mem_interior_convexHull⟩).trans_le
    (measure_mono interior_subset)

def vertexFrame : (vertexBody T).SimplexFrame :=
  SimplexFrame.ofBasis (vertexBasis T) rfl

theorem simplex_cyclic_mix : (vertexBody T).Wang (d+1) :=
  (vertexBody T).wang_iff_balanced.mpr (vertexFrame T).balanced

theorem simplex_minimum {n : ℕ} (hn : 0 < n)
    {ν : Measure (vertexBody T).K} (hν : ν.support = univ)
    (h : (vertexBody T).MixAt n ν ((vertexBody T).lawMean ν)) :
    1 ≤ (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty
      (fun i => (vertexBasis T).coord i ((vertexBody T).lawMean ν)) := by
  have he (i : Fin (d+1)) (x : V) : (vertexFrame T).coord i x = (vertexBasis T).coord i x :=
    (congrFun ((vertexBasis T).coord i).decomp x).symm
  simpa only [he] using (vertexFrame T).minimum_bound hn hν h

theorem simplex_center_forced
    {ν : Measure (vertexBody T).K} (hν : ν.support = univ)
    (h : (vertexBody T).MixAt (d+1) ν ((vertexBody T).lawMean ν)) :
    (vertexBody T).lawMean ν = (vertexBody T).centroid :=
  (vertexFrame T).full_support_critical ν hν h

/-- For every full-dimensional simplex with positive dimension there are
arbitrarily small, continuous and strictly positive density perturbations
with no critical mix, even if the target mean is free to vary. -/
theorem simplex_tilt_obstruction (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    let B := vertexBody T
    ∃ f : B.K → ℝ, Continuous f ∧ (∀ x, 0 < f x ∧ |f x - 1| < δ) ∧
      ∃ ν : Measure B.K, ν = B.uniform.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        IsProbabilityMeasure ν ∧ ν.support = univ ∧ B.lawMean ν ≠ B.centroid ∧
        ∀ m : Fin d → ℝ, ¬ B.MixAt (d+1) ν m :=
  (vertexFrame T).arbitrarily_close hd hδ

end ConvexMix.Body

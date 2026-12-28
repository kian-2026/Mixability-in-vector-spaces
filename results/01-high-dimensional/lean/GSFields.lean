import SpeedWitness
import Mathlib.Analysis.Matrix.Normed

/-! The two representatives for the normalized-sum Gaussian interpolation. -/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d l : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

/-- The matrix fluctuation applied to the independent Gaussian. -/
def R1 (U : E → M) (p : (Fin l → E) × E) : E :=
  (l : ℝ)⁻¹ • ∑ i, Matrix.toEuclideanLin (U (p.1 i)) p.2

/-- Both ordered sums range over distinct indices. -/
def R2 (U : E → M) (s : ℝ) (p : (Fin l → E) × E) : E :=
  (s / (scale s * Real.sqrt l * (l-1))) •
    (∑ i, ∑ j ∈ Finset.univ.erase i, Matrix.toEuclideanLin (U (p.1 i)) (p.1 j)) -
  (1 / ((l:ℝ)*(l-1))) •
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      Matrix.toEuclideanLin (U (p.1 i) * U (p.1 j)) p.2)

end ConvexMix.Stein

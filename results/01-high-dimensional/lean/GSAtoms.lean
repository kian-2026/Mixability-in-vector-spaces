import OffDiagonal
import SteinAction
import GSFields
import GSCost

/-! Square integrability of each atom in the ordered-pair corrections. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d l : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E
variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem action_mem {ν : Measure E} [IsProbabilityMeasure ν]
    (hi : Geometry.Iso ν id) (hu : MemLp U 2 μ) :
    MemLp (fun p : E × E => toEuclideanLin (U p.1) p.2) 2 (μ.prod ν) := by
  have hc : Continuous (fun p : M × E => toEuclideanLin p.1 p.2) :=
    Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  have hm : AEStronglyMeasurable (fun p : E × E => toEuclideanLin (U p.1) p.2) (μ.prod ν) :=
    hc.comp_aestronglyMeasurable (f := fun p : E × E => (U p.1,p.2))
      (hu.aestronglyMeasurable.comp_fst.prodMk measurable_snd.aestronglyMeasurable)
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (SteinMoments.action_second hu continuous_id.aestronglyMeasurable hi).1

theorem atom1_mem (hu : MemLp U 2 μ) (i : Fin l) :
    MemLp (fun p : (Fin l → E) × E => toEuclideanLin (U (p.1 i)) p.2) 2
      ((iid μ l).prod γ) := by
  have hp := (measurePreserving_eval (fun _ : Fin l => μ) i).prod (MeasurePreserving.id γ)
  have h := (action_mem gaussian_iso hu).comp_measurePreserving hp
  exact h

theorem atom2_mem (hi : Geometry.Iso μ id) (hu : MemLp U 2 μ)
    {i j : Fin l} (hij : i ≠ j) :
    MemLp (fun p : (Fin l → E) × E => toEuclideanLin (U (p.1 i)) (p.1 j)) 2
      ((iid μ l).prod γ) := by
  have h := ((action_mem hi hu).comp_measurePreserving
    (Group.OffDiagonal.pair_preserving hij)).comp_fst γ
  exact h

theorem atom3_mem (hu : MemLp U 2 μ) {i j : Fin l} (hij : i ≠ j) :
    MemLp (fun p : (Fin l → E) × E => toEuclideanLin (U (p.1 i) * U (p.1 j)) p.2) 2
      ((iid μ l).prod γ) := by
  have hp := (Group.OffDiagonal.pair_preserving (μ := μ) hij).prod (MeasurePreserving.id γ)
  have h := (SteinMoments.double_action_second hu hu continuous_id.aestronglyMeasurable
      gaussian_iso).1.comp_measurePreserving hp
  exact h

end ConvexMix.Stein

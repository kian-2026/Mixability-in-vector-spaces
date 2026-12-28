import SteinWeakMatrix
import CompactApprox

/-! Integration by parts survives the common weak limit of the matrix entries. -/

open MeasureTheory Filter Matrix Set
open scoped RealInnerProductSpace Topology BoundedContinuousFunction Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Stein.Field
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "I" => Fin d × Fin d

private theorem bounded_test {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ g : E →ᵇ ℝ, ∀ x, g x = f x := by
  obtain ⟨C,hC⟩ := (hc.isCompact_range hf).isBounded.exists_norm_le
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (C+C) (fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add
      (hC _ (mem_range_self x)) (hC _ (mem_range_self y)))),fun _ => rfl⟩

private theorem test_expansion {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E) :
    ∃ b : I → E →ᵇ ℝ, ∀ x A, ⟪grad f x, toEuclideanLin A v⟫ =
      ∑ p : I, A p.1 p.2 * b p x := by
  have hi (p : I) :
      ∃ g : E →ᵇ ℝ, ∀ x, g x = v p.2 * grad f x p.1 := by
    apply bounded_test
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp (grad_cont hf))
    · have hg : HasCompactSupport (grad f) :=
        (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
      exact hg.comp_left (g := fun z : E => v p.2 * z p.1) (by simp)
  choose b hb using hi
  refine ⟨b,fun x A => ?_⟩
  change ⟪grad f x, KLS.matrixAction A v⟫ = _
  rw [KLS.inner_eq_coordinate_sum,Fintype.sum_prod_type]
  simp only [KLS.matrixAction_apply,hb,Finset.sum_mul,mul_assoc]

private theorem integral_expansion {μ : Measure E} [IsProbabilityMeasure μ]
    {U : E → M} (hm : ∀ i j, MemLp (fun x => U x i j) 2 μ)
    {f : E → ℝ} {v : E} {b : I → E →ᵇ ℝ}
    (he : ∀ x A, ⟪grad f x, toEuclideanLin A v⟫ = ∑ p : I, A p.1 p.2 * b p x) :
    (∫ x, ⟪grad f x,toEuclideanLin (U x) v⟫ ∂μ) =
      ∑ p : I, ∫ x, U x p.1 p.2 * b p x ∂μ := by
  simp_rw [he]
  exact integral_finsetSum _ fun p _ => (hm p.1 p.2).integrable_mul (test_mem _ (b p))

theorem Entries.identity {ν : ℕ → ProbabilityMeasure E} {μ : Measure E} [IsProbabilityMeasure μ]
    {T : ℕ → E → M} {U : E → M} (h : Entries ν μ T U)
    (hc : IsCompact μ.support) (hν : Converges ν μ) (v : E)
    (hI : ∀ n, Identity (ν n : Measure E) id v (fun x => toEuclideanLin (T n x) v)) :
    Identity μ id v (fun x => toEuclideanLin (U x) v) := by
  apply extend_compact_test hc
  intro f hf hfc
  obtain ⟨g,hg⟩ := bounded_test (f := fun x => ⟪x,v⟫ * f x)
    ((continuous_id.inner continuous_const).mul hf.continuous) hfc.mul_left
  obtain ⟨b,hb⟩ := test_expansion hf hfc v
  have hl := hν.test g
  simp_rw [hg] at hl
  have hr := tendsto_finsetSum Finset.univ (fun p : I => fun _ =>
    (h p.1 p.2).2.2 (b p))
  change _ = ∫ x, ⟪grad f x,toEuclideanLin (U x) v⟫ ∂μ
  rw [integral_expansion (fun i j => (h i j).2.1) hb]
  refine tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n => ?_))
  exact ((hI n f hf).trans (integral_expansion (U := T n)
    (fun i j => (h i j).1 n) hb)).symm

end ConvexMix.Stein.Field

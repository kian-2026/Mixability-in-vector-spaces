import SteinMoments
import SteinKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second moments under independent inputs

Integrate the isotropic vector first, row by row. The product-likelihood
calculations include integrability of the squared norms, so none of the
equalities relies on a convention for non-integrable Bochner integrals.
-/
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.SteinMoments
variable {d : ℕ} {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

private theorem projection_integrable {V : Y → E} (hi : Geometry.Iso ν V) (u : E) :
    Integrable (fun y => ⟪V y,u⟫^2) ν := by
  by_cases h : u = 0
  · simp [h]
  by_contra hn
  have he := hi.all_sq u
  rw [integral_undef hn] at he
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)).ne he

/-- Fixed matrices send an isotropic vector to a vector with second moment
equal to the squared Frobenius norm. -/
theorem fixed_action {V : Y → E} (hi : Geometry.Iso ν V) (A : M) :
    Integrable (fun y => ‖toEuclideanLin A (V y)‖^2) ν ∧
      (∫ y, ‖toEuclideanLin A (V y)‖^2 ∂ν) = trace (A * Aᴴ) := by
  let r (i : Fin d) : E := WithLp.toLp 2 (A i)
  have he (v : E) : ‖toEuclideanLin A v‖^2 = ∑ i, ⟪v,r i⟫^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(A *ᵥ v.ofLp) i‖^2 = _
    simp [r,EuclideanSpace.inner_eq_star_dotProduct,mulVec_apply,Matrix.row]
  have hh (i : Fin d) : ‖r i‖^2 = (A * Aᴴ) i i := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [r,Matrix.mul_apply,sq]
  simp_rw [he]
  constructor
  · exact integrable_finsetSum _ (fun i _ => projection_integrable hi (r i))
  · rw [integral_finsetSum _ (fun i _ => projection_integrable hi (r i))]
    simp_rw [hi.all_sq, hh]
    rfl

private theorem action_measurable {A : X → M} {V : X → E}
    (ha : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable V μ) :
    AEStronglyMeasurable (fun x => toEuclideanLin (A x) (V x)) μ := by
  have hc : Continuous (fun p : M × E => toEuclideanLin p.1 p.2) :=
    Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  exact hc.comp_aestronglyMeasurable (f := fun x => (A x,V x)) (ha.prodMk hv)

private theorem product_square [SFinite μ] [SFinite ν] {F : X × Y → E} {b : X → ℝ}
    (hm : AEStronglyMeasurable F (μ.prod ν))
    (h : ∀ᵐ x ∂μ, Integrable (fun y => ‖F (x,y)‖^2) ν ∧
      (∫ y, ‖F (x,y)‖^2 ∂ν) = b x) (hb : Integrable b μ) :
    Integrable (fun p => ‖F p‖^2) (μ.prod ν) ∧
      (∫ p, ‖F p‖^2 ∂μ.prod ν) = ∫ x, b x ∂μ := by
  have ha : AEStronglyMeasurable (fun p => ‖F p‖^2) (μ.prod ν) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hm
  have hf : Integrable (fun p => ‖F p‖^2) (μ.prod ν) := by
    refine (integrable_prod_iff ha).mpr ⟨h.mono fun _ hx => hx.1, hb.congr ?_⟩
    filter_upwards [h] with x hx
    simp only [Real.norm_of_nonneg (sq_nonneg _), hx.2]
  refine ⟨hf, ?_⟩
  rw [integral_prod _ hf]
  exact integral_congr_ae (h.mono fun _ hx => hx.2)

private theorem trace_integrable {A : X → M} (ha : MemLp A 2 μ) :
    Integrable (fun x => trace (A x * (A x)ᴴ)) μ :=
  (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.integrable_comp
    (ha.integrable_mul ha.star)

/-- The independent input need only be isotropic. -/
theorem action_second [SFinite μ] [SFinite ν] {A : X → M} {V : Y → E}
    (ha : MemLp A 2 μ) (hv : AEStronglyMeasurable V ν) (hi : Geometry.Iso ν V) :
    Integrable (fun p : X × Y => ‖toEuclideanLin (A p.1) (V p.2)‖^2) (μ.prod ν) ∧
      (∫ p : X × Y, ‖toEuclideanLin (A p.1) (V p.2)‖^2 ∂μ.prod ν) =
        ∫ x, trace (A x * (A x)ᴴ) ∂μ :=
  product_square (action_measurable ha.aestronglyMeasurable.comp_fst hv.comp_snd)
    (Eventually.of_forall fun x => fixed_action hi (A x)) (trace_integrable ha)

/-- Single-matrix row cost with the sharp dimension constant. -/
theorem action_second_limit [SFinite μ] [SFinite ν] {U : X → M} {V : Y → E}
    (hu : MemLp U 2 μ) (hs : ∀ᵐ x ∂μ, (U x).IsHermitian)
    (ht : (∫ x, trace ((U x)^2) ∂μ) ≤ (d : ℝ))
    (hg : AEStronglyMeasurable V ν) (hi : Geometry.Iso ν V) :
    MemLp (fun p : X × Y => toEuclideanLin (U p.1) (V p.2)) 2 (μ.prod ν) ∧
      (∫ p : X × Y, ‖toEuclideanLin (U p.1) (V p.2)‖^2 ∂μ.prod ν) ≤ (d : ℝ) := by
  obtain ⟨ha,hb⟩ := action_second hu hg hi
  have hm := action_measurable (μ := μ.prod ν) hu.aestronglyMeasurable.comp_fst hg.comp_snd
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ha, hb.trans_le (le_trans ?_ ht)⟩
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx.eq,sq]

/-- Separate square integrability suffices for a product of independent matrices. -/
theorem matrix_product_memLp [SFinite μ] [SFinite ν] {A : X → M} {B : Y → M}
    (ha : MemLp A 2 μ) (hb : MemLp B 2 ν) :
    MemLp (fun p : X × Y => A p.1 * B p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : X × Y => A p.1 * B p.2) (μ.prod ν) :=
    ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (ha.norm.integrable_sq.mul_prod hb.norm.integrable_sq).mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hm)
  filter_upwards with p
  change ‖‖A p.1 * B p.2‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _

private theorem trace_product_integral {A : X → M} (ha : Integrable A μ) (B : M) :
    (∫ x, trace (B * A x) ∂μ) = trace (B * (∫ x, A x ∂μ)) :=
  ((traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ M B)).integral_comp_comm ha

/-- Exact trace factorisation for three independent inputs. -/
theorem double_action_second [SFinite μ] [SFinite ν] [SFinite ρ]
    {A : X → M} {B : Y → M} {G : Z → E} (ha : MemLp A 2 μ) (hb : MemLp B 2 ν)
    (hg : AEStronglyMeasurable G ρ) (hi : Geometry.Iso ρ G) :
    MemLp (fun p : (X × Y) × Z => toEuclideanLin (A p.1.1 * B p.1.2) (G p.2)) 2
        ((μ.prod ν).prod ρ) ∧
      (∫ p : (X × Y) × Z, ‖toEuclideanLin (A p.1.1 * B p.1.2) (G p.2)‖^2
        ∂(μ.prod ν).prod ρ) = trace ((∫ x, (A x)ᴴ * A x ∂μ) * (∫ y, B y * (B y)ᴴ ∂ν)) := by
  have hw := matrix_product_memLp ha hb
  obtain ⟨ha',he⟩ := action_second hw hg hi
  have hm := action_measurable (μ := (μ.prod ν).prod ρ)
    hw.aestronglyMeasurable.comp_fst hg.comp_snd
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ha',he.trans ?_⟩
  rw [integral_prod _ (trace_integrable hw)]
  have h₁ : Integrable (fun x => (A x)ᴴ * A x) μ := ha.star.integrable_mul ha
  have h₂ : Integrable (fun y => B y * (B y)ᴴ) ν := hb.integrable_mul hb.star
  rw [trace_mul_comm, ← trace_product_integral h₁]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [trace_mul_comm, ← trace_product_integral h₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [conjTranspose_mul]
  simpa only [mul_assoc] using trace_mul_comm (A x * (B y * (B y)ᴴ)) ((A x)ᴴ)

/-- The two-matrix term is controlled by the square of the mean matrix,
rather than by the fourth moment of one sample. -/
theorem double_action_second_limit [SFinite μ] [SFinite ν] {U : X → M} {V : Y → E}
    (hu : MemLp U 2 μ) (hs : ∀ᵐ x ∂μ, (U x).IsHermitian)
    (ht : trace ((∫ x, (U x)^2 ∂μ)^2) ≤ (d : ℝ))
    (hg : AEStronglyMeasurable V ν) (hi : Geometry.Iso ν V) :
    MemLp (fun p : (X × X) × Y => toEuclideanLin (U p.1.1 * U p.1.2) (V p.2)) 2
        ((μ.prod μ).prod ν) ∧
      (∫ p : (X × X) × Y, ‖toEuclideanLin (U p.1.1 * U p.1.2) (V p.2)‖^2
        ∂(μ.prod μ).prod ν) ≤ (d : ℝ) := by
  obtain ⟨hm,he⟩ := double_action_second hu hu hg hi
  have h₁ : (∫ x, (U x)ᴴ * U x ∂μ) = ∫ x, (U x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx.eq, sq]
  have h₂ : (∫ x, U x * (U x)ᴴ ∂μ) = ∫ x, (U x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx.eq, sq]
  rw [h₁,h₂,← sq] at he
  exact ⟨hm,he.trans_le ht⟩

end ConvexMix.SteinMoments

import GSFields
import SteinMoments

/-! Exchange a summand with the Gaussian coordinate, conditional on the
other summands. This single identity treats both representatives. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
variable {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E

/-- The projected Stein identity in every direction, using the adjoint
so no matrix symmetry assumption is needed for this step. -/
def MatrixIBP (μ : Measure E) (T : E → M) : Prop :=
  ∀ b : E, let u := fun x => LinearMap.adjoint (Matrix.toEuclideanLin (T x)) b
           MemLp u 2 μ ∧ Identity μ id b u

theorem swap_frozen {T : E → M} (hT : MatrixIBP μ T) (hm : MemLp id 2 μ)
    {f : E → ℝ} (hf : BoundedTest f) (a s : ℝ) (b z : E) :
    s * (∫ x, ∫ g, ⟪x,b⟫ * f (a • x + z + s • g) ∂γ ∂μ) =
      a * (∫ x, ∫ g, ⟪Matrix.toEuclideanLin (T x) g,b⟫ * f (a • x + z + s • g) ∂γ ∂μ) := by
  let u := fun x => LinearMap.adjoint (Matrix.toEuclideanLin (T x)) b
  obtain ⟨hu,he⟩ := hT b
  let A := fun p : E × E => a • p.1 + z + s • p.2
  have hc : Continuous A := by unfold A; fun_prop
  obtain ⟨B,hB⟩ := hf.2
  have hl : Integrable (fun p : E × E => ⟪p.1,b⟫ * f (A p)) (μ.prod γ) :=
    (((hm.integrable (by norm_num)).inner_const (𝕜 := ℝ) b).comp_fst γ).mul_bdd
      (hf.1.continuous.comp hc).aestronglyMeasurable (Eventually.of_forall fun _ => (hB _).1)
  have hr : Integrable (fun p : E × E => ⟪grad f (A p),u p.1⟫) (μ.prod γ) :=
    inner_int (MemLp.of_bound ((grad_cont hf.1).comp hc).aestronglyMeasurable B
      (Eventually.of_forall fun _ => (hB _).2)) (hu.comp_fst _)
  have hx (g : E) : (∫ x, ⟪x,b⟫ * f (a • x + z + s • g) ∂μ) =
      a * ∫ x, ⟪grad f (a • x + z + s • g),u x⟫ ∂μ := by
    have h := he _ (affine_bounded hf a (z+s • g)).1
    simp only [id_eq,affine_grad hf.1,real_inner_smul_left,Function.comp_apply] at h
    simp only [← add_assoc] at h
    rw [integral_const_mul] at h
    exact h
  have hg (x : E) : (∫ g, ⟪Matrix.toEuclideanLin (T x) g,b⟫ * f (a • x + z + s • g) ∂γ) =
      s * ∫ g, ⟪grad f (a • x + z + s • g),u x⟫ ∂γ := by
    have h := gaussian_ibp d _ (affine_bounded hf s (a • x+z)) (u x)
    simp only [affine_grad hf.1,real_inner_smul_left,Function.comp_apply] at h
    simp only [add_comm (s • _) (a • x + z)] at h
    rw [integral_const_mul] at h
    simp only [← LinearMap.adjoint_inner_right]
    simpa only [u, real_inner_comm _ (LinearMap.adjoint _ b)] using h
  rw [integral_integral_swap (f := fun x g => ⟪x,b⟫ * f (a • x + z + s • g)) hl]
  simp_rw [hx,hg,integral_const_mul]
  rw [integral_integral_swap (f := fun x g => ⟪grad f (a • x + z + s • g),u x⟫) hr]
  ring

def samples (μ : Measure E) (n : ℕ) := (iid μ n).prod γ

instance samples_prob : IsProbabilityMeasure (samples μ n) := by unfold samples; infer_instance

def dataPair (p : (Fin n → E) × E) := (normalizedSum p.1, p.2)

theorem pair_preserving (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (dataPair (n := n)) (samples μ n)
      (((iid μ n).map normalizedSum).prod γ) :=
  (show MeasurePreserving normalizedSum (iid μ n) _ from
    ⟨sum_cont.measurable,rfl⟩).prod (MeasurePreserving.id γ)

def testWeight (s : ℝ) (f : E → ℝ) (p : (Fin n → E) × E) := f (path s (dataPair p))

theorem swap_slot {T : E → M} (hT : MatrixIBP μ T) (hm : MemLp id 2 μ)
    {f : E → ℝ} (hf : BoundedTest f) (s : ℝ) (j : Fin n) (b : (Fin n → E) → E)
    (hfree : ∀ x y, (∀ i, i ≠ j → x i = y i) → b x = b y)
    (h1 : Integrable (fun p => ⟪p.1 j,b p.1⟫ * testWeight s f p) (samples μ n))
    (h2 : Integrable (fun p => ⟪Matrix.toEuclideanLin (T (p.1 j)) p.2,b p.1⟫ *
      testWeight s f p) (samples μ n)) :
    s * (∫ p, ⟪p.1 j,b p.1⟫ * testWeight s f p ∂samples μ n) =
      (scale s * (Real.sqrt n)⁻¹) * (∫ p, ⟪Matrix.toEuclideanLin (T (p.1 j)) p.2,b p.1⟫ *
        testWeight s f p ∂samples μ n) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    unfold samples at h1 h2 ⊢
    rw [integral_prod _ h1,integral_prod _ h2,
      integrate_slot j h1.integral_prod_left,integrate_slot j h2.integral_prod_left,
      ← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    let I := fun x => j.insertNth (α := fun _ => E) x y
    have hb (x) : b (I x) = b (I 0) := by
      apply hfree
      intro i hi
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [I, Fin.insertNth_apply_succAbove]
    let a := scale s * (Real.sqrt (m+1:ℕ))⁻¹
    have hw (x g) : testWeight s f (I x,g) =
        f (a • x + a • (∑ i, y i) + s • g) := by
      unfold testWeight path dataPair normalizedSum
      simp only [I,Fin.sum_univ_succAbove _ j,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
        smul_add,smul_smul,a]
    have hi (x) : I x j = x := Fin.insertNth_apply_same _ _ _
    change s * (∫ x, ∫ g, ⟪I x j,b (I x)⟫ * testWeight s f (I x,g) ∂γ ∂μ) =
      a * (∫ x, ∫ g, ⟪Matrix.toEuclideanLin (T (I x j)) g,b (I x)⟫ *
        testWeight s f (I x,g) ∂γ ∂μ)
    simp_rw [hi,hb,hw]
    exact swap_frozen hT hm hf a s _ _
end ConvexMix.Stein

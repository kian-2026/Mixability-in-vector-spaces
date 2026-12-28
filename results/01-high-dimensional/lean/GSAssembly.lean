import GSCost
import OffDiagonal
import SteinAction

/-!
# Second moments and orthogonality of the actual Stein representatives

The independent-sample law here is the product of the entire row and one
Gaussian. Centering a term in either sample slot removes all mixed terms
except those indexed by an identical or reversed pair.
-/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
open ConvexMix.Group SteinMoments Schedule.Gaussian
variable {d l : ℕ} {s : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E

/-- Work first with the already-centered kernel and its two trace bounds. -/
theorem fields_cost_centered {U : E → M} (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hm : MemLp id 2 μ) (hi : Geometry.Iso μ id) (hu : MemLp U 2 μ)
    (hsym : ∀ᵐ x ∂μ, (U x).IsHermitian) (h0 : (∫ x, U x ∂μ) = 0)
    (ht : (∫ x, trace ((U x)^2) ∂μ) ≤ (d:ℝ))
    (ht' : trace ((∫ x, (U x)^2 ∂μ)^2) ≤ (d:ℝ)) :
    let ρ := (iid μ l).prod γ
    MemLp (R1 U) 2 ρ ∧ MemLp (R2 U s) 2 ρ ∧ (∫ p, ⟪R1 U p,R2 U s p⟫ ∂ρ) = 0 ∧
      (∫ p, ‖R1 U p‖^2 ∂ρ) ≤ d/l ∧ (∫ p, ‖R2 U s p‖^2 ∂ρ) ≤ d/l * ratio l s := by
  let a := fun z x => toEuclideanLin (U x) z
  let F := fun x y => toEuclideanLin (U x) y
  let f := fun _ : E => F
  let g := fun z x y => toEuclideanLin (U x * U y) z
  have hui := hu.integrable (by norm_num)
  have hmi := hm.integrable (by norm_num)
  have hgi := (gauss_mem (d := d)).integrable (by norm_num)
  obtain ⟨ha, had⟩ := action_second_limit hu hsym ht continuous_id.aestronglyMeasurable gaussian_iso
  obtain ⟨hf₀, hd₀⟩ := action_second_limit hu hsym ht continuous_id.aestronglyMeasurable hi
  obtain ⟨hg, hgd⟩ := double_action_second_limit hu hsym ht'
    continuous_id.aestronglyMeasurable gaussian_iso
  have hf : MemLp (fun p : (E × E) × E => f p.2 p.1.1 p.1.2) 2 ((μ.prod μ).prod γ) :=
    hf₀.comp_fst γ
  have hfd : (∫ p, ‖f p.2 p.1.1 p.1.2‖^2 ∂(μ.prod μ).prod γ) ≤ (d:ℝ) := by
    rw [integral_fun_fst (fun p : E × E => ‖F p.1 p.2‖^2),probReal_univ,one_smul]
    exact hd₀
  have hac : ∀ᵐ z ∂γ, (∫ x, a z x ∂μ) = 0 :=
    Eventually.of_forall fun z => centered_action hui h0 z
  have hfl : ∀ᵐ z ∂γ, ∀ᵐ y ∂μ, (∫ x, f z x y ∂μ) = 0 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun y => centered_action hui h0 y
  have hfr : ∀ᵐ z ∂γ, ∀ᵐ x ∂μ, (∫ y, f z x y ∂μ) = 0 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun x => iso_action_zero hi hmi (U x)
  have hgl : ∀ᵐ z ∂γ, ∀ᵐ y ∂μ, (∫ x, g z x y ∂μ) = 0 :=
    Eventually.of_forall fun z => Eventually.of_forall fun y =>
      centered_matrix_left hui h0 (U y) z
  have hgr : ∀ᵐ z ∂γ, ∀ᵐ x ∂μ, (∫ y, g z x y ∂μ) = 0 :=
    Eventually.of_forall fun z => Eventually.of_forall fun x =>
      centered_matrix_right hui h0 (U x) z
  have hg0 : ∀ᵐ p ∂μ.prod μ, (∫ z, g z p.1 p.2 ∂γ) = 0 :=
    Eventually.of_forall fun p => iso_action_zero gaussian_iso hgi (U p.1 * U p.2)
  have h₁ := unary_mem_param (a := a) ha l
  have h₂ := off_diagonal_mem_param (f := f) hf l
  have h₃ := off_diagonal_mem_param (f := g) hg l
  have h₁₂ := off_diagonal_orthogonal_param (a := a) (f := f) hf hfl hfr ha l
  have h₁₃ := off_diagonal_orthogonal_param (a := a) (f := g) hg hgl hgr ha l
  have h₂₃ := off_diagonal_cross_param (F := F) (g := g) hf hg hg0 l
  have t₁ := unary_sq_param (a := a) ha hac had l
  have t₂ := off_diagonal_sq_param (f := f) hf hfl hfr hfd l
  have t₃ := off_diagonal_sq_param (f := g) hg hgl hgr hgd l
  exact scale_fields (l := l) (by exact_mod_cast hl) hs h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ t₁ t₂ t₃

/-- The second moments of R₁ and R₂, and their L² orthogonality, follow
from the single positive-semidefinite test inequality for T. -/
theorem fields_cost {T : E → M} (hl : 2000 ≤ l) (hs : s ∈ Ioo (0:ℝ) 1)
    (hm : MemLp id 2 μ) (hi : Geometry.Iso μ id) (hLp : MemLp T 2 μ)
    (hsym : ∀ᵐ x ∂μ, (T x).IsHermitian) (hI : (∫ x, T x ∂μ) = 1)
    (htrace : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2)) :
    let U := fun x => T x - 1
    let ρ := (iid μ l).prod γ
    MemLp (R1 U) 2 ρ ∧ MemLp (R2 U s) 2 ρ ∧ (∫ p, ⟪R1 U p,R2 U s p⟫ ∂ρ) = 0 ∧
      (∫ p, ‖R1 U p‖^2 ∂ρ) ≤ d/l ∧ (∫ p, ‖R2 U s p‖^2 ∂ρ) ≤ d/l * ratio l s := by
  obtain ⟨ht, ht'⟩ := matrix_bounds hLp hsym hI htrace
  apply fields_cost_centered (U := fun x => T x - 1) hl hs hm hi
    (hLp.sub (memLp_const 1)) _ _ ht ht'
  · filter_upwards [hsym] with x hx
    exact hx.sub isHermitian_one
  · rw [integral_sub (hLp.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, hI, sub_self]

end ConvexMix.Stein

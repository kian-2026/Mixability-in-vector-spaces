import GaussAction
import GSAssembly
import GSAtoms
import GSBlend
import SteinMatch

/-! Coupling a normalized sum to a Gaussian by the two-representative method. -/
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
variable {d l : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E

theorem sum_speed (hl : 2000 ≤ l) {T : E → M} (hm : MemLp id 2 μ)
    (hi : Geometry.Iso μ id) (hLp : MemLp T 2 μ)
    (hsym : ∀ᵐ x ∂μ, (T x).IsHermitian) (hI : (∫ x, T x ∂μ) = 1)
    (htrace : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2))
    (hibp : MatrixIBP μ T) : SpeedBound ((iid μ l).map normalizedSum) γ l := by
  let U := fun x => T x - 1
  have hu : MemLp U 2 μ := hLp.sub (memLp_const _)
  have hp : Pieces μ U l := ⟨atom1_mem hu,fun _ _ hij => atom2_mem hi hu hij,
    fun _ _ hij => atom3_mem hu hij⟩
  have ht : MatrixIBP μ (fun x => U x + 1) := by simpa only [U, sub_add_cancel]
  intro s hs
  obtain ⟨h1,h2,ho,h1',h2'⟩ := fields_cost hl hs hm hi hLp hsym hI htrace
  refine ⟨_,_,samples μ l,dataPair,inferInstance,pair_preserving μ l,?_⟩
  exact speedWitness_of_pair (pair_preserving μ l).measurable
    (by exact_mod_cast hl) hs h1 h2
    (fun i _ hf => match_one ht hm hp (by omega) hs (axis i) hf)
    (fun i _ hf => match_two ht hm hp (by omega) hs (axis i) hf)
    ho h1' h2'

theorem sharp_sum (hd : 2 ≤ d) (hl : 2000 ≤ l)
    (hc : ∃ S, IsCompact S ∧ μ Sᶜ = 0) {T : E → M}
    (hi : Geometry.Iso μ id) (hLp : MemLp T 2 μ)
    (hsym : ∀ᵐ x ∂μ, (T x).IsHermitian) (hI : (∫ x, T x ∂μ) = 1)
    (htrace : ∀ H : M, H.PosSemidef →
      (∫ x, trace (H * T x * H * T x) ∂μ) ≤ 2 * trace (H^2))
    (hibp : MatrixIBP μ T) :
    transportSq ((iid μ l).map normalizedSum) γ < (↑(0.59^2*(d:ℝ)/l : ℝ) : EReal) := by
  have : IsProbabilityMeasure ((iid μ l).map normalizedSum) :=
    probability_map sum_cont.measurable.aemeasurable
  exact speed_transport59 hd (by exact_mod_cast hl) (cmem (normalized_compact hc l) continuous_id)
    gauss_mem (sum_speed hl (cmem hc continuous_id) hi hLp hsym hI htrace hibp)
end ConvexMix.Stein

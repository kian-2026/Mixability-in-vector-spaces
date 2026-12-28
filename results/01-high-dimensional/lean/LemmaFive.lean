import RowSpeed
import SteinLinear
import GSRows

/-! The explicit Gaussian row lemma under the paper's Stein input.
The trace inequality and integration by parts are separated from all
probabilistic estimates. No numerical Poincaré constant is needed here. -/
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Stein Schedule.Gaussian ConvexMix.Group
variable {d l k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E

/-- Square-integrable symmetric Stein matrix and its positive-semidefinite
test bound. The identity is tested on C¹ scalar functions. -/
def SteinInput (μ : Measure E) : Prop :=
  ∃ T : E → M, MemLp T 2 μ ∧ (∀ᵐ x ∂μ, (T x).IsHermitian) ∧
    (∀ v : E, Identity μ id v (fun x => toEuclideanLin (T x) v)) ∧
    ∀ H : M, H.PosSemidef → (∫ x, trace (H*T x*H*T x) ∂μ) ≤ 2 * trace (H^2)

theorem SteinInput.transport {μ : Measure E} [IsProbabilityMeasure μ] (h : SteinInput μ)
    (hd : 2 ≤ d) (hl : 2000 ≤ l) (hc : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) :
    transportSq ((iid μ l).map normalizedSum) γ < (↑(0.59^2*(d:ℝ)/l : ℝ) : EReal) := by
  obtain ⟨T,hT,hs,hid,htr⟩ := h
  have ibp := matrixIBP_of_symmetric hs hT hid
  exact sharp_sum hd hl hc hi hT hs (ibp.mean_eq_one hi) htr ibp

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem white_row_transport (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinInput (K.uniform.map (K.white L))) (m : ℕ) (hm : 2000 ≤ m) :
    transportSq ((iid (K.uniform.map (K.white L)) m).map normalizedSum) γ <
      (↑(0.59^2*(d:ℝ)/m : ℝ) : EReal) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have : IsProbabilityMeasure (K.uniform.map (K.white L)) :=
    probability_map hc.measurable.aemeasurable
  apply h.transport hd hm
  · have hh := isCompact_range hc
    refine ⟨_,hh,?_⟩
    rw [Measure.map_apply hc.measurable hh.measurableSet.compl]
    simp
  · intro v hv
    have cp : Continuous (fun x : E => ⟪x,v⟫) := continuous_id.inner continuous_const
    simp only [id_eq]
    rw [integral_map hc.aemeasurable cp.aestronglyMeasurable,
        integral_map (f := fun x => ⟪x,v⟫^2) hc.aemeasurable (cp.pow 2).aestronglyMeasurable]
    exact hi v hv

/-- Lemma 5, first conclusion, with the entire independent row retained. -/
theorem lemma5_gaussian (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinInput (K.uniform.map (K.white L))) (hl : 2000 ≤ l) :
    ∃ Q : Measure (E × (Fin l → K.K)), IsProbabilityMeasure Q ∧
      Q.fst = γ ∧ Q.snd = Measure.pi (fun _ : Fin l => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.2 - Real.sqrt l • z.1‖^2 ∂Q) ≤ 0.59^2*d := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  exact lift_row hc.measurable (by omega)
    (rowApprox_of_transport (K.white_row_transport L hd hi h l hl))

/-- Lemma 5, second conclusion. Both row marginals have their exact
product laws, even when their lengths differ by one. -/
theorem lemma5_rows (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinInput (K.uniform.map (K.white L)))
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1) :
    ∃ P : Measure ((Fin l → K.K) × (Fin k → K.K)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => K.uniform) ∧
      P.snd = Measure.pi (fun _ : Fin k => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.1 + rowSum (K.white L) z.2‖^2 ∂P)/4 ≤ 0.35*d :=
  K.couple_white_rows L hi hl hk hdiff (K.white_row_transport L hd hi h)

end Body
end ConvexMix

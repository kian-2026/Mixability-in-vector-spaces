import RowGlue
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Stein Schedule.Gaussian ConvexMix.Group

/-!
# Transport input for the explicit four-row argument

A row needs only a bound on the transport of its normalized sum. This
formulation permits approximation of the input law without selecting a
Stein matrix field at the limit.
-/

variable {d m l k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def RowTransport (μ : Measure E) : Prop :=
  ∀ m : ℕ, 2000 ≤ m → transportSq ((iid μ m).map normalizedSum) (stdGaussian E) <
    (↑(0.59^2*d/m : ℝ) : EReal)

variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem RowTransport.of_stein (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinInput (K.uniform.map (K.white L))) :
    RowTransport (K.uniform.map (K.white L)) :=
  K.white_row_transport L hd hi h

theorem Body.gaussian_of_transport (h : RowTransport (K.uniform.map (K.white L)))
    (hl : 2000 ≤ l) :
    ∃ Q : Measure (E × (Fin l → K.K)), IsProbabilityMeasure Q ∧
      Q.fst = stdGaussian E ∧ Q.snd = Measure.pi (fun _ : Fin l => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.2 - Real.sqrt l • z.1‖^2 ∂Q) ≤ 0.59^2*d := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  exact lift_row hc.measurable (by omega) (rowApprox_of_transport (h l hl))

namespace Schedule

theorem seed_of_transport (_hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : RowTransport (K.uniform.map (K.white L))) (hm : 8000 ≤ m) :
    Nonempty (Seed K.uniform (K.white L) (sizes m)) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hy : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  obtain ⟨P,hp,h1,h2,hv⟩ := K.couple_white_rows L hi
    (l := m/2/2) (k := m/2-m/2/2) (by omega) (by omega) (near_halves (m/2)) h
  obtain ⟨R,hr,h3,h4,hw⟩ := K.couple_white_rows L hi
    (l := (m-m/2)/2) (k := m-m/2-(m-m/2)/2) (by omega) (by omega) (near_halves (m-m/2)) h
  exact seed_of_rows hy h1 h2 h3 h4 hv hw

end Schedule
end ConvexMix


import WhiteMAD
import Untilted
import PriceEndpoint
import PriceKernels
import RadiusLaplace
import RepeatedPartner
import KLSDensity

/-!
# Explicit threshold reductions

The row plan, dual prices, radial tail and final budget are internal.
The local laws needed to populate the four rows remain hypotheses.
-/
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.AnchorTail
variable {d n : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem anchors_of_partners {P : ℝ} (hd : 9000 ≤ d) (hP : 0 < P)
    (hi : Geometry.Iso K.uniform (K.white L))
    (hp : Poincare K.uniform (K.white L) P)
    (ha : K.RepeatedPartners (fun x => ‖K.white L x‖)) :
    K.AnchorEstimates P := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hy : Continuous (K.white L) := L.continuous.comp
    (continuous_subtype_val.sub continuous_const)
  exact ⟨_,hy.norm.measurable,concentration hy hi hp hP,ha.bounds hd⟩

theorem uniform9000_of_partners (hd : 9000 ≤ d)
    (hi : Geometry.Iso K.uniform (K.white L)) (hp : Poincare K.uniform (K.white L) 14)
    (ha : K.RepeatedPartners (fun x => ‖K.white L x‖))
    (hr : K.FourRowEstimates 14 9000 0.27 673.9 1.8127) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.balanced9000_of_samples hd (K.anchors_of_partners L hd (by norm_num) hi hp ha) hr hn

theorem uniform14000_of_partners (hd : 14000 ≤ d)
    (hi : Geometry.Iso K.uniform (K.white L)) (hp : Poincare K.uniform (K.white L) 25)
    (ha : K.RepeatedPartners (fun x => ‖K.white L x‖))
    (hr : K.FourRowEstimates 25 14000 0.24 992.7 1.8654) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.balanced14000_of_samples hd
    (K.anchors_of_partners L (by omega) (by norm_num) hi hp ha) hr hn

/-- A separate specialization with the upstream integer Poincaré signature. -/
theorem uniform9000_of_kls14
    (h14 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (ha : K.RepeatedPartners (fun x => ‖K.white L x‖))
    (hr : K.FourRowEstimates 14 9000 0.27 673.9 1.8127) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.uniform9000_of_partners L hd hi (K.white_poincare14 L h14 (by omega) hi) ha hr hn

open ConvexMix.Schedule

/-- A spectral gap on every whitening of this body. Only one is needed. -/
def WhiteGap (K : Body d) (P : ℝ) : Prop :=
  ∀ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso K.uniform (K.white L) → Poincare K.uniform (K.white L) P

/-- Uniform volume with the spectral and sampling hypotheses exposed. -/
theorem theorem2_9000 (hd : 9000 ≤ d) (hp : K.WhiteGap 14)
    (hu : K.UntiltedEstimates 14 9000 0.27 673.9 1.8127)
    (hr : K.FourRowEstimates 14 9000 0.27 673.9 1.8127) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  obtain ⟨T,hi⟩ := K.exists_white
  have hc := cutPartners_of_samples (by norm_num) hd (by norm_num) (by norm_num)
    partner9000 plan9000 hu
  have ha := repeated_of_cuts (by omega) (K.white_half_cuts T hi) hc
  exact K.uniform9000_of_partners T hd hi (hp T hi) ha hr hn

/-- Uniform volume with the spectral and sampling hypotheses exposed. -/
theorem theorem2_14000 (hd : 14000 ≤ d) (hp : K.WhiteGap 25)
    (hu : K.UntiltedEstimates 25 14000 0.24 992.7 1.8654)
    (hr : K.FourRowEstimates 25 14000 0.24 992.7 1.8654) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  obtain ⟨T,hi⟩ := K.exists_white
  have hc := cutPartners_of_samples (by norm_num) hd (by norm_num) (by norm_num)
    partner14000 plan14000 hu
  have ha := repeated_of_cuts (by omega) (K.white_half_cuts T hi) hc
  exact K.uniform14000_of_partners T hd hi (hp T hi) ha hr hn

/-- Signature for a future import of the upstream Poincaré theorem. -/
theorem theorem2_9000_of_kls14
    (h14 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hd : 9000 ≤ d) (hu : K.UntiltedEstimates 14 9000 0.27 673.9 1.8127)
    (hr : K.FourRowEstimates 14 9000 0.27 673.9 1.8127) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.theorem2_9000 hd (fun T hi => K.white_poincare14 T h14 (by omega) hi) hu hr hn

end ConvexMix.Body

import TheoremTwo
import UniformVolume
import Simplex
import SteinTrace
import RowTransport
import RowEstimates

/-!
# The two explicit uniform-volume thresholds

The inputs in dimension d are a Poincaré bound and a quantitative transport
bound for normalized sums, in one common isotropic coordinate system for
each body. A Stein matrix with the trace estimate suffices for transport.
The choice may depend on the body. In particular this
also covers the full-dimensional cut bodies used in the repeated repair.
All row laws, numerical budgets, and the necessity of d+1 are internal.
-/

open MeasureTheory
open scoped NNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body
open ConvexMix.Schedule

variable {d n : ℕ} (K : Body d)

/-- One isotropic realization per body in this dimension. -/
def ExplicitInput (d : ℕ) (P : ℝ) : Prop :=
  ∀ Q : Body d, ∃ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso Q.uniform (Q.white L) ∧ Poincare Q.uniform (Q.white L) P ∧
      SteinInput (Q.uniform.map (Q.white L))

/-- The remaining matrix requirement when a separate KLS theorem is supplied. -/
def WhiteStein (d : ℕ) : Prop :=
  ∀ Q : Body d, ∃ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso Q.uniform (Q.white L) ∧ SteinInput (Q.uniform.map (Q.white L))

/-- Sufficient to establish the matrix estimate on normalized bodies. -/
theorem whiteStein_of_admissible
    (hs : ∀ ν : Measure (KLS.Space d), KLS.admissibleMeasure ν → SteinInput ν) :
    WhiteStein d := by
  intro Q
  obtain ⟨L,hi⟩ := Q.exists_white
  exact ⟨L,hi,hs _ (Q.kls_admissible L hi)⟩

/-- A spectral bound in this dimension suffices. -/
theorem explicitInput_of_kls {C : ℝ≥0}
    (hc : ∀ {ν : Measure (KLS.Space d)}, KLS.admissibleMeasure ν →
      C ∈ KLS.poincareConstants ν) (hs : WhiteStein d) :
    ExplicitInput d (C : ℝ) := by
  intro Q
  obtain ⟨L,hi,h⟩ := hs Q
  exact ⟨L,hi,Q.poincare_of_kls L (hc (Q.kls_admissible L hi)),h⟩

/-- The quantitative transport bound can be used directly, without a matrix
field for the limiting volume law. -/
def TransportInput (d : ℕ) (P : ℝ) : Prop :=
  ∀ Q : Body d, ∃ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso Q.uniform (Q.white L) ∧ Poincare Q.uniform (Q.white L) P ∧
      RowTransport (Q.uniform.map (Q.white L))

def WhiteTransport (d : ℕ) : Prop :=
  ∀ Q : Body d, ∃ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso Q.uniform (Q.white L) ∧ RowTransport (Q.uniform.map (Q.white L))

theorem ExplicitInput.transport {P : ℝ} (h : ExplicitInput d P) (hd : 2 ≤ d) :
    TransportInput d P := by
  intro Q
  obtain ⟨L,hi,hp,hs⟩ := h Q
  exact ⟨L,hi,hp,RowTransport.of_stein Q L hd hi hs⟩

theorem WhiteStein.transport (h : WhiteStein d) (hd : 2 ≤ d) :
    WhiteTransport d := by
  intro Q
  obtain ⟨L,hi,hs⟩ := h Q
  exact ⟨L,hi,RowTransport.of_stein Q L hd hi hs⟩

theorem transportInput_of_kls {C : ℝ≥0}
    (hc : ∀ {ν : Measure (KLS.Space d)}, KLS.admissibleMeasure ν →
      C ∈ KLS.poincareConstants ν) (hs : WhiteTransport d) :
    TransportInput d (C : ℝ) := by
  intro Q
  obtain ⟨L,hi,h⟩ := hs Q
  exact ⟨L,hi,Q.poincare_of_kls L (hc (Q.kls_admissible L hi)),h⟩

/-- The explicit threshold 9000, including the critical count n = d+1. -/
theorem transport9000 (hd : 9000 ≤ d) (h : TransportInput d 14) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  obtain ⟨L,hi,hp,hs⟩ := h K
  have hu : K.UntiltedEstimates 14 9000 0.27 673.9 1.8127 :=
    untilted_rows_transport K hd (by norm_num) (fun Q _ => h Q) (by norm_num)
  have hr : K.FourRowEstimates 14 9000 0.27 673.9 1.8127 :=
    four_rows_transport K L hd hi (by norm_num) hp hs (by norm_num) (by norm_num)
  have hc := cutPartners_of_samples (by norm_num) hd (by norm_num) (by norm_num)
    partner9000 plan9000 hu
  have ha := repeated_of_cuts hd (K.white_half_cuts L hi) hc
  exact K.uniform9000_of_partners L hd hi hp ha hr hn

/-- Sharpness refers to the uniform count over bodies, not to the dimension threshold. -/
theorem transport9000_sharp (hd : 9000 ≤ d) (h : TransportInput d 14) (hn : 0 < n) :
    (∀ Q : Body d, Q.Balanced n Q.uniform) ↔ d+1 ≤ n :=
  ⟨universal_count_lower hn,fun hc Q => Q.transport9000 hd h hc⟩

/-- Literal random vectors in the original coordinates with exact volume marginals. -/
theorem wang9000_of_transport (hd : 9000 ≤ d) (h : TransportInput d 14) (hn : d+1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid :=
  (K.transport9000 hd h hn).uniform_realization

/-- Specialization to the upstream numerical Poincaré signature. -/
theorem transport9000_of_kls14
    (h14 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hs : WhiteTransport d) (hd : 9000 ≤ d) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  apply K.transport9000 hd _ hn
  simpa only [NNReal.coe_ofNat] using
    transportInput_of_kls (C := 14) (h14 (m := d) (by omega)) hs

/-- The explicit threshold 14000, including the critical count n = d+1. -/
theorem transport14000 (hd : 14000 ≤ d) (h : TransportInput d 25) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  obtain ⟨L,hi,hp,hs⟩ := h K
  have hu : K.UntiltedEstimates 25 14000 0.24 992.7 1.8654 :=
    untilted_rows_transport K (by omega) (by norm_num) (fun Q _ => h Q) (by norm_num)
  have hr : K.FourRowEstimates 25 14000 0.24 992.7 1.8654 :=
    four_rows_transport K L (by omega) hi (by norm_num) hp hs (by norm_num) (by norm_num)
  have hc := cutPartners_of_samples (by norm_num) hd (by norm_num) (by norm_num)
    partner14000 plan14000 hu
  have ha := repeated_of_cuts (by omega) (K.white_half_cuts L hi) hc
  exact K.uniform14000_of_partners L hd hi hp ha hr hn

/-- Sharpness refers to the uniform count over bodies, not to the dimension threshold. -/
theorem transport14000_sharp (hd : 14000 ≤ d) (h : TransportInput d 25) (hn : 0 < n) :
    (∀ Q : Body d, Q.Balanced n Q.uniform) ↔ d+1 ≤ n :=
  ⟨universal_count_lower hn,fun hc Q => Q.transport14000 hd h hc⟩

/-- Literal random vectors in the original coordinates with exact volume marginals. -/
theorem wang14000_of_transport (hd : 14000 ≤ d) (h : TransportInput d 25) (hn : d+1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid :=
  (K.transport14000 hd h hn).uniform_realization

/-- Specialization to the upstream numerical Poincaré signature. -/
theorem transport14000_of_kls25
    (h25 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (25 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hs : WhiteTransport d) (hd : 14000 ≤ d) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  apply K.transport14000 hd _ hn
  simpa only [NNReal.coe_ofNat] using
    transportInput_of_kls (C := 25) (h25 (m := d) (by omega)) hs

/-! ## Specialization to the Stein matrix assumption -/

/-- The explicit threshold 9000, including the critical count n = d+1. -/
theorem explicit9000 (hd : 9000 ≤ d) (h : ExplicitInput d 14) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.transport9000 hd (h.transport (by omega)) hn

/-- Sharpness refers to the uniform count over bodies, not to the dimension threshold. -/
theorem explicit9000_sharp (hd : 9000 ≤ d) (h : ExplicitInput d 14) (hn : 0 < n) :
    (∀ Q : Body d, Q.Balanced n Q.uniform) ↔ d+1 ≤ n :=
  ⟨universal_count_lower hn,fun hc Q => Q.explicit9000 hd h hc⟩

/-- Literal random vectors in the original coordinates with exact volume marginals. -/
theorem wang9000 (hd : 9000 ≤ d) (h : ExplicitInput d 14) (hn : d+1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid :=
  (K.explicit9000 hd h hn).uniform_realization

/-- Specialization to the upstream numerical Poincaré signature. -/
theorem explicit9000_of_kls14
    (h14 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (14 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hs : WhiteStein d) (hd : 9000 ≤ d) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  apply K.explicit9000 hd _ hn
  simpa only [NNReal.coe_ofNat] using
    explicitInput_of_kls (C := 14) (h14 (m := d) (by omega)) hs

/-- The explicit threshold 14000, including the critical count n = d+1. -/
theorem explicit14000 (hd : 14000 ≤ d) (h : ExplicitInput d 25) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.transport14000 hd (h.transport (by omega)) hn

/-- Sharpness refers to the uniform count over bodies, not to the dimension threshold. -/
theorem explicit14000_sharp (hd : 14000 ≤ d) (h : ExplicitInput d 25) (hn : 0 < n) :
    (∀ Q : Body d, Q.Balanced n Q.uniform) ↔ d+1 ≤ n :=
  ⟨universal_count_lower hn,fun hc Q => Q.explicit14000 hd h hc⟩

/-- Literal random vectors in the original coordinates with exact volume marginals. -/
theorem wang14000 (hd : 14000 ≤ d) (h : ExplicitInput d 25) (hn : d+1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid :=
  (K.explicit14000 hd h hn).uniform_realization

/-- Specialization to the upstream numerical Poincaré signature. -/
theorem explicit14000_of_kls25
    (h25 : ∀ {m : ℕ}, 1 ≤ m → ∀ {ν : Measure (KLS.Space m)},
      KLS.admissibleMeasure ν → (25 : ℝ≥0) ∈ KLS.poincareConstants ν)
    (hs : WhiteStein d) (hd : 14000 ≤ d) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  apply K.explicit14000 hd _ hn
  simpa only [NNReal.coe_ofNat] using
    explicitInput_of_kls (C := 25) (h25 (m := d) (by omega)) hs

end ConvexMix.Body

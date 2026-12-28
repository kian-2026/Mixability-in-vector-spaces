import VerifiedKLS25
import LowEndpoints
import PredictiveRows

/-! Fixed dimension 14000. Neither a gap estimate nor a transport
estimate is an argument of the resulting endpoints. -/

open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ} (K : Body d)

theorem theorem2_14000_verified (hd : 14000 ≤ d) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform :=
  K.transport14000 hd ((verified_volumeGap25 (by omega : 1 ≤ d)).transport (by omega)) hn

theorem theorem2_sharp14000 (hd : 14000 ≤ d) (hn : 0 < n) :
    (∀ Q : Body d, Q.Wang n) ↔ d+1 ≤ n :=
  sharp14000_gap hd (verified_volumeGap25 (by omega)) hn

theorem wang14000_verified (hd : 14000 ≤ d) (hn : d+1 ≤ n) : K.Wang n :=
  K.wang_iff_balanced.mpr (K.theorem2_14000_verified hd hn)

/-- Pointwise equality in the original coordinates, on one probability space. -/
theorem realization14000 (hd : 14000 ≤ d) (hn : d+1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K.K) ∧
        P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
      ∀ ω, (∑ i, X i ω) = (n : ℝ) • K.centroid :=
  (K.theorem2_14000_verified hd hn).uniform_realization

theorem lemma7_14000 (hd : 14000 ≤ d) (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1)
    {f : K.K → ℝ} (hf : K.NormalizedPrice n f) :
    (∫ x, max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ∂K.uniform) < 1/20000 :=
  K.lemma7_gap (Or.inr ⟨hd,rfl⟩) (verified_volumeGap25 (by omega)) hn hn' hf

theorem proposition2_14000 (hd : 14000 ≤ d) :
    K.FourRowEstimates 25 14000 0.24 992.7 1.8654 := by
  obtain ⟨L,hi,hp⟩ := verified_volumeGap25 (by omega : 1 ≤ d) K
  exact K.four_rows_transport L (by omega) hi (by norm_num) hp
    (K.volume_transport L (by omega) hi) (by norm_num) (by norm_num)

theorem partners14000 (hd : 14000 ≤ d) :
    K.UntiltedEstimates 25 14000 0.24 992.7 1.8654 :=
  K.untilted_rows_transport (by omega) (by norm_num)
    (fun Q _ => (verified_volumeGap25 (by omega : 1 ≤ d)).transport (by omega) Q)
    (by norm_num)

private theorem endpoints14000 :
    ∀ e ≥ 14000, ∀ Q : Body e, Q.Balanced (e+1) Q.uniform :=
  fun _ he Q => Q.theorem2_14000_verified he le_rfl

theorem threshold14000 (hd : 14000 ≤ d) : mixabilityThreshold d = d+1 :=
  threshold_eq_of_endpoints endpoints14000 hd

theorem allDimensions14000 (hn : max (d+1) (14000+1) ≤ n) : K.Wang n :=
  K.wang_iff_balanced.mpr (lower_dimensional_counts endpoints14000 hn K)

theorem finiteReduction14000 :
    (∀ d ≥ 2, d < 14000 → ∀ Q : Body d, Q.Wang (d+1)) ↔
    (∀ d ≥ 1, ∀ Q : Body d, ∀ n ≥ d+1, Q.Wang n) := by
  simp only [wang_iff_balanced]
  exact finite_endpoint_reduction endpoints14000


variable {m : ℕ} {Q : ℝ} (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem poincare25_variance (hd : 1 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : LocallyLipschitz f) :
    (∫ x, (f (K.white L x) - (∫ y, f (K.white L y) ∂K.uniform))^2 ∂K.uniform) ≤
      25 * ∫ x, ‖fderiv ℝ f (K.white L x)‖^2 ∂K.uniform := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  exact (K.verified_gap25 hd L hi).variance
    (L.continuous.comp (continuous_subtype_val.sub continuous_const)) f hf

/-- The tilted case of Proposition 2 with its numerical schedule discharged. -/
theorem tilted14000 (hd : 14000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hn : d+1 ≤ n) {σ : Measure K.K} [IsProbabilityMeasure σ]
    {π : Measure (K.K × K.K)} [IsProbabilityMeasure π] (hμ : π.fst = K.uniform)
    (hσ : π.snd = σ) (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ 25*Q)
    (hQ : 0 ≤ Q) :
    Nonempty (K.PredictiveRows L σ n ⌊0.24*(n:ℝ)/4⌋₊ 14000
      (0.35+25*Q*0.24/4) 992.7 1.8654 n) := by
  obtain ⟨s⟩ := Schedule.plan14000 n (by omega)
  exact K.proposition2_tilted_rows L (by omega) hi (by norm_num)
    (K.verified_gap25 (by omega) L hi) hn (by norm_num) hd (by norm_num) (by norm_num)
    (by norm_num) s hμ hσ hz hc hQ

theorem untilted14000 (hd : 14000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hn : d+1 ≤ n) (hm : 0.995*(n:ℝ) ≤ m) :
    Nonempty (K.PredictiveRows L K.uniform m 0 14000 0.35 992.7 1.8654 n) := by
  obtain ⟨s⟩ := Schedule.plan14000 n (by omega)
  exact K.proposition2_untilted_rows L (by omega) hi (by norm_num)
    (K.verified_gap25 (by omega) L hi) hn (by norm_num) hd (by norm_num) (by norm_num) s hm

theorem partners_law14000 (hd : 14000 ≤ d) (hn : d+1 ≤ n) (hm : 0.995*(n:ℝ) ≤ m) :
    ∃ q : Measure (Row K.coords m), IsProbabilityMeasure q ∧
    ∀ S, MeasurableSet S → ∑ i, q.real (ev i ⁻¹' S) ≤ (m:ℝ)*1.08*K.uniform.real S := by
  obtain ⟨A,hi,hp⟩ := verified_volumeGap25 (by omega : 1 ≤ d) K
  obtain ⟨s⟩ := Schedule.plan14000 n (by omega)
  exact K.proposition2_partners A (by omega) hi (by norm_num) hp hn (by norm_num)
    hd (by norm_num) (by norm_num) (by norm_num) s Schedule.partner14000 hm

end ConvexMix.Body

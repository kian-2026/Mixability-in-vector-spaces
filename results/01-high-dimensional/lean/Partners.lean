import Anchor
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
  [BorelSpace X] {d m : ℕ} {c : Fin d → X → ℝ}

/-- Average the tail positions and rescale the entire law. This proves the
replacement assertion, with no measurability choice for the point laws. -/
theorem partners_of_anchors [CompactSpace (Row c (m+1))]
    {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ}
    {H : X → ℝ} (hH : Integrable H μ) (h2 : Integrable (fun x => H x ^ 2) μ)
    (hC : (∫ x, H x ^ 2 ∂μ) ≤ C) (hp : ∀ᵐ x ∂μ, 0 ≤ H x)
    (ha : ∀ᵐ x ∂μ, AnchorAt c m μ x (H x)) :
    Partners c (m+1) μ C := by
  refine ⟨H,hH,h2,hC,?_⟩
  intro β hβ ac hint
  obtain ⟨W,hW,mass,first,rest⟩ := aggregate_anchors (c := c) (μ := μ) (m := m)
    hint (ac hp) (ac ha)
  let R := (↑(m+1 : ℕ) : ENNReal) • W
  let γ := ∑ i : Fin m, W.map (ev i.succ)
  have hR : IsFiniteMeasure R :=
    ⟨lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by simp : (↑(m+1 : ℕ) : ENNReal) ≠ ⊤)
      (measure_ne_top W univ))⟩
  have eq (U) : R.real U = (↑(m+1 : ℕ) : ℝ)*W.real U := by
    simp only [R,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  refine ⟨R,γ,hR,?_,?_⟩
  · rw [eq]
    simp only [Measure.real_def, mass]
  intro s hs
  have hg : γ.real s = ∑ i : Fin m, W.real (ev i.succ ⁻¹' s) := by
    unfold γ
    rw [Measure.real_def, Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg ENNReal.toReal (Measure.map_apply (mev i.succ) hs)
  rw [hg]
  constructor
  · have h0 : W.real (ev 0 ⁻¹' s) = β.real s := by
      rw [Measure.real_def, ← Measure.map_apply (mev 0) hs, first, Measure.real_def]
    simp only [marg, eq, ← Finset.mul_sum, Fin.sum_univ_succ, h0]
    field_simp
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => rest i s hs)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The successful part of the block estimate suffices to obtain a common
dominated marginal on a cut. Only a one-sided bound is needed. -/
theorem common_on_success {ν : Measure X} [IsProbabilityMeasure ν]
    {a b δ : ℝ} (hm : 2 ≤ m) (hδ : 0 < δ) (hs : δ ≤ 1/4)
    (ha : a ≤ 1) (hb : 1 ≤ b) (hc : Centered c ν)
    (h : Candidate c m ν a b δ) :
    ∃ q : Measure X, IsProbabilityMeasure q ∧ Mix c m q ∧
    ∀ s, MeasurableSet s → q.real s ≤ 2*ν.real s := by
  have ht : Band ν (a/2) (2*b) ν := by
    intro s _
    have hn := measureReal_nonneg (μ := ν) (s := s)
    constructor <;> nlinarith
  obtain ⟨P, σ, β, hP, hσ, _, hmass, hp, he, hsuc⟩ := h ν inferInstance hc ht
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := mul_le_mul_of_nonneg_right
    (show 1 ≤ ((m:ℝ)-1)^2 by nlinarith) (measureReal_nonneg (μ := β) (s := univ))
  have hpos : 3/4 ≤ P.real univ := by nlinarith
  obtain ⟨q, hq, hmix, hav⟩ := rotate P (by omega) (by linarith : 0 < P.real univ) rfl
  refine ⟨q,hq,hmix,?_⟩
  intro U hU
  rw [hav U hU,hsuc U hU,div_le_iff₀ (by linarith : 0 < P.real univ)]
  have hn := measureReal_nonneg (μ := ν) (s := U)
  linarith [(abs_le.mp (he U hU)).2,measureReal_nonneg (μ := β) (s := U),
    mul_le_mul_of_nonneg_right hpos hn,mul_le_mul_of_nonneg_right hs hn]
end ConvexMix

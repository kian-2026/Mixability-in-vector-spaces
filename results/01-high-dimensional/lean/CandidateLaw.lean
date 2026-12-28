import Boundary
import Stein
import Price

/-!
# Proposition 1 and the high-dimensional theorem
State the candidate law with the full pre-selection marginals.
A random cyclic permutation gives the same law at every coordinate.
-/
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-- A logarithmic upper bound on the inverse isoperimetric constant.
We require only compact test sets of mass at most 1/2. -/
def BoundaryEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
    Geometry.Iso K.uniform (K.white L) →
      Shift.CompactGrowth K.uniform (K.white L) (c * Real.sqrt (Real.log d))

theorem BoundaryEstimate.functional (hi : BoundaryEstimate) : IsoperimetricEstimate := by
  obtain ⟨c,hc,h⟩ := hi
  refine ⟨c,hc,fun d hd K L hL => ?_⟩
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hcont : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hac := K.white_ac L (ν := K.uniform) (a := 1) (b := 1) (fun s _ => by simp)
  exact (h d hd K L hL).functional (by positivity) hcont hac

/-- On the entire sample space (including failures), make every coordinate
have the original average marginal while preserving the full failure probability. -/
theorem rotate_candidate {X : Type*} [MeasurableSpace X] {d n : ℕ}
    {c : Fin d → X → ℝ} (hc : Regular c) (hn : 0 < n)
    (L : Measure (Fin n → X)) [IsProbabilityMeasure L] :
    ∃ P : Measure (Fin n → X), IsProbabilityMeasure P ∧
      P (success c n)ᶜ = L (success c n)ᶜ ∧
      ∀ i : Fin n, P.map (fun z => z i) = avg L := by
  have : NeZero n := ⟨hn.ne'⟩
  let R (k : Fin n) (z : Fin n → X) := fun i => z (i+k)
  have hm (k) : Measurable (R k) :=
    Measurable.of_eval (fun i => measurable_pi_apply (i+k))
  let P := ENNReal.ofReal (1 / (n:ℝ)) • ∑ k : Fin n, L.map (R k)
  have hmarg (i : Fin n) : P.map (fun z => z i) = avg L := by
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    unfold P avg
    rw [Measure.smul_apply,Measure.smul_apply,Measure.finsetSum_apply,Measure.finsetSum_apply]
    have e (k : Fin n) : L.map (R k) ((fun z => z i) ⁻¹' s) =
        L.map (fun z => z (i+k)) s := by
      rw [Measure.map_apply (hm k) ((measurable_pi_apply i) hs),
        Measure.map_apply (measurable_pi_apply _) hs]
      rfl
    simp_rw [e]
    exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.addLeft i)
      (fun k => L.map (fun z => z k) s))
  have hp : IsProbabilityMeasure P := by
    constructor
    have h := congrArg (fun ν : Measure X => ν univ) (hmarg ⟨0,hn⟩)
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,preimage_univ] at h
    rw [h]
    apply (ENNReal.toReal_eq_one_iff _).mp
    exact (avg_mass L hn).trans probReal_univ
  refine ⟨P,hp,?_,hmarg⟩
  have he (k : Fin n) : R k ⁻¹' success c n = success c n := by
    ext z
    simp only [mem_preimage,success,mem_ofPred_eq,R]
    have hs (j) : ∑ i, c j (z (i+k)) = ∑ i, c j (z i) :=
      Equiv.sum_comp (Equiv.addRight k) (fun i => c j (z i))
    simp_rw [hs]
  have eq (k) : L.map (R k) (success c n)ᶜ = L (success c n)ᶜ := by
    rw [Measure.map_apply (hm k) (success_measurable hc).compl,preimage_compl,he k]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  unfold P
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    Measure.finsetSum_apply]
  simp only [eq]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

namespace Body
open ConvexMix.Group ConvexMix.Price

/-- Work 22, Lemma A, including its endpoint k = d. The randomization
allows the pre-selection estimate to hold separately at every position. -/
theorem candidate_law (hi : IsoperimetricEstimate) (hg : GaussianEstimate)
    {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ k : ℕ, d ≤ k → k ≤ 2*d+1 →
      ∀ ν : Measure K.K, IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∃ P : Measure (Fin k → K.K), IsProbabilityMeasure P ∧
        P.real (success K.coords k)ᶜ ≤ A / (d:ℝ)^6 ∧
        ∀ i : Fin k, Close K.uniform (A*(d:ℝ)^(-(1/8:ℝ))) (P.map (fun z => z i)) ν := by
  obtain ⟨H,hH,hx⟩ := analysis_of_estimates hi hg
  let C := jointBudget a b H
  have hC : 3 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 0 < C := by linarith
  have h₂ : 0 < pairFactor C := by linarith [le_pairFactor h₁]
  have h₃ : 0 < groupFactor (pairFactor C) := h₂.trans_le (le_groupFactor h₂)
  refine ⟨_,blockConstant_pos h₃,?_⟩
  apply eventually_atTop.1
  filter_upwards [sampling_from_parts ha hb hH hx joint_assembly, eventually_group_log,
    eventually_ge_atTop 2] with d h hlog hd
  intro K k hk hk' ν hν hcen hs
  have hs' : Band K.uniform (a/2) (2*b) ν := by
    intro s hmeas
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : a/2 ≤ a) measureReal_nonneg).trans
      (hs s hmeas).1, (hs s hmeas).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)⟩
  obtain ⟨L,hL,hl,hl'⟩ := blockEstimate_of_local hd hk h₁ hlog (h K k hk hk') ν hν hcen hs'
  obtain ⟨P,hP,he,he'⟩ := rotate_candidate K.reg (by omega : 0 < k) L
  exact ⟨P,hP,by rw [Measure.real_def,he]; exact hl,fun i => by rw [he' i]; exact hl'⟩


/-- Theorem 1 with the geometric and transport hypotheses exposed. -/
theorem prescribed_of_boundary_stein (hi : BoundaryEstimate) (hs : Stein.TransportBound)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  prescribed_threshold hi.functional (Stein.gaussianEstimate hs) ha ha' hb

theorem sharp_of_boundary_stein (hi : BoundaryEstimate) (hs : Stein.TransportBound) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, 0 < n →
      ((∀ K : Body d, K.Balanced n K.uniform) ↔ d+1 ≤ n) :=
  sharp_threshold hi.functional (Stein.gaussianEstimate hs)

/-- Strict price inequality and all equality prices on a full-measure representative. -/
theorem price_of_boundary_stein (hi : BoundaryEstimate) (hs : Stein.TransportBound)
    {a b c : ℝ} (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ f : K.K → ℝ, Integrable f K.uniform → Feasible K.uniform K.coords n f →
        c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) ∧
          ((∫ x, f x ∂ν) = 0 ↔ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) :=
  strict_price_threshold hi.functional (Stein.gaussianEstimate hs) hc hca ha hb
end Body
end ConvexMix

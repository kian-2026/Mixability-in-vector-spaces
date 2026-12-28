import UniformVolume
import Simplex

/-!
# Ambient vectors and the almost-sure sum in Wang's problem

The marginal law implies membership in the body almost surely. We modify
all vectors simultaneously on a single measurable null event. This turns
the almost-sure sum into a pointwise identity without changing any law.
-/

open MeasureTheory Filter Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ} (K : Body d)

/-- No separate support assumption on the random vectors is needed. -/
def Wang (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
    IsProbabilityMeasure P ∧
    (∀ i, Measurable (X i) ∧ P.map (X i) = (volume K.K)⁻¹ • volume.restrict K.K) ∧
    ∀ᵐ ω ∂P, (∑ i, X i ω) = (n : ℝ) • K.centroid

theorem wang_iff_balanced : K.Wang n ↔ K.Balanced n K.uniform := by
  classical
  constructor
  · rintro ⟨Ω,mΩ,P,X,hP,hX,hs⟩
    have hK := K.compact.measurableSet
    have hm : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ K.K := by
      rw [ae_all_iff]
      intro i
      apply (ae_map_iff (hX i).1.aemeasurable hK).mp
      rw [(hX i).2,← K.uniform_map_val]
      apply (ae_map_iff measurable_subtype_coe.aemeasurable hK).mpr
      exact Eventually.of_forall Subtype.property
    let G : Set Ω := {ω | ∀ i, X i ω ∈ K.K} ∩
      {ω | (∑ i, X i ω) = (n : ℝ) • K.centroid}
    have hG : MeasurableSet G := by
      apply MeasurableSet.inter
      · rw [ofPred_forall]
        exact MeasurableSet.iInter (fun i => (hX i).1 hK)
      · exact measurableSet_eq_fun
          (Finset.measurable_fun_sum _ (fun i _ => (hX i).1)) measurable_const
    have hg : ∀ᵐ ω ∂P, ω ∈ G := hm.and hs
    obtain ⟨w,hw⟩ := hg.exists
    let r : Ω → Ω := fun ω => if ω ∈ G then ω else w
    have hr : Measurable r := Measurable.ite hG measurable_id measurable_const
    have hrG (ω : Ω) : r ω ∈ G := by
      unfold r
      split
      · assumption
      · exact hw
    let Y (i : Fin n) (ω : Ω) : K.K := ⟨X i (r ω),(hrG ω).1 i⟩
    refine ⟨Ω,mΩ,P,Y,hP,?_,fun ω => (hrG ω).2⟩
    intro i
    have hy : Measurable (Y i) := ((hX i).1.comp hr).subtype_mk
    refine ⟨hy,(MeasurableEmbedding.subtype_coe hK).map_injective ?_⟩
    rw [Measure.map_map measurable_subtype_coe hy,K.uniform_map_val,← (hX i).2]
    apply Measure.map_congr
    filter_upwards [hg] with ω hω
    exact congrArg (X i) (show r ω = ω by simp [r,hω])
  · intro h
    obtain ⟨Ω,mΩ,P,X,hP,hX,hs⟩ := h.uniform_realization
    exact ⟨Ω,mΩ,P,X,hP,fun i => ⟨(hX i).1,(hX i).2.2⟩,Eventually.of_forall hs⟩

theorem wang_lower (hn : 0 < n) (h : ∀ Q : Body d, Q.Wang n) : d+1 ≤ n :=
  universal_count_lower hn (fun Q => Q.wang_iff_balanced.mp (h Q))

theorem wang_sharp_of_sufficiency (hn : 0 < n)
    (h : d+1 ≤ n → ∀ Q : Body d, Q.Balanced n Q.uniform) :
    (∀ Q : Body d, Q.Wang n) ↔ d+1 ≤ n :=
  ⟨wang_lower hn,fun hc Q => Q.wang_iff_balanced.mpr (h hc Q)⟩

end ConvexMix.Body

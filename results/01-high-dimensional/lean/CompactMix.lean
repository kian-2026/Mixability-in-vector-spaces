import Bodies
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Maps.Proper.Basic
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/- A compactness argument for mixing without choosing a measurable family.
Only the *bounds* on the probabilities of open events must be integrable. -/

variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [BorelSpace Ω]

def feasible {I : Type*} (U : I → Set Ω) (y : I → ℝ) : Prop :=
  ∃ P : ProbabilityMeasure Ω, ∀ i, (P : Measure Ω).real (U i) ≤ y i

private theorem closed_constraint {Z : Type*} [TopologicalSpace Z] (f : Z → ℝ)
    (g : Z → ProbabilityMeasure Ω) (hf : Continuous f) (hg : Continuous g)
    {U : Set Ω} (hu : IsOpen U) :
    IsClosed {z | (g z : Measure Ω).real U ≤ f z} := by
  rw [isClosed_iff_forall_filter]
  intro z F hn hs ht
  have h : ∀ᶠ w in F, (g w : Measure Ω).real U ≤ f w := le_principal_iff.mp hs
  have hft := (hf.tendsto z).mono_left ht
  have hgt := (hg.tendsto z).mono_left ht
  have h0 : 0 ≤ f z := ge_of_tendsto hft (h.mono fun _ hw => measureReal_nonneg.trans hw)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0).mp
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hgt hu).trans
  have he := (ENNReal.continuous_ofReal.tendsto _).comp hft
  rw [← he.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h] with w hw
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (measureReal_nonneg.trans hw)).mpr hw

private theorem closed_feasible [CompactSpace Ω] {I : Type*} {U : I → Set Ω}
    (hu : ∀ i, IsOpen (U i)) : IsClosed {y | feasible U y} := by
  let S : Set ((I → ℝ) × ProbabilityMeasure Ω) :=
    {p | ∀ i, (p.2 : Measure Ω).real (U i) ≤ p.1 i}
  have eq : {y | feasible U y} = Prod.fst '' S := by
    ext y
    constructor
    · rintro ⟨P,hP⟩
      exact ⟨(y,P), hP, rfl⟩
    · rintro ⟨⟨x,P⟩,hP,rfl⟩
      exact ⟨P,hP⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  unfold S
  rw [ofPred_forall]
  exact isClosed_iInter fun i => closed_constraint (fun p : (I → ℝ) × ProbabilityMeasure Ω => p.1 i) Prod.snd
    ((continuous_apply i).comp continuous_fst) continuous_snd (hu i)

omit [MetricSpace Ω] [BorelSpace Ω] in
private theorem convex_feasible {I : Type*} (U : I → Set Ω) :
    Convex ℝ {y | feasible U y} := by
  rintro _ ⟨P,hP⟩ _ ⟨Q,hQ⟩ a b ha hb hab
  let A := ENNReal.ofReal a • (P : Measure Ω)
  let B := ENNReal.ofReal b • (Q : Measure Ω)
  have hi : IsProbabilityMeasure (A+B) := by
    constructor
    simp only [A,B,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨⟨A+B,hi⟩, fun i => ?_⟩
  change ((A+B) (U i)).toReal ≤ _
  rw [Measure.add_apply, ENNReal.toReal_add
    (by exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P : Measure Ω) _))
    (by exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q : Measure Ω) _))]
  simp only [A,B,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, Pi.add_apply,Pi.smul_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (hP i) ha) (mul_le_mul_of_nonneg_left (hQ i) hb)

theorem integrate_feasible [CompactSpace Ω] {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (U : I → Set Ω) (hu : ∀ i, IsOpen (U i))
    (f : X → I → ℝ) (hf : ∀ i, Integrable (fun x => f x i) μ)
    (h : ∀ᵐ x ∂μ, feasible U (f x)) :
    feasible U (fun i => ∫ x, f x i ∂μ) := by
  classical
  let T := fun i => {P : ProbabilityMeasure Ω | (P : Measure Ω).real (U i) ≤ ∫ x, f x i ∂μ}
  have ht (i) : IsClosed (T i) :=
    closed_constraint _ id continuous_const continuous_id (hu i)
  have hfin (s : Finset I) : (⋂ i ∈ s, T i).Nonempty := by
    let V : s → Set Ω := fun i => U i
    let g : X → s → ℝ := fun x i => f x i
    have hg : ∀ i : s, Integrable (fun x => g x i) μ := fun i => hf i
    have ha : ∀ᵐ x ∂μ, g x ∈ {y | feasible V y} := by
      filter_upwards [h] with x hx
      obtain ⟨P,hP⟩ := hx
      exact ⟨P,fun i => hP i⟩
    have hv := (convex_feasible V).integral_mem
      (closed_feasible (fun i => hu i)) ha (Integrable.of_eval hg)
    obtain ⟨P,hP⟩ := hv
    refine ⟨P, mem_iInter₂.mpr (fun i hi => ?_)⟩
    have e := hP ⟨i,hi⟩
    rw [eval_integral hg] at e
    exact e
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty ht hfin
  exact ⟨P,mem_iInter.mp hP⟩
end ConvexMix

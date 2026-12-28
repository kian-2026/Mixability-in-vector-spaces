import Price
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Failure of complete mixing produces a strictly separating continuous price

The proof uses a finite subfamily of marginal tests, chosen by compactness
of the probability measures on balanced rows. Separation in a finite product
of real lines and averaging over cyclic shifts then give one scalar price.
-/
open MeasureTheory Filter Set Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {Ω I : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] [Fintype I]

/-- The feasible finite system is exactly the joint range of expectation. -/
theorem separate_tests (F : Ω → I → ℝ) (hF : ∀ i, Continuous fun z => F z i) (t : I → ℝ)
    (hn : ¬ ∃ P : ProbabilityMeasure Ω, ∀ i, (∫ z, F z i ∂(P : Measure Ω)) = t i) :
    ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ z : Ω, L t < L (F z) := by
  let V : ProbabilityMeasure Ω → I → ℝ := fun P i => ∫ z, F z i ∂(P : Measure Ω)
  have hv : Continuous V := continuous_pi fun i =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨fun z => F z i,hF i⟩)
  have hconv : Convex ℝ (range V) := by
    rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ a b ha hb hab
    let A := ENNReal.ofReal a • (P : Measure Ω)
    let B := ENNReal.ofReal b • (Q : Measure Ω)
    have hp : IsProbabilityMeasure (A+B) := by
      constructor
      simp only [A,B,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨⟨A+B,hp⟩,?_⟩
    funext i
    have hi (P : ProbabilityMeasure Ω) : Integrable (fun z => F z i) (P : Measure Ω) :=
      (hF i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ z, F z i ∂(A+B) = a • V P i + b • V Q i
    rw [integral_add_measure ((hi P).smul_measure ENNReal.ofReal_ne_top)
      ((hi Q).smul_measure ENNReal.ofReal_ne_top)]
    simp only [V,integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  have ht : t ∉ range V := by
    rintro ⟨P,hP⟩
    exact hn ⟨P,congrFun hP⟩
  obtain ⟨L,u,hu,hs⟩ := geometric_hahn_banach_point_closed hconv (isCompact_range hv).isClosed ht
  refine ⟨L,fun z => hu.trans (hs _ ?_)⟩
  refine ⟨⟨Measure.dirac z,inferInstance⟩,?_⟩
  funext i
  exact integral_dirac (fun y => F y i) z

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {K : Body d} {ν : Measure K.K}

/-- A finite list of incompatible single-position tests exists whenever
the required common law has no coupling on the balanced rows. -/
theorem finite_obstruction [IsProbabilityMeasure ν] (h : ¬ Mix K.coords n ν) :
    ∃ S : Finset (Fin n × BoundedContinuousFunction K.K ℝ),
      ¬ ∃ P : ProbabilityMeasure (Row K.coords n),
        ∀ i : S, (∫ z, i.val.2 (ev i.val.1 z) ∂(P : Measure (Row K.coords n))) =
          ∫ x, i.val.2 x ∂ν := by
  classical
  have : CompactSpace (Row K.coords n) := K.rowsCompact n
  let I := Fin n × BoundedContinuousFunction K.K ℝ
  let T := fun i : I => {P : ProbabilityMeasure (Row K.coords n) |
    (∫ z, i.2 (ev i.1 z) ∂(P : Measure (Row K.coords n))) = ∫ x, i.2 x ∂ν}
  have hc (i) : IsClosed (T i) := by
    have he : Continuous (ev (c := K.coords) i.1) :=
      (continuous_apply i.1).comp continuous_subtype_val
    exact isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨_,i.2.continuous.comp he⟩)) continuous_const
  by_contra! hn
  apply h
  have ht (S : Finset I) : (⋂ i ∈ S, T i).Nonempty := by
    obtain ⟨P,hP⟩ := hn S
    exact ⟨P,mem_iInter₂.mpr (fun i hi => hP ⟨i,hi⟩)⟩
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty hc ht
  refine ⟨(P : Measure (Row K.coords n)), P.property, fun i => ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (mev i).aemeasurable f.continuous.aestronglyMeasurable]
  exact mem_iInter.mp hP (i,f)

/-- Failure of mixing yields a continuous, centered price with strictly
positive total on *every* balanced row. -/
theorem separating_price [IsProbabilityMeasure ν] (hn : 0 < n) (h : ¬ Mix K.coords n ν) :
    ∃ f : K.K → ℝ, Continuous f ∧ (∫ x, f x ∂ν) = 0 ∧
      ∀ r : Row K.coords n, 0 < ∑ i, f (ev i r) := by
  classical
  have : CompactSpace (Row K.coords n) := K.rowsCompact n
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S,hS⟩ := finite_obstruction h
  let g : K.K → S → ℝ := fun x i => i.val.2 x
  let F : Row K.coords n → S → ℝ := fun z i => g (ev i.val.1 z) i
  let t : S → ℝ := fun i => ∫ x, g x i ∂ν
  have hF (i : S) : Continuous fun z => F z i :=
    i.val.2.continuous.comp ((continuous_apply i.val.1).comp continuous_subtype_val)
  obtain ⟨L,hL⟩ := separate_tests F hF t hS
  have hcont : Continuous g := continuous_pi fun i => i.val.2.continuous
  have hgi (i : S) : Integrable (fun x => g x i) ν := i.val.2.integrable ν
  have htg : ∫ x, g x ∂ν = t := funext (eval_integral hgi)
  refine ⟨fun x => L (g x) - L t,(L.continuous.comp hcont).sub continuous_const,?_,?_⟩
  · have hi : Integrable g ν := Integrable.of_eval hgi
    rw [integral_sub (L.integrable_comp hi) (integrable_const _), L.integral_comp_comm hi,htg]
    simp
  · intro r
    let R : Fin n → Row K.coords n := fun j =>
      ⟨fun i => ev (i+j) r,fun k =>
        (Equiv.sum_comp (Equiv.addRight j) (fun i => K.coords k (ev i r))).trans (r.property k)⟩
    have hs : ∑ j, F (R j) = ∑ i, g (ev i r) := by
      ext a
      rw [Finset.sum_apply, Finset.sum_apply]
      exact Equiv.sum_comp (Equiv.addLeft a.val.1) (fun i => g (ev i r) a)
    rw [Finset.sum_sub_distrib, ← map_sum, ← hs, map_sum]
    exact sub_pos.mpr (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => hL (R i)))

end ConvexMix.Body

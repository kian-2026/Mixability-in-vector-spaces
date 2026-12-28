import KantorovichInterface
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Static quadratic duality, finite tests

The achievable finite moment vectors and upper bounds on expected cost
form a closed convex epigraph. Strict separation gives a nonzero cost
multiplier. Its positivity follows from the feasibility of the marginal
constraints and the unrestricted upward direction of the epigraph.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Kantorovich

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {I : Type*} [Fintype I]

omit [T2Space Ω] in
theorem weak_continuous {h : Ω → ℝ} (hh : Continuous h) :
    Continuous (fun P : ProbabilityMeasure Ω => ∫ z, h z ∂(P : Measure Ω)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨h,hh⟩)

omit [T2Space Ω] in
theorem blend (P Q : ProbabilityMeasure Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) :
    ∃ R : ProbabilityMeasure Ω, ∀ f : Ω → ℝ, Continuous f →
      (∫ z, f z ∂(R : Measure Ω)) =
        a * (∫ z, f z ∂(P : Measure Ω)) + b * (∫ z, f z ∂(Q : Measure Ω)) := by
  let A := ENNReal.ofReal a • (P : Measure Ω)
  let B := ENNReal.ofReal b • (Q : Measure Ω)
  have hp : IsProbabilityMeasure (A+B) := by
    constructor
    simp only [A,B,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨⟨A+B,hp⟩,fun f hf => ?_⟩
  have hi (P : ProbabilityMeasure Ω) : Integrable f (P : Measure Ω) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ z, f z ∂(A+B) = _
  rw [integral_add_measure ((hi P).smul_measure ENNReal.ofReal_ne_top)
    ((hi Q).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul]

omit [Fintype I] in
def epi (F : Ω → I → ℝ) (c : Ω → ℝ) : Set ((I → ℝ) × ℝ) :=
  {v | ∃ P : ProbabilityMeasure Ω,
    (∀ i, (∫ z, F z i ∂(P : Measure Ω)) = v.1 i) ∧ (∫ z, c z ∂(P : Measure Ω)) ≤ v.2}

omit [Fintype I] in
theorem epi_closed {F : Ω → I → ℝ} (hf : ∀ i, Continuous fun z => F z i)
    {c : Ω → ℝ} (hc : Continuous c) : IsClosed (epi F c) := by
  let T := fun p : ((I → ℝ) × ℝ) × ProbabilityMeasure Ω =>
    (∀ i, (∫ z, F z i ∂(p.2 : Measure Ω)) = p.1.1 i) ∧
      (∫ z, c z ∂(p.2 : Measure Ω)) ≤ p.1.2
  have h : epi F c = Prod.fst '' {p | T p} := by
    ext v
    constructor
    · rintro ⟨P,hP⟩
      exact ⟨(v,P),hP,rfl⟩
    · rintro ⟨⟨v,P⟩,hP,rfl⟩
      exact ⟨P,hP⟩
  rw [h]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [ofPred_and,ofPred_forall]
  refine (isClosed_iInter fun i => ?_).inter ?_
  · exact isClosed_eq ((weak_continuous (hf i)).comp continuous_snd)
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
  · exact isClosed_le ((weak_continuous hc).comp continuous_snd)
      (continuous_snd.comp continuous_fst)

omit [Fintype I] [T2Space Ω] in
theorem epi_convex {F : Ω → I → ℝ} (hf : ∀ i, Continuous fun z => F z i)
    {c : Ω → ℝ} (hc : Continuous c) : Convex ℝ (epi F c) := by
  rintro x ⟨P,hP,hPc⟩ y ⟨Q,hQ,hQc⟩ a b ha hb hab
  obtain ⟨R,hR⟩ := blend P Q ha hb hab
  refine ⟨R,fun i => ?_,?_⟩
  · rw [hR _ (hf i),hP i,hQ i]
    rfl
  · rw [hR _ hc]
    exact add_le_add (mul_le_mul_of_nonneg_left hPc ha) (mul_le_mul_of_nonneg_left hQc hb)

/-- If a cost-constrained finite system fails, the same separating
functional works on every Dirac mass and at any larger cost. -/
theorem separate {F : Ω → I → ℝ} (hf : ∀ i, Continuous fun z => F z i)
    {c : Ω → ℝ} (hc : Continuous c) {v : I → ℝ} {A : ℝ} (h : (v,A) ∉ epi F c) :
    ∃ (L : (I → ℝ) →L[ℝ] ℝ) (a r : ℝ), L v + a*A < r ∧
      ∀ z : Ω, ∀ b ≥ c z, r < L (F z) + a*b := by
  obtain ⟨H,r,hr,he⟩ := geometric_hahn_banach_point_closed
    (epi_convex hf hc) (epi_closed hf hc) h
  let L := H.comp (ContinuousLinearMap.inl ℝ (I → ℝ) ℝ)
  let a := H (0,1)
  have hh (w : I → ℝ) (b : ℝ) : H (w,b) = L w + a*b := by
    rw [show (w,b) = (w,(0:ℝ)) + b • ((0:I → ℝ),(1:ℝ)) by ext <;> simp,
      map_add,map_smul,smul_eq_mul,mul_comm b]
    rfl
  refine ⟨L,a,r,by rw [← hh]; exact hr,?_⟩
  intro z b hb
  rw [← hh]
  apply he
  refine ⟨⟨Measure.dirac z,inferInstance⟩,fun i => integral_dirac _ _,?_⟩
  exact (integral_dirac c z).le.trans hb

end ConvexMix.Kantorovich

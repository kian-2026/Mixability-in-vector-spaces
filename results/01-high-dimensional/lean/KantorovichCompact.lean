import KantorovichFinite

/-!
# Simultaneous cost bounds on a compact space

Impose all continuous marginal identities, together with all cost
inequalities, on a compact space of probability measures. For a finite
subfamily the pointwise maximum is a continuous cost and has a maximizing
index at every point. Thus no monotonicity assumption is needed.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Kantorovich

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]

theorem simultaneous {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℝ} {c : ℕ → Z × Z → ℝ} (hc : ∀ n, Continuous (c n))
    (hdual : ∀ f g : Z → ℝ, Continuous f → Continuous g →
      (∀ x y, ∃ n, f y - g x ≤ c n (x,y)) → (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A) :
    ∃ P : ProbabilityMeasure (Z × Z), ∀ (f g : C(Z,ℝ)) (n : ℕ),
      (∫ z, f z.1 + g z.2 ∂(P : Measure (Z × Z))) = (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ∧
      (∫ z, c n z ∂(P : Measure (Z × Z))) ≤ A := by
  classical
  let I := C(Z,ℝ) × C(Z,ℝ) × ℕ
  let T := fun i : I => {P : ProbabilityMeasure (Z × Z) |
    (∫ z, i.1 z.1 + i.2.1 z.2 ∂(P : Measure (Z × Z))) =
      (∫ x, i.1 x ∂μ) + (∫ y, i.2.1 y ∂ν) ∧
    (∫ z, c i.2.2 z ∂(P : Measure (Z × Z))) ≤ A}
  have hclosed (i) : IsClosed (T i) := by
    unfold T
    rw [ofPred_and]
    exact (isClosed_eq (weak_continuous ((i.1.continuous.comp continuous_fst).add
      (i.2.1.continuous.comp continuous_snd))) continuous_const).inter
      (isClosed_le (weak_continuous (hc _)) continuous_const)
  have hfinite (S : Finset I) : (⋂ i ∈ S, T i).Nonempty := by
    let N := insert 0 (S.image fun i => i.2.2)
    have hN : N.Nonempty := Finset.insert_nonempty _ _
    let C := N.sup' hN c
    have hC : Continuous C := Continuous.finset_sup' hN (fun i _ => hc i)
    have hmax (z : Z × Z) : ∃ n, C z = c n z := by
      unfold C
      rw [Finset.sup'_apply]
      obtain ⟨n,_,hn⟩ := Finset.exists_mem_eq_sup' hN (fun i => c i z)
      exact ⟨n,hn⟩
    have hdual' : ∀ f g : Z → ℝ, Continuous f → Continuous g →
        (∀ x y, f y - g x ≤ C (x,y)) → (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A := by
      intro f g hf hg h
      apply hdual f g hf hg
      intro x y
      obtain ⟨n,he⟩ := hmax (x,y)
      exact ⟨n,(h x y).trans_eq he⟩
    let F : Z → S → ℝ := fun x i => i.val.1 x
    let G : Z → S → ℝ := fun y i => i.val.2.1 y
    obtain ⟨P,hP,hPC⟩ := finite_solution F G (fun i => i.val.1.continuous)
      (fun i => i.val.2.1.continuous) C hC hdual'
    refine ⟨P,mem_iInter₂.mpr (fun i hi => ⟨hP ⟨i,hi⟩,?_⟩)⟩
    refine le_trans ?_ hPC
    have hn : i.2.2 ∈ N := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact integral_mono ((hc i.2.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hC.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Finset.le_sup' c hn)
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨P,fun f g n => mem_iInter.mp hP (f,g,n)⟩

/-- Compact, simultaneous, two-potential Kantorovich upper bound. -/
theorem compact_dual (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z] :
    CompactDual Z := by
  intro μ ν hμ hν A c hc _ hdual
  obtain ⟨P,hP⟩ := simultaneous hc hdual
  refine ⟨P,P.property,?_,?_,fun n => (hP 0 0 n).2⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [Measure.fst,integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using (hP f.toContinuousMap 0 0).1
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [Measure.snd,integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using (hP 0 f.toContinuousMap 0).1

end ConvexMix.Kantorovich

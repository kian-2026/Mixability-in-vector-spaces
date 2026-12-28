import GaussianPair

/-! Glue a finite family of row laws to their shared input data. -/
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Shared

variable {W X Z : Type} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [MeasurableEq Z]
    {μ : Measure W} [IsProbabilityMeasure μ] {ν : Measure X} [IsProbabilityMeasure ν]

/-- Sample a local transcript conditionally on its input. Keep the base
law and the transcript law exactly, including their common statistic. -/
theorem attach {s : W → Z} {g : X → Z} (hs : Measurable s) (hg : Measurable g)
    (h : μ.map s = ν.map g) :
    ∃ Q : Measure (W × X), IsProbabilityMeasure Q ∧ Q.fst = μ ∧ Q.snd = ν ∧
      ∀ᵐ p ∂Q, s p.1 = g p.2 := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let π := ν.map (fun x => (g x,x))
  have hj : Measurable (fun x => (g x,x)) := hg.prodMk measurable_id
  have : IsProbabilityMeasure π := probability_map hj.aemeasurable
  have hπ : μ.map s = π.fst := by
    rw [h]
    exact (Measure.fst_map_prodMk hg measurable_id).symm
  let R := π.condKernel
  let Q := μ.compProd (R.comap s hs)
  let Y := fun p : W × X => (s p.1,p.2)
  have hy : Measurable Y := (hs.comp measurable_fst).prodMk measurable_snd
  have he : Q.map Y = π := by
    have hm : Q.map Y = (μ.map s).compProd R := by
      have : IsProbabilityMeasure (μ.map s) := probability_map hs.aemeasurable
      ext A hA
      rw [Measure.map_apply hy hA,Measure.compProd_apply (hy hA),Measure.compProd_apply hA,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hs]
      rfl
    rw [hm,hπ,Measure.disintegrate]
  refine ⟨Q,inferInstance,Measure.fst_compProd _ _,?_,?_⟩
  · have he' : π.snd = ν := by
      unfold π
      rw [Measure.snd,Measure.map_map measurable_snd hj]
      exact Measure.map_id
    rw [← he',← he,Measure.snd,Measure.snd,Measure.map_map measurable_snd hy]
    rfl
  · have ht : ∀ᵐ z ∂π, z.1 = g z.2 :=
      (ae_map_iff hj.aemeasurable (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd))).mpr
        (Eventually.of_forall fun _ => rfl)
    exact (show MeasurePreserving Y Q π from ⟨hy,he⟩).quasiMeasurePreserving.ae ht

variable {ι : Type} {A B : ι → Type}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, StandardBorelSpace (A i)] [∀ i, MeasurableEq (B i)]
    (ρ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (s : ∀ i, W → B i) (g : ∀ i, A i → B i)
    (hs : ∀ i, Measurable (s i)) (hg : ∀ i, Measurable (g i))
    (h : ∀ i, μ.map (s i) = (ρ i).map (g i))

include hs hg h in
theorem join_partial (S : Finset ι) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (r : Ω → W),
      IsProbabilityMeasure P ∧ MeasurePreserving r P μ ∧
        ∀ i ∈ S, ∃ z : Ω → A i, MeasurePreserving z P (ρ i) ∧
          ∀ᵐ w ∂P, s i (r w) = g i (z w) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨W,_,μ,id,inferInstance,MeasurePreserving.id μ,by simp⟩
  | insert i S _ ih =>
    obtain ⟨Ω,m,P,r,hp,hr,hS⟩ := ih
    have he : P.map (s i ∘ r) = (ρ i).map (g i) := by
      rw [← Measure.map_map (hs i) hr.measurable,hr.map_eq,h i]
    obtain ⟨Q,hq,hf,ht,ha⟩ := attach ((hs i).comp hr.measurable) (hg i) he
    have hpr : MeasurePreserving Prod.fst Q P := ⟨measurable_fst,hf⟩
    refine ⟨_,_,Q,r ∘ Prod.fst,hq,hr.comp hpr,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨Prod.snd,⟨measurable_snd,ht⟩,ha⟩
    · obtain ⟨z,hz,ha'⟩ := hS j hj
      exact ⟨z ∘ Prod.fst,hz.comp hpr,hpr.quasiMeasurePreserving.ae ha'⟩

include hs hg h in
theorem join [Fintype ι] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (r : Ω → W) (Z : ∀ i, Ω → A i),
      IsProbabilityMeasure P ∧ MeasurePreserving r P μ ∧
        (∀ i, MeasurePreserving (Z i) P (ρ i)) ∧
        ∀ᵐ w ∂P, ∀ i, s i (r w) = g i (Z i w) := by
  obtain ⟨Ω,m,P,r,hp,hr,hs'⟩ := join_partial ρ s g hs hg h Finset.univ
  choose Z hZ he using fun i => hs' i (Finset.mem_univ i)
  exact ⟨Ω,m,P,r,Z,hp,hr,hZ,ae_all_iff.mpr he⟩
end ConvexMix.Shared

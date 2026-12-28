import TransportPair
import LevelKernel
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → E} {D C : ℝ} {f : Ω' → Ω}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem pull_int {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Ω → Z}
    (hf : MeasurePreserving f Q P) (hg : AEStronglyMeasurable g P) :
    (∫ x, g (f x) ∂Q) = ∫ y, g y ∂P := by
  rw [← hf.map_eq] at hg ⊢
  rw [integral_map hf.measurable.aemeasurable hg]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E] in
theorem BoundedSample.pull (h : BoundedSample P X) (hf : MeasurePreserving f Q P) :
    BoundedSample Q (X ∘ f) := by
  obtain ⟨hm,M,hM⟩ := h
  rw [← hf.map_eq] at hM
  exact ⟨hm.comp hf.measurable,M,ae_of_ae_map hf.measurable.aemeasurable hM⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] in
theorem mom_pull (hf : MeasurePreserving f Q P) (hm : Measurable X) (k : ℕ) :
    mom Q (X ∘ f) k = mom P X k :=
  pull_int hf (hm.norm.pow_const k).aestronglyMeasurable

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem ShortRow.pull (h : ShortRow P X D C) (hf : MeasurePreserving f Q P) :
    ShortRow Q (X ∘ f) D C := by
  obtain ⟨n,V,rfl,hV,hi,hz,hl,h2,h64⟩ := h
  have hm (i) := (hV i).1
  refine ⟨n,(fun i => V i ∘ f),?_,fun i => (hV i).pull hf,?_,?_,hl,?_,?_⟩
  · ext; simp [Finset.sum_apply]
  · rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hf.measurable).aemeasurable)]
    change Q.map ((fun x i => V i x) ∘ f) = Measure.pi _
    rw [← Measure.map_map (Measurable.of_eval hm) hf.measurable,hf.map_eq,
      hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
    congr 1
    funext i
    rw [← Measure.map_map (hm i) hf.measurable,hf.map_eq]
  · intro i
    exact (pull_int hf (hm i).aestronglyMeasurable).trans (hz i)
  · intro i
    rw [mom_pull hf (hm i)]
    exact h2 i
  · intro i
    rw [mom_pull hf (hm i)]
    exact h64 i

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem LocalPair.pull (h : LocalPair P X D C) (hf : MeasurePreserving f Q P) :
    LocalPair Q (X ∘ f) D C := by
  rcases h with ⟨hb,hz,h2,h64⟩ | ⟨U,V,G,rfl,hu,hv,hi,hj,hk,hl⟩
  · exact Or.inl ⟨hb.pull hf,(pull_int hf hb.1.aestronglyMeasurable).trans hz,
      (mom_pull hf hb.1 2).trans_le h2,(mom_pull hf hb.1 64).trans_le h64⟩
  · exact Or.inr ⟨U ∘ f,V ∘ f,G ∘ f,rfl,hu.pull hf,hv.pull hf,
      hf.integrable_comp_of_integrable hi,hf.integrable_comp_of_integrable hj,
      (pull_int hf hi.1).trans_le hk,(pull_int hf hj.1).trans_le hl⟩


end ConvexMix.Group

namespace ConvexMix.Body
open ConvexMix.Group
variable {d : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
variable {a b H C : ℝ} {t : Measure K.K} [IsProbabilityMeasure t]

abbrev Leaf (h : ℕ) := E × (Fin h → K.K) × (Fin h → K.K)

def contribution {h : ℕ} (z : K.Leaf h) :=
  rowSum (K.white L) z.2.1 + rowSum (K.white L) z.2.2

/-- All short rows in a column are jointly independent, not just
independent within each short row. The two columns can depend on each other. -/
def Columns (t : Measure K.K) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → ℕ), (∀ i, 1 ≤ h i) →
    (∀ i, (h i:ℝ) ≤ 2*(d:ℝ)^(1/2:ℝ)) →
    ∃ P : Measure (∀ i, K.Leaf (h i)), IsProbabilityMeasure P ∧
      P.map (fun z i => (z i).2.1) =
        Measure.pi (fun i => Measure.pi (fun _ : Fin (h i) => t)) ∧
      P.map (fun z i => (z i).2.2) =
        Measure.pi (fun i => Measure.pi (fun _ : Fin (h i) => t)) ∧
      iIndepFun (fun i z => K.contribution L (z i)) P ∧
      ∀ i, LocalPair P (fun z => K.contribution L (z i)) d C

theorem make_columns (iso : Geometry.Iso K.uniform (K.white L))
    (ht : Band K.uniform a b t) (hc : Centered K.coords t)
    (hd : 1 ≤ d) (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hp : Poincare K.uniform (K.white L) (H * Real.log (2*(d:ℝ))))
    (hcfp : CFP d) (hC : pairBudget a b H ≤ C) : K.Columns L t C := by
  intro n h hlo hhi
  choose π hπ h1 h2 hpair using fun i => K.product_pair L iso ht hc hd
    (hlo i) (hhi i) ha hb hH hp hcfp hC
  let U (i : Fin n) : K.Leaf (h i) → (Fin (h i) → K.K) := fun z => z.2.1
  let V (i : Fin n) : K.Leaf (h i) → (Fin (h i) → K.K) := fun z => z.2.2
  have hu (i) : Measurable (U i) := measurable_snd.fst
  have hv (i) : Measurable (V i) := measurable_snd.snd
  have hf := (K.chart_bounded L t).1
  have hw (i) : Measurable (K.contribution L (h := h i)) :=
    ((rowSum_measurable hf).comp (hu i)).add ((rowSum_measurable hf).comp (hv i))
  refine ⟨Measure.pi π, inferInstance, ?_, ?_, ?_, fun i =>
    (hpair i).pull (measurePreserving_eval π i)⟩
  · exact (Measure.pi_map_pi (μ := π) (fun i => (hu i).aemeasurable)).trans
      (congrArg Measure.pi (funext h1))
  · exact (Measure.pi_map_pi (μ := π) (fun i => (hv i).aemeasurable)).trans
      (congrArg Measure.pi (funext h2))
  · exact iIndepFun_pi (fun i => (hw i).aemeasurable)
end ConvexMix.Body

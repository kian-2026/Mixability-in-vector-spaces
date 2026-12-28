import Port435
import PairMoments
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Coupling two genuine product rows to opposite reference vectors.
The disintegration works for any symmetric reference law. In the application
a transport bound supplies the coupling of a single sum with a Gaussian. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Pull a sampling kernel back along a statistic, then record the statistic. -/
private theorem pull_comp (μ : Measure X) [IsProbabilityMeasure μ]
    {s : X → Y} (hs : Measurable s) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    (μ.compProd (κ.comap s hs)).map (fun z => (s z.1,z.2)) =
      (μ.map s).compProd κ := by
  have : IsProbabilityMeasure (μ.map s) := ConvexMix.probability_map hs.aemeasurable
  have hm : Measurable (fun z : X × Z => (s z.1,z.2)) :=
    (hs.comp measurable_fst).prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hm hA,Measure.compProd_apply (hm hA),Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hs]
  rfl

/-- Lift a coupling of a statistic to a coupling of the underlying row.
Sampling the row first leaves its whole law unchanged. -/
theorem lift_statistic [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {s : X → Y} (hs : Measurable s)
    (π : Measure (Y × Y)) [IsProbabilityMeasure π] (hx : π.fst = μ.map s) :
    ∃ Q : Measure (Y × X), IsProbabilityMeasure Q ∧ Q.snd = μ ∧ Q.fst = π.snd ∧
      Q.map (fun z => (s z.2,z.1)) = π := by
  let R := μ.compProd (π.condKernel.comap s hs)
  have hm : R.map (fun z => (s z.1,z.2)) = π := by
    unfold R
    rw [pull_comp,← hx,Measure.disintegrate]
  have hq : R.map Prod.snd = π.snd := by
    conv_rhs => rw [← hm,Measure.snd,Measure.map_map measurable_snd
      (show Measurable (fun z : X × Y => (s z.1,z.2)) by fun_prop)]
    rfl
  refine ⟨R.map Prod.swap, ConvexMix.probability_map measurable_swap.aemeasurable,?_,?_,?_⟩
  · rw [Measure.snd,Measure.map_map measurable_snd measurable_swap]
    exact Measure.fst_compProd _ _
  · rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
    exact hq
  · rw [Measure.map_map (show Measurable (fun z : Y × X => (s z.2,z.1)) by fun_prop) measurable_swap]
    exact hm

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- Given G, draw the two rows independently from the conditional row
kernels at G and at −G. Both oriented pairs then have exactly the law Q. -/
theorem opposite_product [StandardBorelSpace X]
    (Q : Measure (E × X)) [IsProbabilityMeasure Q]
    (hsym : Q.fst.map Neg.neg = Q.fst) :
    ∃ P : Measure (E × X × X), IsProbabilityMeasure P ∧
      P.map (fun z => (z.1,z.2.1)) = Q ∧ P.map (fun z => (-z.1,z.2.2)) = Q := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure Q.snd
  let κ := Q.condKernel
  let η := κ.comap Neg.neg measurable_neg
  let P := Q.fst.compProd (κ.prod η)
  have h1 : P.map (fun z => (z.1,z.2.1)) = Q := by
    change P.map (Prod.map id Prod.fst) = Q
    unfold P
    rw [← Measure.compProd_map measurable_fst]
    rw [← Kernel.fst_eq,Kernel.fst_prod]
    exact Q.disintegrate Q.condKernel
  have h2 : P.map (Prod.map id Prod.snd) = Q.fst.compProd η := by
    unfold P
    rw [← Measure.compProd_map measurable_snd]
    rw [← Kernel.snd_eq,Kernel.snd_prod]
  refine ⟨P,inferInstance,h1,?_⟩
  have h := pull_comp Q.fst (s := Neg.neg) measurable_neg Q.condKernel
  rw [hsym,Q.disintegrate Q.condKernel] at h
  change (Q.fst.compProd η).map (fun z => (-z.1,z.2)) = Q at h
  rw [← h2,Measure.map_map (show Measurable (fun z : E × X => (-z.1,z.2)) by fun_prop)
    (measurable_id.prodMap measurable_snd)] at h
  exact h

omit [SecondCountableTopology E] in
/-- The input coupling is reproduced twice, and no component of either
row is replaced by a point outside the prescribed sample space. -/
theorem couple_statistic [StandardBorelSpace X] [StandardBorelSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] {s : X → E} (hs : Measurable s)
    (π : Measure (E × E)) [IsProbabilityMeasure π] (hx : π.fst = μ.map s)
    (hsym : π.snd.map Neg.neg = π.snd) :
    ∃ P : Measure (E × X × X), IsProbabilityMeasure P ∧
      P.map (fun z => z.2.1) = μ ∧ P.map (fun z => z.2.2) = μ ∧
      P.map (fun z => (s z.2.1,z.1)) = π ∧ P.map (fun z => (s z.2.2,-z.1)) = π := by
  obtain ⟨Q,hp,hq,hg,he⟩ := lift_statistic μ hs π hx
  obtain ⟨P,hP,h1,h2⟩ := opposite_product Q (by rwa [hg])
  have hm (u : E × X × X → E × X) (hu : Measurable u) (h : P.map u = Q) :
      P.map (fun z => (u z).2) = μ ∧ P.map (fun z => (s (u z).2,(u z).1)) = π := by
    have h₁ := hq
    have h₂ := he
    rw [← h,Measure.snd,Measure.map_map measurable_snd hu] at h₁
    rw [← h,Measure.map_map (show Measurable (fun z : E × X => (s z.2,z.1)) by fun_prop) hu]
      at h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨hu,hu'⟩ := hm _ (by fun_prop) h1
  obtain ⟨hv,hv'⟩ := hm _ (by fun_prop) h2
  exact ⟨P,hP,hu,hv,hu',hv'⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure X} [IsProbabilityMeasure ν]
    {F : X → E} {h : ℕ} {D K : ℝ}

def rowSum (F : X → E) (x : Fin h → X) := ∑ i, F (x i)

theorem rowSum_measurable (hF : Measurable F) : Measurable (rowSum (h := h) F) :=
  Finset.univ.measurable_fun_sum fun i _ => hF.comp (measurable_pi_apply i)

omit [IsProbabilityMeasure ν] in
/-- Transport an integral by an exactly specified marginal law. -/
private theorem int_law {f : Ω → X} {g : X → Z}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [SecondCountableTopology Z]
    (hf : Measurable f) (hlaw : P.map f = ν) (hg : Measurable g) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂ν := by
  rw [← hlaw,integral_map hf.aemeasurable hg.aestronglyMeasurable]

variable [InnerProductSpace ℝ E]

/-- Exact product marginals imply the required internal independence.
No independence of the two rows is invoked. -/
theorem row_short [IsProbabilityMeasure P] {R : Ω → Fin h → X}
    (hm : Measurable R) (hR : P.map R = Measure.pi (fun _ : Fin h => ν))
    (hf : BoundedSample ν F) (hz : (∫ x, F x ∂ν) = 0) (hl : (h:ℝ) ≤ 2*D^(1/2:ℝ))
    (h2 : mom ν F 2 ≤ K*D) (h64 : mom ν F 64 ≤ K*D^32) :
    ShortRow P (fun z => rowSum F (R z)) D K := by
  let Y : Fin h → Ω → X := fun i w => R w i
  have law (i : Fin h) : MeasurePreserving (Y i) P ν :=
    (measurePreserving_eval (fun _ : Fin h => ν) i).comp (show MeasurePreserving R P _ from
      ⟨hm,hR⟩)
  have hi : iIndepFun Y P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (law i).measurable.aemeasurable)).mpr
    simp_rw [fun i => (law i).map_eq]
    exact hR
  have hmom (i : Fin h) (k : ℕ) : mom P (F ∘ Y i) k = mom ν F k :=
    int_law (g := fun x => ‖F x‖^k) (law i).measurable (law i).map_eq (hf.1.norm.pow_const _)
  refine ⟨h,fun i => F ∘ Y i,?_,?_,hi.comp (fun _ => F) (fun _ => hf.1),?_,hl,?_,?_⟩
  · funext w
    rw [Finset.sum_apply]
    rfl
  · intro i
    obtain ⟨mf,M,hM⟩ := hf
    exact ⟨mf.comp (law i).measurable,M,(law i).quasiMeasurePreserving.ae hM⟩
  · intro i
    exact (int_law (law i).measurable (law i).map_eq hf.1).trans hz
  · intro i
    exact (hmom i 2).le.trans h2
  · intro i
    exact (hmom i 64).le.trans h64

omit [InnerProductSpace ℝ E] in
/-- Pull back the square error, including its integrability. -/
private theorem cost_law {π : Measure (E × E)} {W : Ω → E × E}
    (hm : Measurable W) (hl : P.map W = π)
    (hi : Integrable (fun z => ‖z.1-z.2‖^2) π) :
    Integrable (fun z => ‖(W z).1-(W z).2‖^2) P ∧
    (∫ z, ‖(W z).1-(W z).2‖^2 ∂P) = (∫ z, ‖z.1-z.2‖^2 ∂π) := by
  have hw : MeasurePreserving W P π := ⟨hm,hl⟩
  have hg : Measurable (fun z : E × E => ‖z.1-z.2‖^2) := by fun_prop
  exact ⟨(hw.integrable_comp hg.aestronglyMeasurable).mpr hi,int_law hm hl hg⟩

/-- On any probability space carrying the four prescribed marginals,
the combined row sum satisfies the hypothesis of the moment estimate. -/
theorem localPair_of_rows [IsProbabilityMeasure P]
    {R T : Ω → Fin h → X} {G : Ω → E} {π : Measure (E × E)}
    (hr : Measurable R) (ht : Measurable T) (hg : Measurable G)
    (hR : P.map R = Measure.pi (fun _ : Fin h => ν))
    (hT : P.map T = Measure.pi (fun _ : Fin h => ν))
    (hx : P.map (fun z => (rowSum F (R z),G z)) = π)
    (hy : P.map (fun z => (rowSum F (T z),-G z)) = π)
    (hf : BoundedSample ν F) (hz : (∫ x, F x ∂ν) = 0) (hl : (h:ℝ) ≤ 2*D^(1/2:ℝ))
    (h2 : mom ν F 2 ≤ K*D) (h64 : mom ν F 64 ≤ K*D^32)
    (hi : Integrable (fun z => ‖z.1-z.2‖^2) π)
    (hc : (∫ z, ‖z.1-z.2‖^2 ∂π) ≤ K*D*Real.log (2*D)) :
    LocalPair P (fun z => rowSum F (R z) + rowSum F (T z)) D K := by
  have hs := rowSum_measurable (h := h) hf.1
  obtain ⟨hi₁,he₁⟩ := cost_law (W := fun z => (rowSum F (R z),G z))
    ((hs.comp hr).prodMk hg) hx hi
  obtain ⟨hi₂,he₂⟩ := cost_law (W := fun z => (rowSum F (T z),-G z))
    ((hs.comp ht).prodMk hg.neg) hy hi
  simp only [sub_neg_eq_add] at hi₂ he₂
  exact Or.inr ⟨fun z => rowSum F (R z),fun z => rowSum F (T z),G,rfl,
    row_short hr hR hf hz hl h2 h64,row_short ht hT hf hz hl h2 h64,
    hi₁,hi₂,he₁.le.trans hc,he₂.le.trans hc⟩

/-- Given one transport coupling of the independent sum to a symmetric
reference, produce two actual rows of independent points. The oriented
sum/reference laws are retained for reuse in larger product experiments. -/
theorem gaussian_pair [StandardBorelSpace X] [StandardBorelSpace E]
    (hf : BoundedSample ν F) (hz : (∫ x, F x ∂ν) = 0) (hl : (h:ℝ) ≤ 2*D^(1/2:ℝ))
    (h2 : mom ν F 2 ≤ K*D) (h64 : mom ν F 64 ≤ K*D^32)
    (π : Measure (E × E)) [IsProbabilityMeasure π]
    (hx : π.fst = (Measure.pi (fun _ : Fin h => ν)).map (rowSum F))
    (hsym : π.snd.map Neg.neg = π.snd)
    (hi : Integrable (fun z => ‖z.1-z.2‖^2) π)
    (hc : (∫ z, ‖z.1-z.2‖^2 ∂π) ≤ K*D*Real.log (2*D)) :
    ∃ P : Measure (E × (Fin h → X) × (Fin h → X)), IsProbabilityMeasure P ∧
      P.map (fun z => z.2.1) = Measure.pi (fun _ : Fin h => ν) ∧
      P.map (fun z => z.2.2) = Measure.pi (fun _ : Fin h => ν) ∧
      P.map (fun z => (rowSum F z.2.1,z.1)) = π ∧
      P.map (fun z => (rowSum F z.2.2,-z.1)) = π ∧
      LocalPair P (fun z => rowSum F z.2.1 + rowSum F z.2.2) D K := by
  obtain ⟨P,hP,hR,hT,h₁,h₂⟩ := couple_statistic (Measure.pi (fun _ : Fin h => ν))
    (rowSum_measurable hf.1) π hx hsym
  exact ⟨P,hP,hR,hT,h₁,h₂,localPair_of_rows measurable_snd.fst measurable_snd.snd
    measurable_fst hR hT h₁ h₂ hf hz hl h2 h64 hi hc⟩

end ConvexMix.Group

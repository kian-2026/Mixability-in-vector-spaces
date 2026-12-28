import Port435
import LeafProduct
import Partition

/-! One full initial group. Its two columns have the required product
laws. An independent extra point is included exactly for odd group sizes. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Group
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure X} {Q : Measure Y} {t : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure t]
    {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Coordinates of a product-valued variable are independent and have
the intended (possibly coordinate-dependent) laws. -/
theorem coords_of_product (ν : ι → Measure Z) [∀ i, IsProbabilityMeasure (ν i)]
    {R : X → ι → Z} (h : MeasurePreserving R P (Measure.pi ν)) :
    (∀ i, MeasurePreserving (fun x => R x i) P (ν i)) ∧
    iIndepFun (fun i x => R x i) P := by
  have he (i : ι) : MeasurePreserving (fun x => R x i) P (ν i) :=
    (measurePreserving_eval ν i).comp h
  refine ⟨he,(iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).measurable.aemeasurable)).mpr ?_⟩
  simp_rw [fun i => (he i).map_eq]
  exact h.map_eq

/-- Combining unrelated families on the two factors of a product law. -/
theorem prod_families {U : ι → X → Z} {V : ι' → Y → Z}
    (hu : ∀ i, Measurable (U i)) (hv : ∀ i, Measurable (V i))
    (hi : iIndepFun U P) (hj : iIndepFun V Q) :
    iIndepFun (Sum.elim (fun i w => U i w.1) (fun j w => V j w.2)) (P.prod Q) := by
  let ν : ι ⊕ ι' → Measure Z := Sum.elim (fun i => P.map (U i)) (fun j => Q.map (V j))
  have hν : ∀ i, IsProbabilityMeasure (ν i) := by
    rintro (i | j)
    · exact ConvexMix.probability_map (hu i).aemeasurable
    · exact ConvexMix.probability_map (hv j).aemeasurable
  have hm : MeasurePreserving (fun x i => U i x) P (Measure.pi fun i => ν (.inl i)) :=
    ⟨Measurable.of_eval hu,hi.map_fun_eq_pi_map (fun i => (hu i).aemeasurable)⟩
  have hn : MeasurePreserving (fun x j => V j x) Q (Measure.pi fun j => ν (.inr j)) :=
    ⟨Measurable.of_eval hv,hj.map_fun_eq_pi_map (fun j => (hv j).aemeasurable)⟩
  have h := (measurePreserving_sumPiEquivProdPi_symm ν).comp (hm.prod hn)
  have he := (coords_of_product ν h).2
  refine he.congr ?_
  rintro (i | j) <;> exact EventuallyEq.rfl

/-- Flatten nested product measures using the disjoint union of the row
indices, then reindex by the actual positions of the column. -/
theorem flatten_column {k : ℕ} {len : ι → ℕ}
    (e : Fin k ≃ (Σ i : ι, Fin (len i)))
    {R : X → ∀ i : ι, Fin (len i) → Z}
    (h : MeasurePreserving R P
      (Measure.pi fun i => Measure.pi (fun _ : Fin (len i) => t))) :
    (∀ i, Measurable (fun x => R x (e i).1 (e i).2) ∧
      P.map (fun x => R x (e i).1 (e i).2) = t) ∧
    iIndepFun (fun i x => R x (e i).1 (e i).2) P := by
  let I := Σ i : ι, Fin (len i)
  let A : X → I → Z := fun x j => R x j.1 j.2
  have hm : Measurable A := Measurable.of_eval (fun j =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp h.measurable))
  have ha : MeasurePreserving A P (Measure.pi fun _ : I => t) := by
    refine ⟨hm, (Measure.pi_eq ?_).symm⟩
    intro s hs
    let B := fun i => univ.pi (fun j : Fin (len i) => s ⟨i,j⟩)
    have hB : ∀ i, MeasurableSet (B i) :=
      fun i => MeasurableSet.univ_pi fun j => hs ⟨i,j⟩
    have he : A ⁻¹' (univ.pi s) = R ⁻¹' (univ.pi B) := by
      ext x
      simp only [mem_preimage,mem_univ_pi,B,A]
      exact ⟨fun h i j => h ⟨i,j⟩,fun h j => h j.1 j.2⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,
      ← Measure.map_apply h.measurable (MeasurableSet.univ_pi hB),h.map_eq,
      Measure.pi_pi,Fintype.prod_sigma]
    exact Finset.prod_congr rfl (fun i _ => Measure.pi_pi _ _)
  obtain ⟨hl,hi⟩ := coords_of_product (fun _ : I => t) ha
  exact ⟨fun i => ⟨(hl (e i)).measurable,(hl (e i)).map_eq⟩,hi.precomp e.injective⟩

end ConvexMix.Group

namespace ConvexMix.Body
open ConvexMix.Group
variable {d n : ℕ} (K : Body d)
local notation "E" => (EuclideanSpace ℝ (Fin d))
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {t : Measure K.K} [IsProbabilityMeasure t] {C : ℝ}

/-- Joint experiment for a single group, with its individual observations,
the exact sum identity, and the independent contributions used to bound it. -/
def InitialGroup (t : Measure K.K) (C : ℝ) (S : Sized d n) (j : Fin 512) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U V : Fin (S.col j) → Ω → K.K) (R : Fin (S.extra j) → Ω → K.K),
    StandardBorelSpace Ω ∧ IsProbabilityMeasure P ∧
    (∀ i, Measurable (U i) ∧ P.map (U i) = t) ∧ iIndepFun U P ∧
    (∀ i, Measurable (V i) ∧ P.map (V i) = t) ∧ iIndepFun V P ∧
    (∀ i, Measurable (R i) ∧ P.map (R i) = t) ∧
    ∃ (u : ℕ) (W : Fin u → Ω → E),
      (∀ w, (∑ i, K.white L (U i w)) + (∑ i, K.white L (V i w)) +
        (∑ i, K.white L (R i w)) = ∑ i, W i w) ∧
      (∀ i, LocalPair P (W i) d C) ∧ iIndepFun W P ∧
      (u:ℝ) ≤ 3*(d:ℝ)^(1/2:ℝ)

theorem make_initial (hcols : K.Columns L t C) (hsingle : LocalPair t (K.white L) d C)
    (S : Sized d n) (j : Fin 512) : K.InitialGroup L t C S j := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let k := S.count j
  let len := S.len j
  let m := S.extra j
  let X := ∀ i : Fin k, K.Leaf (len i)
  let Y := Fin m → K.K
  let Ω := X × Y
  obtain ⟨P,hP,h₁,h₂,hi,hp⟩ := hcols k len (S.pos j) (S.short j)
  let Q : Measure Y := Measure.pi (fun _ : Fin m => t)
  let α : X → (∀ i : Fin k, Fin (len i) → K.K) := fun x i => (x i).2.1
  let β : X → (∀ i : Fin k, Fin (len i) → K.K) := fun x i => (x i).2.2
  have hα : MeasurePreserving α P
      (Measure.pi fun i => Measure.pi (fun _ : Fin (len i) => t)) :=
    ⟨Measurable.of_eval (fun i => (measurable_pi_apply i).snd.fst),h₁⟩
  have hβ : MeasurePreserving β P
      (Measure.pi fun i => Measure.pi (fun _ : Fin (len i) => t)) :=
    ⟨Measurable.of_eval (fun i => (measurable_pi_apply i).snd.snd),h₂⟩
  let e : Fin (S.col j) ≃ (Σ i : Fin k, Fin (len i)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (S.col_sum j).symm)
  let U := fun (i : Fin (S.col j)) (w : Ω) => α w.1 (e i).1 (e i).2
  let V := fun (i : Fin (S.col j)) (w : Ω) => β w.1 (e i).1 (e i).2
  let R := fun (i : Fin m) (w : Ω) => w.2 i
  have hr (i : Fin m) : MeasurePreserving (R i) (P.prod Q) t :=
    (measurePreserving_eval (fun _ : Fin m => t) i).comp measurePreserving_snd
  obtain ⟨hu,hiu⟩ := flatten_column e (hα.comp (measurePreserving_fst (ν := Q)))
  obtain ⟨hv,hiv⟩ := flatten_column e (hβ.comp (measurePreserving_fst (ν := Q)))
  let A : Fin k → X → E := fun i x => K.contribution L (x i)
  let B : Fin m → Y → E := fun i y => K.white L (y i)
  let W : Fin k ⊕ Fin m → Ω → E :=
    Sum.elim (fun i w => A i w.1) (fun i w => B i w.2)
  let f : Fin (k+m) ≃ Fin k ⊕ Fin m := finSumFinEquiv.symm
  have hf := (K.chart_bounded L t).1
  have hA (i) : Measurable (A i) :=
    ((rowSum_measurable hf).comp ((measurable_pi_apply i).snd.fst)).add
      ((rowSum_measurable hf).comp ((measurable_pi_apply i).snd.snd))
  have hB (i) : Measurable (B i) := hf.comp (measurable_pi_apply i)
  have hBi : iIndepFun B Q := iIndepFun_pi (X := fun _ => K.white L)
    (fun _ => hf.aemeasurable)
  have hw : iIndepFun W (P.prod Q) := prod_families hA hB hi hBi
  have hleaf (u : ℕ) : StandardBorelSpace (K.Leaf u) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance
  have hΩ : StandardBorelSpace Ω :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance
  refine ⟨Ω,inferInstance,P.prod Q,U,V,R,hΩ,inferInstance,hu,hiu,hv,hiv,
    fun i => ⟨(hr i).measurable,(hr i).map_eq⟩,k+m,fun i => W (f i),?_,?_,
    hw.precomp f.injective,S.blocks j⟩
  · intro w
    rw [f.sum_comp (fun i => W i w),Fintype.sum_sum_type]
    have hcol (z : ∀ i : Fin k, Fin (len i) → K.K) :
        ∑ i, K.white L (z (e i).1 (e i).2) = ∑ i, rowSum (K.white L) (z i) := by
      have h := e.sum_comp (fun p => K.white L (z p.1 p.2))
      rw [Fintype.sum_sigma] at h
      exact h
    have he' : ∑ i, W (.inl i) w =
        (∑ i, rowSum (K.white L) (α w.1 i)) + (∑ i, rowSum (K.white L) (β w.1 i)) := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [he',← hcol (α w.1),← hcol (β w.1)]
    rfl
  · intro i
    change LocalPair (P.prod Q) (W (f i)) d C
    cases f i with
    | inl z => exact (hp z).pull (measurePreserving_fst (ν := Q))
    | inr z => exact hsingle.pull (hr z)

end ConvexMix.Body

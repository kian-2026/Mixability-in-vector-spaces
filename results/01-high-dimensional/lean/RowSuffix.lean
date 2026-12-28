import FinishTranscript

/-!
# The correction and terminal slots as one ordered row suffix

The order is reverse chronological. Index 0 in the left summand is
the final proposal and index 1 is the preceding proposal. The right
summand retains the order of the correction schedule.
-/

open MeasureTheory Set Filter ProbabilityTheory Metric
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Schedule

abbrev Suffix (xs : List ℝ) := Fin 2 ⊕ₗ Fin xs.length

namespace Suffix
variable {xs : List ℝ}

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Suffix xs → M) :
    ∑ i, f i = (f (toLex (.inl 0)) + f (toLex (.inl 1))) +
        ∑ j, f (toLex (.inr j)) := by
  rw [← Equiv.sum_comp toLex f,Fintype.sum_sum_type,Fin.sum_univ_two]

variable {X H Ω : Type} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Ω]

def assemble (xs : List ℝ) (p : (Fin xs.length → X) × X × X) : Suffix xs → X :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin xs.length => X)).symm
    (MeasurableEquiv.finTwoArrow.symm p.2.swap,p.1)

theorem assemble_law (xs : List ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (assemble (X := X) xs)
      ((Measure.pi fun _ : Fin xs.length => μ).prod (μ.prod μ))
      (Measure.pi fun _ : Suffix xs => μ) := by
  have ht := (MeasurePreserving.symm _ (measurePreserving_finTwoArrow μ)).comp
    (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hs := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin 2 ⊕ Fin xs.length => μ)
  exact hs.comp ((ht.prod (MeasurePreserving.id _)).comp Measure.measurePreserving_swap)

theorem history_law {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure H}
    [IsProbabilityMeasure Q] {ρ : Measure Ω} {start : H → Ω}
    {input : Fin xs.length → H → X}
    (hi : MeasurePreserving (fun h => (start h,fun i => input i h))
      Q (ρ.prod (Measure.pi fun _ : Fin xs.length => μ))) :
    MeasurePreserving (fun p : H × X × X =>
      (start p.1, assemble xs ((fun i => input i p.1),p.2)))
      (Q.prod (μ.prod μ)) (ρ.prod (Measure.pi fun _ : Suffix xs => μ)) := by
  have hρ : IsProbabilityMeasure ρ := by
    have hs := measurePreserving_fst.comp hi
    rw [← hs.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).mpr ‹_›
  exact ((MeasurePreserving.id ρ).prod (assemble_law xs μ)).comp
    ((measurePreserving_prodAssoc _ _ _).comp (hi.prod (MeasurePreserving.id _)))

end Suffix

namespace Transcript
variable {d : ℕ} {K : Body d} {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {v : Ω → EuclideanSpace ℝ (Fin d)}
    {xs : List ℝ} {t u : ℝ}
    (T : Transcript K.uniform (K.white L) ρ v xs t u)

def suffixInput (i : Suffix xs) (p : T.H × K.K × K.K) : K.K :=
  Suffix.assemble xs ((fun j => T.input j p.1),p.2) i

theorem suffix_iid :
    MeasurePreserving (fun p : T.H × K.K × K.K =>
      (T.start p.1,fun i => T.suffixInput i p))
      T.finalQ (ρ.prod (Measure.pi fun _ : Suffix xs => K.uniform)) :=
  Suffix.history_law (xs := xs) T.iid

theorem suffix_input_m (i : Suffix xs) : Measurable (T.suffixInput i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp T.suffix_iid.measurable)

variable (hv : Measurable v)

def suffix (i : Suffix xs) : Forecast K.uniform T.finalQ :=
  Sum.elim (fun j => if j = 0 then T.last hv else T.penultimate hv) T.inherited (ofLex i)

theorem suffixInput_last (p : T.H × K.K × K.K) :
    T.suffixInput (toLex (.inl 0)) p = p.2.2 := rfl

theorem suffixInput_penultimate (p : T.H × K.K × K.K) :
    T.suffixInput (toLex (.inl 1)) p = p.2.1 := rfl

theorem suffixInput_inherited (j : Fin xs.length) (p : T.H × K.K × K.K) :
    T.suffixInput (toLex (.inr j)) p = T.input j p.1 := rfl

theorem suffix_last : T.suffix hv (toLex (.inl 0)) = T.last hv := rfl

theorem suffix_penultimate : T.suffix hv (toLex (.inl 1)) = T.penultimate hv := rfl

theorem suffix_inherited (j : Fin xs.length) :
    T.suffix hv (toLex (.inr j)) = T.inherited j := rfl

theorem suffix_sum (p : T.H × K.K × K.K) (hp : p ∉ T.miss) :
    (∑ i, (K.white L ((T.suffix hv i).output p) - K.white L (T.suffixInput i p))) =
      v (T.start p.1) := by
  rw [Suffix.sum_eq]
  simp only [T.suffix_last,T.suffix_penultimate,T.suffix_inherited,
    T.suffixInput_last,T.suffixInput_penultimate,T.suffixInput_inherited]
  rw [← T.final_sum hv p hp]
  abel

theorem suffix_bill :
    (∑ i, ∫ p, (T.suffix hv i).bill p ∂T.finalQ) =
      2 + ∑ j, ∫ p, (T.inherited j).bill p ∂T.finalQ := by
  rw [Suffix.sum_eq]
  simp only [T.suffix_last,T.suffix_penultimate,T.suffix_inherited,T.last_bill,
    T.penultimate_bill,integral_const,probReal_univ,one_smul,one_add_one_eq_two]

private theorem penultimate_sub (i : Fin 2) :
    (T.penultimate hv).past ≤ (T.suffix hv (toLex (.inl i))).past := by
  fin_cases i
  · exact T.penultimate_le_last hv
  · exact le_rfl

private theorem terminal_history {X : Type} [MeasurableSpace X] (i : Fin 2)
    {f : T.H → X} (hf : Measurable f) :
    Measurable[(T.suffix hv (toLex (.inl i))).past]
      (fun p : T.H × K.K × K.K => f p.1) := by
  have hm : Measurable[(T.penultimate hv).past]
      (fun p : T.H × K.K × K.K => p.1) := (T.penultimate hv).observed
  exact (hf.comp hm).mono (T.penultimate_sub hv i) le_rfl

theorem suffix_initial (i : Suffix xs) :
    Measurable[(T.suffix hv i).past] (fun p : T.H × K.K × K.K => T.start p.1) := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  rcases i with i|i
  · exact T.terminal_history hv i T.start_m
  · rw [T.suffix_inherited,T.inherited_past]
    exact observed_pull (T.initial i) Prod.fst

private theorem suffix_order (i j : Suffix xs) (h : i < j) :
    (T.suffix hv j).past ≤ (T.suffix hv i).past ∧
      Measurable[(T.suffix hv i).past] (T.suffix hv j).output ∧
      Measurable[(T.suffix hv i).past] (T.suffixInput j) := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  obtain ⟨j,rfl⟩ := toLex.surjective j
  rcases i with i|i <;> rcases j with j|j
  · have hlt := Sum.Lex.inl_lt_inl_iff.mp h
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact ⟨T.penultimate_le_last hv,T.last_seen_output hv,T.last_seen_input hv⟩
  · exact ⟨(T.inherited_le_penultimate hv j).trans (T.penultimate_sub hv i),
      T.terminal_history hv i (T.slot j).meas,T.terminal_history hv i (T.input_m j)⟩
  · exact False.elim (not_lt.mpr (Sum.Lex.inl_lt_inr j i).le h)
  · have hlt := Sum.Lex.inr_lt_inr_iff.mp h
    rw [T.suffix_inherited,T.suffix_inherited,T.inherited_past,T.inherited_past]
    exact ⟨MeasurableSpace.comap_mono (T.earlier i j hlt),
      observed_pull (T.seen i j hlt) Prod.fst,observed_pull (T.seen_input i j hlt) Prod.fst⟩

theorem suffix_earlier (i j : Suffix xs) (h : i < j) :
    (T.suffix hv j).past ≤ (T.suffix hv i).past :=
  (T.suffix_order hv i j h).1

theorem suffix_seen (i j : Suffix xs) (h : i < j) :
    Measurable[(T.suffix hv i).past] (T.suffix hv j).output :=
  (T.suffix_order hv i j h).2.1

theorem suffix_seen_input (i j : Suffix xs) (h : i < j) :
    Measurable[(T.suffix hv i).past] (T.suffixInput j) :=
  (T.suffix_order hv i j h).2.2

end Transcript
end ConvexMix.Schedule

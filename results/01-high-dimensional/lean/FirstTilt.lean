import FinishRow

/-!
# Put the tilted slots first

Read the independent replacement pairs before all untouched positions.
The positions are still numbered in reverse during the schedule.
Re-associating the same product law shrinks the history of each tilted
position and reveals all replacement pairs to each unused position.
The history at the start of the corrections is unchanged.
-/
open MeasureTheory ProbabilityTheory Set Filter
open ConvexMix.Group
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule
open Initial

namespace Initial
variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {j t : ℕ} (ξ : Measure W) (μ : Measure X) {σ : Measure X} {π : Measure (X × X)}
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] [IsProbabilityMeasure π] (hσ : π.snd = σ)

def swapBlocks (p : Ω W X j t) := ((p.1.1,p.2),p.1.2)

theorem swap_blocks (π : Measure (X × X)) [IsProbabilityMeasure π] (j t : ℕ) :
    MeasurePreserving swapBlocks (Q ξ μ π j t)
      ((ξ.prod (row π t)).prod (row μ j)) :=
  (MeasurePreserving.symm _ (measurePreserving_prodAssoc ξ (row π t) (row μ j))).comp
    (((MeasurePreserving.id ξ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ξ (row μ j) (row π t)))

def firstPair (j : ℕ) (i : Fin t) : Forecast σ (Q ξ μ π j t) :=
  (fresh ξ (show MeasurePreserving Prod.snd π σ from ⟨measurable_snd,hσ⟩) i).pull
    (measurePreserving_fst.comp (swap_blocks ξ μ π j t))

def spare (π : Measure (X × X)) [IsProbabilityMeasure π] (t : ℕ) (i : Fin j) :
    Forecast μ (Q ξ μ π j t) :=
  (fresh (ξ.prod (row π t)) (MeasurePreserving.id μ) i).pull (swap_blocks ξ μ π j t)

def prefixTicket (j t : ℕ) (i : Prefix t j) : Ticket μ σ (Q ξ μ π j t) :=
  Sum.elim (fun a => Ticket.ordinary σ (spare ξ μ π t a))
    (fun a => Ticket.tilted μ (firstPair ξ μ hσ j a) (fun _ => ⟨rfl,rfl⟩)) (ofLex i)

theorem prefix_order (i k : Prefix t j) (h : i < k) :
    (prefixTicket ξ μ hσ j t k).F.past ≤ (prefixTicket ξ μ hσ j t i).F.past ∧
    Measurable[(prefixTicket ξ μ hσ j t i).F.past] (prefixTicket ξ μ hσ j t k).F.output ∧
    ((prefixTicket ξ μ hσ j t i).tag = true → (prefixTicket ξ μ hσ j t k).tag = true) := by
  let r := show MeasurePreserving Prod.snd π σ from ⟨measurable_snd,hσ⟩
  let h₁ := swap_blocks ξ μ π j t
  let h₂ := measurePreserving_fst.comp h₁
  obtain ⟨i,rfl⟩ := toLex.surjective i
  obtain ⟨k,rfl⟩ := toLex.surjective k
  rcases i with i|i <;> rcases k with k|k
  · have hh := Sum.Lex.inl_lt_inl_iff.mp h
    let F := fun a : Fin j => fresh (ξ.prod (row π t)) (MeasurePreserving.id μ) a
    change ((F k).pull h₁).past ≤ ((F i).pull h₁).past ∧
      Measurable[((F i).pull h₁).past] ((F k).output ∘ swapBlocks) ∧ (false = true → _)
    rw [Forecast.pull_past,Forecast.pull_past]
    exact ⟨MeasurableSpace.comap_mono (fresh_earlier _ _ hh),
      observed_pull (fresh_seen _ _ hh) swapBlocks,by simp⟩
  · let F := fresh (ξ.prod (row π t)) (MeasurePreserving.id μ) i
    let G := fresh ξ r k
    change (G.pull h₂).past ≤ (F.pull h₁).past ∧
      Measurable[(F.pull h₁).past] (G.output ∘ (Prod.fst ∘ swapBlocks)) ∧ (false = true → _)
    rw [Forecast.pull_past,Forecast.pull_past]
    have hb : Measurable[MeasurableSpace.comap swapBlocks F.past]
        (Prod.fst ∘ (swapBlocks (j := j) (t := t) (W := W) (X := X))) :=
      observed_pull (fresh_base _ _ i) swapBlocks
    exact ⟨(MeasurableSpace.comap_mono G.sub).trans hb.comap_le,G.meas.comp hb,by simp⟩
  · exact False.elim (not_lt.mpr (Sum.Lex.inl_lt_inr k i).le h)
  · have hh := Sum.Lex.inr_lt_inr_iff.mp h
    let F := fun a : Fin t => fresh ξ r a
    change ((F k).pull h₂).past ≤ ((F i).pull h₂).past ∧
      Measurable[((F i).pull h₂).past] ((F k).output ∘ (Prod.fst ∘ swapBlocks)) ∧
      (true = true → true = true)
    rw [Forecast.pull_past,Forecast.pull_past]
    exact ⟨MeasurableSpace.comap_mono (fresh_earlier _ _ hh),
      observed_pull (fresh_seen _ _ hh) (Prod.fst ∘ swapBlocks),id⟩

end Initial

abbrev FirstPositions (j t : ℕ) (xs : List ℝ) := Suffix xs ⊕ₗ Prefix t j

def renumber (j t : ℕ) (xs : List ℝ) : FirstPositions j t xs ≃ Positions j t xs :=
  ofLex.trans ((Equiv.sumCongr (Equiv.refl _) (ofLex.trans ((Equiv.sumComm _ _).trans toLex))).trans toLex)

variable {d l j t : ℕ} {xs : List ℝ} {b u : ℝ}
    {K : Body d} {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ξ]
    {σ : Measure K.K} [IsProbabilityMeasure σ]
    {π : Measure (K.K × K.K)} [IsProbabilityMeasure π]

namespace Transcript
variable (T : Transcript K.uniform (K.white L) (Initial.Q ξ K.uniform π j t)
    (startShift K L) xs b u) (hσ : π.snd = σ)

def firstTickets (i : FirstPositions j t xs) : Ticket K.uniform σ T.finalQ :=
  Sum.elim (fun a => Ticket.ordinary σ (T.suffix pre_m a))
    (fun a => (prefixTicket ξ K.uniform hσ j t a).pull T.start_law) (ofLex i)

theorem compare_ticket (i : FirstPositions j t xs) :
    (T.firstTickets hσ i).F.output = (T.slots hσ (renumber j t xs i)).F.output ∧
    (T.firstTickets hσ i).F.bill = (T.slots hσ (renumber j t xs i)).F.bill ∧
    (T.firstTickets hσ i).tag = (T.slots hσ (renumber j t xs i)).tag := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  rcases i with i|i
  · exact ⟨rfl,rfl,rfl⟩
  obtain ⟨i,rfl⟩ := toLex.surjective i
  rcases i with i|i <;> exact ⟨rfl,rfl,rfl⟩

theorem firstTickets_order (i k : FirstPositions j t xs) (h : i < k) :
    (T.firstTickets hσ k).F.past ≤ (T.firstTickets hσ i).F.past ∧
    Measurable[(T.firstTickets hσ i).F.past] (T.firstTickets hσ k).F.output ∧
    ((T.firstTickets hσ i).tag = true → (T.firstTickets hσ k).tag = true) := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  obtain ⟨k,rfl⟩ := toLex.surjective k
  rcases i with i|i <;> rcases k with k|k
  · have hh := Sum.Lex.inl_lt_inl_iff.mp h
    exact ⟨T.suffix_earlier pre_m i k hh,T.suffix_seen pre_m i k hh,by intro he; cases he⟩
  · let F := (prefixTicket ξ K.uniform hσ j t k).F
    change (F.pull T.start_law).past ≤ (T.suffix pre_m i).past ∧
      Measurable[(T.suffix pre_m i).past] (F.output ∘ T.startMap) ∧ (false = true → _)
    rw [Forecast.pull_past]
    have hm : Measurable[(T.suffix pre_m i).past] T.startMap := T.suffix_initial pre_m i
    exact ⟨le_trans (MeasurableSpace.comap_mono F.sub) hm.comap_le,F.meas.comp hm,by simp⟩
  · exact False.elim (not_lt.mpr (Sum.Lex.inl_lt_inr k i).le h)
  · have hh := Sum.Lex.inr_lt_inr_iff.mp h
    obtain ⟨hm,he,ht⟩ := prefix_order ξ K.uniform hσ i k hh
    let F := fun a => (prefixTicket ξ K.uniform hσ j t a).F
    change ((F k).pull T.start_law).past ≤ ((F i).pull T.start_law).past ∧
      Measurable[((F i).pull T.start_law).past] ((F k).output ∘ T.startMap) ∧ _
    rw [Forecast.pull_past,Forecast.pull_past]
    exact ⟨MeasurableSpace.comap_mono hm,observed_pull he T.startMap,ht⟩

/- The same completed row with an upper set of marked indices in the
reverse chronological numbering. -/
include T hσ in
theorem first_complete (hμ : π.fst = K.uniform) (iso : Geometry.Iso K.uniform (K.white L))
    (hb : 0 < b) (hdb : (d:ℝ)*b ≤ 1) (he : xs.length + t + 2 + j = l) :
    ∃ U : Completed K.uniform σ (K.white L) ξ l t xs u,
      ∀ i k : Fin l, i < k → (U.slot i).tag = true → (U.slot k).tag = true := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let e := Fintype.orderIsoFinOfCardEq (FirstPositions j t xs)
    ((Fintype.card_congr (renumber j t xs)).trans ((pos_card j t xs).trans he))
  let f := e.toEquiv.trans (renumber j t xs)
  have hl := T.finalRecord pre_m (K.white_ball L iso (K.log_caps L (BM.all_volumes d))) hb hdb
  refine ⟨⟨_,_,inferInstance,T.finalQ,inferInstance,
      (fun p => ((T.startMap p).1.1, fun i => T.origInput p (f i))),?_,
      (fun i => T.firstTickets hσ (e i)),?_,
      (fun i k h => (T.firstTickets_order hσ _ _ (e.strictMono h)).1),
      (fun i k h => (T.firstTickets_order hσ _ _ (e.strictMono h)).2.1),
      T.miss,T.miss_measurable pre_m,?_,_,hl,?_⟩,
      fun i k h => (T.firstTickets_order hσ _ _ (e.strictMono h)).2.2⟩
  · exact RowProduct.full_law_fin ξ K.uniform hμ j t xs T.suffix_iid f
  · rw [Finset.card_filter]
    simp_rw [fun i => (T.compare_ticket hσ (e i)).2.2]
    exact (Equiv.sum_comp f
      (fun i => if (T.slots hσ i).tag = true then 1 else 0)).trans (T.slot_tags hσ)
  · filter_upwards with p hp
    have h := T.slot_delta hσ p hp
    rw [Finset.sum_sub_distrib,neg_smul] at h
    unfold rowSum
    simp_rw [fun i => (T.compare_ticket hσ (e i)).1]
    refine (Equiv.sum_comp f (fun i => K.white L ((T.slots hσ i).F.output p))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => z - (1/2:ℝ) • (T.startMap p).1.1)
      (Equiv.sum_comp f (fun i => K.white L (T.origInput p i))).symm)
    rw [sub_eq_iff_eq_add.mp h]
    abel
  · simp_rw [fun i => (T.compare_ticket hσ (e i)).2.1]
    exact ((Equiv.sum_comp f
      (fun i => ∫ p, (T.slots hσ i).F.bill p ∂T.finalQ)).trans (T.slot_cost hσ)).le

end Transcript

theorem tags_first {l : ℕ} (tag : Fin l → Bool)
    (h : ∀ i k : Fin l, i < k → tag k = true → tag i = true)
    (ht : (Finset.univ.filter fun i => tag i = true).card = t)
    (i : Fin l) : tag i = true ↔ i.val < t := by
  constructor
  · intro hi
    have hs : Finset.Iic i ⊆ (Finset.univ.filter fun i => tag i = true) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases (Finset.mem_Iic.mp hk).eq_or_lt with rfl|hlt
      · exact hi
      · exact h _ _ hlt hi
    have hh := Finset.card_le_card hs
    rw [ht,Fin.card_Iic] at hh
    exact hh
  · intro hi
    by_contra hn
    have hs : (Finset.univ.filter fun i => tag i = true) ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra! hle
      have hh := (Finset.mem_filter.mp hk).2
      rcases hle.eq_or_lt with rfl|hlt
      · exact hn hh
      · exact hn (h _ _ hlt hh)
    have hh := Finset.card_le_card hs
    rw [ht,Fin.card_Iio] at hh
    exact (not_lt.mpr hh) hi

end ConvexMix.Schedule

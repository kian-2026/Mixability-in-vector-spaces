import PrefixRow
import RowProduct

/-! Concatenate unused and tilted inputs, the correction transcript,
and both terminal trials. -/
open MeasureTheory ProbabilityTheory Set Filter
open ConvexMix.Group
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule
open Initial
variable {d j t l : ℕ} {xs : List ℝ} {b u : ℝ}
    {K : Body d} {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ξ]
    {σ : Measure K.K} [IsProbabilityMeasure σ]
    {π : Measure (K.K × K.K)} [IsProbabilityMeasure π]
local notation "E" => EuclideanSpace ℝ (Fin d)

def startShift (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] E)
    (p : Ω E K.K j t) := initialResidual (K.white L) (p.1.1,p.2)

namespace Transcript
variable (T : Transcript K.uniform (K.white L) (Initial.Q ξ K.uniform π j t)
    (startShift K L) xs b u)

theorem pre_m : Measurable (startShift (j:=j) (t:=t) K L) := by
  have hy : Measurable (K.white L) := L.continuous.measurable.comp
    (measurable_subtype_coe.sub measurable_const)
  unfold startShift initialResidual
  fun_prop

abbrev startMap (p : T.H × K.K × K.K) := T.start p.1

omit [IsProbabilityMeasure ξ] [IsProbabilityMeasure π] in
theorem start_law : MeasurePreserving T.startMap T.finalQ (Initial.Q ξ K.uniform π j t) :=
  measurePreserving_fst.comp T.suffix_iid

variable (hσ : π.snd = σ)

def slots (i : Positions j t xs) : Ticket K.uniform σ T.finalQ :=
  Sum.elim (fun a => Ticket.ordinary σ (T.suffix pre_m a))
    (fun a => (firstSlots ξ K.uniform hσ j t a).pull T.start_law) (ofLex i)

def origInput (p : T.H × K.K × K.K) (i : Positions j t xs) :=
  Sum.elim (fun a => T.suffixInput a p) (firstInput (T.startMap p)) (ofLex i)

theorem slots_order (i k : Positions j t xs) (h : i < k) :
    (T.slots hσ k).F.past ≤ (T.slots hσ i).F.past ∧
    Measurable[(T.slots hσ i).F.past] (T.slots hσ k).F.output := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  obtain ⟨k,rfl⟩ := toLex.surjective k
  rcases i with i|i <;> rcases k with k|k
  · have hh := Sum.Lex.inl_lt_inl_iff.mp h
    exact ⟨T.suffix_earlier pre_m i k hh,T.suffix_seen pre_m i k hh⟩
  · let F := (firstSlots ξ K.uniform hσ j t k).F
    change (F.pull T.start_law).past ≤ (T.suffix pre_m i).past ∧
      Measurable[(T.suffix pre_m i).past] (F.output ∘ T.startMap)
    rw [Forecast.pull_past]
    have hm : Measurable[(T.suffix pre_m i).past] T.startMap := T.suffix_initial pre_m i
    exact ⟨le_trans (MeasurableSpace.comap_mono F.sub) hm.comap_le,F.meas.comp hm⟩
  · exact False.elim (not_lt.mpr (Sum.Lex.inl_lt_inr k i).le h)
  · have hh := Sum.Lex.inr_lt_inr_iff.mp h
    obtain ⟨hm,he⟩ := first_order ξ K.uniform hσ i k hh
    let F := fun a => (firstSlots ξ K.uniform hσ j t a).F
    change ((F k).pull T.start_law).past ≤ ((F i).pull T.start_law).past ∧
      Measurable[((F i).pull T.start_law).past] ((F k).output ∘ T.startMap)
    rw [Forecast.pull_past,Forecast.pull_past]
    exact ⟨MeasurableSpace.comap_mono hm,observed_pull he T.startMap⟩

theorem slot_cost :
    (∑ i, ∫ p, (T.slots hσ i).F.bill p ∂T.finalQ) =
      (∑ i, ∫ p, (T.inherited i).bill p ∂T.finalQ) + 2 := by
  rw [← Equiv.sum_comp toLex,Fintype.sum_sum_type]
  change (∑ i, ∫ p, (T.suffix pre_m i).bill p ∂T.finalQ) +
    (∑ i, ∫ p, (firstSlots ξ K.uniform hσ j t i).F.bill (T.startMap p) ∂T.finalQ) = _
  simp only [slot_bill_zero,integral_zero,Finset.sum_const_zero,T.suffix_bill,add_zero]
  exact add_comm _ _

theorem slot_tags : (∑ i, if (T.slots hσ i).tag = true then 1 else 0) = t := by
  rw [← Equiv.sum_comp toLex,Fintype.sum_sum_type]
  change (∑ _ : Suffix xs, (0:ℕ)) + (∑ i,
    if (firstSlots ξ K.uniform hσ j t i).tag = true then 1 else 0) = t
  rw [Finset.sum_const_zero,zero_add,first_tags]

theorem slot_delta (p : T.H × K.K × K.K) (hp : p ∉ T.miss) :
    (∑ i, (K.white L ((T.slots hσ i).F.output p) - K.white L (T.origInput p i))) =
      -(1/2:ℝ) • (T.startMap p).1.1 := by
  rw [← Equiv.sum_comp toLex,Fintype.sum_sum_type]
  change (∑ i, (K.white L ((T.suffix pre_m i).output p) - K.white L (T.suffixInput i p))) +
    (∑ i, (K.white L ((firstSlots ξ K.uniform hσ j t i).F.output (T.startMap p)) -
      K.white L (firstInput (T.startMap p) i))) = _
  rw [T.suffix_sum pre_m p hp,first_delta]
  unfold startShift initialResidual startMap
  rw [sub_add_cancel]
  exact congrArg (fun r : ℝ => r • (T.start p.1).1.1) (neg_div (2:ℝ) 1)

include T hσ in
theorem complete (hμ : π.fst = K.uniform) (iso : Geometry.Iso K.uniform (K.white L))
    (hb : 0 < b) (hdb : (d:ℝ)*b ≤ 1) (he : xs.length + t + 2 + j = l) :
    Nonempty (Completed K.uniform σ (K.white L) ξ l t xs u) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let e := Fintype.orderIsoFinOfCardEq (Positions j t xs) ((pos_card j t xs).trans he)
  have hl := T.finalRecord pre_m (K.white_ball L iso (K.log_caps L (BM.all_volumes d))) hb hdb
  refine ⟨⟨_,_,inferInstance,T.finalQ,inferInstance,
      (fun p => ((T.startMap p).1.1,fun i => T.origInput p (e i))),?_,
      (fun i => T.slots hσ (e i)),?_,
      (fun i k h => (T.slots_order hσ _ _ (e.strictMono h)).1),
      (fun i k h => (T.slots_order hσ _ _ (e.strictMono h)).2),
      T.miss,T.miss_measurable pre_m,?_,_,hl,?_⟩⟩
  · exact RowProduct.full_law_fin ξ K.uniform hμ j t xs T.suffix_iid e.toEquiv
  · rw [Finset.card_filter]
    exact (Equiv.sum_comp e.toEquiv
      (fun i => if (T.slots hσ i).tag = true then 1 else 0)).trans (T.slot_tags hσ)
  · filter_upwards with p hp
    have h := T.slot_delta hσ p hp
    rw [Finset.sum_sub_distrib,neg_smul] at h
    unfold rowSum
    refine (Equiv.sum_comp e.toEquiv (fun i => K.white L ((T.slots hσ i).F.output p))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => z - (1/2:ℝ) • (T.startMap p).1.1)
      (Equiv.sum_comp e.toEquiv (fun i => K.white L (T.origInput p i))).symm)
    rw [sub_eq_iff_eq_add.mp h]
    abel
  · exact ((Equiv.sum_comp e.toEquiv
      (fun i => ∫ p, (T.slots hσ i).F.bill p ∂T.finalQ)).trans (T.slot_cost hσ)).le
end Transcript
end ConvexMix.Schedule

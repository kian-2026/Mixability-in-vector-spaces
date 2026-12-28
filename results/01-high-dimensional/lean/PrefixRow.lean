import InitialSlots
import InitialTilt
import Ticket
import RowSuffix
import RunRoute
import Mathlib.Data.Finset.Sort

/-! The independent tilt prefix, including any unused positions. -/
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule
open Initial

variable {X H W : Type} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace W]
    {j t : ℕ} (ξ : Measure W) (μ : Measure X) {σ : Measure X} {π : Measure (X × X)}
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] [IsProbabilityMeasure π] (hσ : π.snd = σ)

abbrev Prefix (j t : ℕ) := Fin t ⊕ₗ Fin j
abbrev Positions (j t : ℕ) (xs : List ℝ) := Suffix xs ⊕ₗ Prefix j t

def firstSlots (j t : ℕ) (i : Prefix j t) : Ticket μ σ (Q ξ μ π j t) :=
  Sum.elim (fun a => Ticket.tilted μ (tilted ξ μ hσ j a) (fun _ => ⟨rfl,rfl⟩))
    (fun a => Ticket.ordinary σ (extra ξ μ π t a)) (ofLex i)

theorem first_order (i k : Prefix j t) (h : i < k) :
    (firstSlots ξ μ hσ j t k).F.past ≤ (firstSlots ξ μ hσ j t i).F.past ∧
    Measurable[(firstSlots ξ μ hσ j t i).F.past] (firstSlots ξ μ hσ j t k).F.output := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  obtain ⟨k,rfl⟩ := toLex.surjective k
  rcases i with i|i <;> rcases k with k|k
  · have hh := Sum.Lex.inl_lt_inl_iff.mp h
    exact ⟨tilted_earlier ξ μ hσ j hh,tilted_seen ξ μ hσ j hh⟩
  · exact ⟨extra_before_tilted ξ μ hσ i k,extra_seen_tilted ξ μ hσ i k⟩
  · exact False.elim (not_lt.mpr (Sum.Lex.inl_lt_inr k i).le h)
  · have hh := Sum.Lex.inr_lt_inr_iff.mp h
    exact ⟨extra_earlier ξ μ π t hh,extra_seen ξ μ π t hh⟩

def firstInput (p : Ω W X j t) (i : Prefix j t) :=
  Sum.elim (fun a => (p.2 a).1) p.1.2 (ofLex i)

theorem first_delta {V : Type} [AddCommGroup V] (Y : X → V) (p : Ω W X j t) :
    (∑ i, (Y ((firstSlots ξ μ hσ j t i).F.output p) - Y (firstInput p i))) =
      ∑ i, (Y (p.2 i).2 - Y (p.2 i).1) := by
  rw [← Equiv.sum_comp toLex,Fintype.sum_sum_type]
  change (∑ i, (Y (p.2 i).2 - Y (p.2 i).1)) +
    (∑ i, (Y (p.1.2 i) - Y (p.1.2 i))) = _
  simp

theorem slot_bill_zero (i : Prefix j t) (w : Ω W X j t) :
    (firstSlots ξ μ hσ j t i).F.bill w = 0 := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  rcases i with i|i <;> rfl

theorem first_tags (j t : ℕ) :
    (∑ i, if (firstSlots ξ μ hσ j t i).tag = true then 1 else 0) = t := by
  rw [← Equiv.sum_comp toLex,Fintype.sum_sum_type]
  change (∑ _ : Fin t, (1:ℕ)) + (∑ _ : Fin j, (0:ℕ)) = _
  simp

theorem pos_card (j t : ℕ) (xs : List ℝ) :
    Fintype.card (Positions j t xs) = xs.length + t + 2 + j := by
  simp only [Positions,Prefix,Suffix,Fintype.card_lex,Fintype.card_sum,Fintype.card_fin]
  omega

end ConvexMix.Schedule

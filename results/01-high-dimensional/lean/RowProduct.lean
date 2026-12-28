import InitialSlots
import RowSuffix

/-!
# Product laws for the full row of independent inputs

The extra, tilted and suffix blocks are sampled in chronological order.
Their row coordinates are indexed in the reverse order.  Reordering the
samples preserves their joint law with the external random variable.
-/

open MeasureTheory
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Schedule.RowProduct

variable {W X H α β : Type} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace H]
  [Fintype α] [Fintype β] {n : ℕ}

section Rows
variable {ξ : Measure W} [SFinite ξ] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : Measure H} {S : H → W} {A : H → α → X} {B : H → β → X}

private theorem assemble (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : (α → X) × (β → X) =>
      fun i : α ⊕ₗ β => Sum.elim p.1 p.2 (ofLex i))
      ((Measure.pi fun _ : α => μ).prod (Measure.pi fun _ : β => μ))
      (Measure.pi fun _ : α ⊕ₗ β => μ) := by
  have he : (fun p : (α → X) × (β → X) =>
      fun i : α ⊕ₗ β => Sum.elim p.1 p.2 (ofLex i)) =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => X)).symm := by
    funext p i
    obtain ⟨i,rfl⟩ := toLex.surjective i
    cases i <;> rfl
  rw [he]
  exact measurePreserving_sumPiEquivProdPi_symm (fun _ : α ⊕ β => μ)

theorem permute
    (h : MeasurePreserving (fun w => (S w,A w)) ρ (ξ.prod (Measure.pi fun _ : α => μ)))
    (e : Fin n ≃ α) :
    MeasurePreserving (fun w => (S w,fun i => A w (e i))) ρ
      (ξ.prod (Measure.pi fun _ : Fin n => μ)) := by
  have he := MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : α => μ) e)
  exact ((MeasurePreserving.id ξ).prod he).comp h

variable (hA : MeasurePreserving (fun w => ((S w,A w),B w)) ρ
      ((ξ.prod (Measure.pi fun _ : α => μ)).prod (Measure.pi fun _ : β => μ)))

include hA

theorem join :
    MeasurePreserving (fun w => (S w,fun i : α ⊕ₗ β => Sum.elim (A w) (B w) (ofLex i))) ρ
      (ξ.prod (Measure.pi fun _ : α ⊕ₗ β => μ)) :=
  ((MeasurePreserving.id ξ).prod (assemble μ)).comp
    ((measurePreserving_prodAssoc _ _ _).comp hA)

theorem join_rev :
    MeasurePreserving (fun w => (S w,fun i : β ⊕ₗ α => Sum.elim (B w) (A w) (ofLex i))) ρ
      (ξ.prod (Measure.pi fun _ : β ⊕ₗ α => μ)) :=
  ((MeasurePreserving.id ξ).prod ((assemble μ).comp Measure.measurePreserving_swap)).comp
    ((measurePreserving_prodAssoc _ _ _).comp hA)

theorem join_fin (e : Fin n ≃ (α ⊕ₗ β)) :
    MeasurePreserving (fun w => (S w,fun i => Sum.elim (A w) (B w) (ofLex (e i)))) ρ
      (ξ.prod (Measure.pi fun _ : Fin n => μ)) :=
  permute (join hA) e

theorem join_rev_fin (e : Fin n ≃ (β ⊕ₗ α)) :
    MeasurePreserving (fun w => (S w,fun i => Sum.elim (B w) (A w) (ofLex (e i)))) ρ
      (ξ.prod (Measure.pi fun _ : Fin n => μ)) :=
  permute (join_rev hA) e

end Rows

section Assembly
open Initial

variable (ξ : Measure W) (μ : Measure X) {π : Measure (X × X)}
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hμ : π.fst = μ) (j t : ℕ)

include hμ

/-- Put the tilted inputs first in reverse chronology. The full original input
row is independent of the external variable, even when a block is empty. -/
theorem initial_law :
    MeasurePreserving (fun p : Ω W X j t =>
      (p.1.1,fun i : Fin t ⊕ₗ Fin j => Sum.elim (fun k => (p.2 k).1) p.1.2 (ofLex i)))
      (Q ξ μ π j t) (ξ.prod (Measure.pi fun _ : Fin t ⊕ₗ Fin j => μ)) :=
  join_rev (S := fun p : Ω W X j t => p.1.1) (A := fun p => p.1.2)
    (B := fun p k => (p.2 k).1) (input_law ξ μ hμ j t)

variable (xs : List ℝ) {ρ : Measure H} {base : H → Ω W X j t} {tail : H → Suffix xs → X}
    (h : MeasurePreserving (fun w => (base w,tail w)) ρ
      ((Q ξ μ π j t).prod (Measure.pi fun _ : Suffix xs => μ)))

include h

theorem full_law :
    MeasurePreserving (fun w =>
      ((base w).1.1,fun i : Suffix xs ⊕ₗ (Fin t ⊕ₗ Fin j) =>
        Sum.elim (tail w)
          (fun l => Sum.elim (fun k => ((base w).2 k).1) (base w).1.2 (ofLex l)) (ofLex i))) ρ
      (ξ.prod (Measure.pi fun _ : Suffix xs ⊕ₗ (Fin t ⊕ₗ Fin j) => μ)) := by
  have hs := ((initial_law ξ μ hμ j t).prod (MeasurePreserving.id _)).comp h
  exact join_rev (S := fun w => (base w).1.1)
    (A := fun w (l : Fin t ⊕ₗ Fin j) =>
      Sum.elim (fun k => ((base w).2 k).1) (base w).1.2 (ofLex l)) (B := tail) hs

theorem full_law_fin (e : Fin n ≃ (Suffix xs ⊕ₗ (Fin t ⊕ₗ Fin j))) :
    MeasurePreserving (fun w =>
      ((base w).1.1,fun i => Sum.elim (tail w)
        (fun l => Sum.elim (fun k => ((base w).2 k).1) (base w).1.2 (ofLex l)) (ofLex (e i)))) ρ
      (ξ.prod (Measure.pi fun _ : Fin n => μ)) :=
  permute (full_law ξ μ hμ j t xs h) e

end Assembly
end ConvexMix.Schedule.RowProduct

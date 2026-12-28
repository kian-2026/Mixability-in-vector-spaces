import RowGlue
import ForecastLaw
import PriceRows
import Untilted
import Mathlib.Order.Sigma
import Mathlib.Data.Finset.Sort
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal
open ConvexMix.Group ConvexMix.Price
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-!
# From reverse histories to chronological slots

An order isomorphism enumerates the four disjoint ranges. Reversing
the global index once restores chronological order within each row.
-/

abbrev RowIndex (m : ℕ) := Σ i : Fin 4, Fin (sizes m i)

namespace RowIndex
variable {m : ℕ}

theorem card (m : ℕ) : Fintype.card (Lex (RowIndex m)) = m := by
  rw [Fintype.card_lex,Fintype.card_sigma]
  simp only [Fintype.card_fin,sizes_sum]

def number (m : ℕ) : Fin m ≃ RowIndex m :=
  Fin.revPerm.trans ((Fintype.orderIsoFinOfCardEq _ (card m)).toEquiv.trans ofLex)

theorem number_lt {i j : Fin m} (h : i < j) :
    toLex (number m j) < toLex (number m i) :=
  (Fintype.orderIsoFinOfCardEq _ (card m)).strictMono (Fin.rev_lt_rev.mpr h)

theorem sum {A : Type*} [AddCommMonoid A] (f : RowIndex m → A) :
    ∑ i, f (number m i) = ∑ i, ∑ j, f ⟨i,j⟩ :=
  ((number m).sum_comp f).trans (Fintype.sum_sigma f)

theorem count (f : RowIndex m → Bool) (j : ℕ)
    (h : ∀ i, (Finset.univ.filter fun r => f ⟨i,r⟩ = true).card = j) :
    (Finset.univ.filter fun r => f (number m r) = true).card = 4*j := by
  rw [Finset.card_filter,sum (fun t : RowIndex m => if f t = true then 1 else 0)]
  simp_rw [← Finset.card_filter,h]
  simp

theorem within (R : RowIndex m → RowIndex m → Prop)
    (h : ∀ i r s, r < s → R ⟨i,r⟩ ⟨i,s⟩)
    {i j : Fin m} (hij : i < j) (hr : (number m i).1 = (number m j).1) :
    R (number m j) (number m i) := by
  have aux (a b : RowIndex m) (hs : toLex a < toLex b) (he : b.1 = a.1) : R a b := by
    rcases a with ⟨a,r⟩
    rcases b with ⟨b,s⟩
    change b = a at he
    subst b
    rcases Sigma.Lex.lt_def.mp hs with h'|⟨e,he⟩
    · exact (lt_irrefl a h').elim
    · exact h a r s he
  exact aux _ _ (number_lt hij) hr

theorem coordinates {d : ℕ} (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (Y : RowIndex m → K.K)
    (h : (∑ i, rowSum (K.white L) (fun j : Fin (sizes m i) => Y ⟨i,j⟩)) = 0) :
    ∀ r, ∑ i, K.coords r (Y (number m i)) = 0 := by
  have hw : (∑ i, (Y (number m i)).val - ∑ _ : Fin m, K.centroid) = 0 := by
    apply L.injective
    rw [map_zero,← Finset.sum_sub_distrib,map_sum,
      sum (fun i : RowIndex m => L ((Y i).val - K.centroid))]
    exact h
  intro r
  have hr := congrFun hw r
  simpa only [Pi.sub_apply,Finset.sum_apply,Pi.zero_apply,Body.coords,Finset.sum_sub_distrib]
    using hr

end RowIndex
end ConvexMix.Schedule


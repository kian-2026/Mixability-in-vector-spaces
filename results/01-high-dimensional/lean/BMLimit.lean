import Survival
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory Metric Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.BM
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)

/-- Outer regularity passes a lower bound from every enlarged target to
the original compact target. This also covers the empty target. -/
theorem limit {C : Set V} {s : ℝ} (hc : IsCompact C)
    (h : ∀ ε : ℝ, 0 < ε → s ≤ volume.real (cthickening ε C)) :
    s ≤ volume.real C := by
  apply (ENNReal.ofReal_le_iff_le_toReal hc.measure_ne_top).mp
  rw [C.measure_eq_iInf_isOpen volume]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun ho => ?_
  obtain ⟨ε,hε,hs⟩ := hc.exists_cthickening_subset_open ho hU
  exact ((ENNReal.ofReal_le_ofReal (h ε hε)).trans ENNReal.ofReal_toReal_le).trans
    (measure_mono hs)

/-- A compact set in product coordinates admits a rectangular enclosure. -/
theorem enclose {A : Set V} (ha : IsCompact A) : ∃ l u : V, A ⊆ Icc l u := by
  have hc (i : Fin d) := ha.image (continuous_apply i)
  choose l hl using fun i => (hc i).bddBelow
  choose u hu using fun i => (hc i).bddAbove
  exact ⟨l,u,fun x hx => ⟨fun i => hl i ⟨x,hx,rfl⟩, fun i => hu i ⟨x,hx,rfl⟩⟩⟩

end ConvexMix.BM

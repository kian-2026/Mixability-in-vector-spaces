import Survival
import Minimize

/-!
# Splitting compact sets with prescribed volume proportions
-/
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.BM
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)

def lo (A : Set V) (i : Fin d) (t : ℝ) := A ∩ {x | x i ≤ t}
def hi (A : Set V) (i : Fin d) (t : ℝ) := A ∩ {x | t ≤ x i}

variable {A : Set (Fin d → ℝ)}

theorem lo_compact (hA : IsCompact A) (i : Fin d) (t : ℝ) :
    IsCompact (lo A i t) :=
  hA.inter_right (isClosed_le (continuous_apply (A := fun _ : Fin d => ℝ) i) continuous_const)

theorem hi_compact (hA : IsCompact A) (i : Fin d) (t : ℝ) :
    IsCompact (hi A i t) :=
  hA.inter_right (isClosed_le continuous_const (continuous_apply (A := fun _ : Fin d => ℝ) i))

theorem coordinate_null (i : Fin d) (t : ℝ) :
    volume {x : V | x i = t} = 0 := by
  let w : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hn : w ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (fun _ => (1:ℝ))
    exact one_ne_zero (show (1:ℝ) = 0 from he)
  have he := Body.plane_null 0 hn t
  simp only [sub_zero] at he
  exact he

/-- The two closed parts overlap on a null set. -/
theorem split_vol (hA : IsCompact A) (i : Fin d) (t : ℝ) :
    volume.real (lo A i t) + volume.real (hi A i t) = volume.real A := by
  have hdis : AEDisjoint volume (lo A i t) (hi A i t) := by
    apply measure_mono_null _ (coordinate_null i t)
    intro x hx
    exact le_antisymm hx.1.2 hx.2.2
  have he : lo A i t ∪ hi A i t = A := by
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_total (x i) t).imp (fun hx => ⟨h,hx⟩) (fun hx => ⟨h,hx⟩)⟩
  rw [← measureReal_union₀ (hi_compact hA i t).measurableSet.nullMeasurableSet hdis
    (lo_compact hA i t).measure_ne_top (hi_compact hA i t).measure_ne_top, he]

/-- The cut volume is continuous in the location of the splitting plane. -/
theorem split_continuous (hA : IsCompact A) (i : Fin d) :
    Continuous (fun t : ℝ => volume.real (lo A i t)) := by
  let S := fun t : ℝ => {x : V | x i ≤ t}
  let f := fun t => (S t).indicator (1 : V → ℝ)
  have hs (t : ℝ) : MeasurableSet (S t) :=
    (isClosed_le (continuous_apply (A := fun _ : Fin d => ℝ) i) continuous_const).measurableSet
  have he : (fun t => volume.real (lo A i t)) =
      fun t => ∫ x in A, f t x ∂volume := by
    funext t
    dsimp only [f]
    rw [integral_indicator_one (hs t), measureReal_restrict_apply (hs t), inter_comm]
    rfl
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hA.measure_lt_top⟩
  rw [he, continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun r =>
      ((integrable_const (1:ℝ)).indicator (hs r)).aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
      by_cases h : x ∈ S r <;> simp [f,h]
  · exact integrable_const _
  have hn : ∀ᵐ x : V ∂volume, x i ≠ t := by
    rw [ae_iff]
    simpa only [not_not] using coordinate_null i t
  filter_upwards [ae_restrict_of_ae hn] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have hh : ∀ᶠ r in 𝓝 t, f r x = 1 :=
      (eventually_gt_nhds h).mono fun r hr =>
        indicator_of_mem (show x ∈ S r from hr.le) _
    exact (continuousAt_const (y := (1:ℝ))).congr (EventuallyEq.symm hh)
  · have hh : ∀ᶠ r in 𝓝 t, f r x = 0 :=
      (eventually_lt_nhds h).mono fun r hr =>
        indicator_of_notMem (show x ∉ S r from not_le.mpr hr) _
    exact (continuousAt_const (y := (0:ℝ))).congr (EventuallyEq.symm hh)

/-- A prescribed relative cut exists even for zero volume or a
degenerate containing interval. -/
theorem split_at (hA : IsCompact A) (i : Fin d) {l u : ℝ} (hle : l ≤ u)
    (ha : ∀ x ∈ A, x i ∈ Icc l u) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc l u, volume.real (lo A i t) = p * volume.real A := by
  have hzero : volume (lo A i l) = 0 := by
    apply measure_mono_null _ (coordinate_null i l)
    intro x hx
    exact le_antisymm hx.2 (ha x hx.1).1
  have hl : volume.real (lo A i l) = 0 := by rw [Measure.real_def, hzero, ENNReal.toReal_zero]
  have hu : lo A i u = A := by
    exact inter_eq_self_of_subset_left (fun x hx => (ha x hx).2)
  apply intermediate_value_Icc hle (split_continuous hA i).continuousOn
  rw [hl,hu]
  exact ⟨mul_nonneg hp.1 measureReal_nonneg,
    mul_le_of_le_one_left measureReal_nonneg hp.2⟩

end ConvexMix.BM

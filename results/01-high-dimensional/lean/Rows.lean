import Port435
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix

variable {X : Type*} [MeasurableSpace X] {d m n : ℕ}

/-- Coordinates are measured from the prescribed common centroid. -/
def Centered (c : Fin d → X → ℝ) (ν : Measure X) : Prop :=
  ∀ j, ∫ x, c j x ∂ν = 0

def Regular (c : Fin d → X → ℝ) : Prop :=
  ∀ j, Measurable (c j) ∧ ∀ P : Measure X, IsProbabilityMeasure P → Integrable (c j) P

/-- All outcomes of a row are balanced, including exceptional points. -/
abbrev Row (c : Fin d → X → ℝ) (n : ℕ) :=
  {v : Fin n → X // ∀ j, ∑ i, c j (v i) = 0}

variable {c : Fin d → X → ℝ}

def ev (i : Fin n) (v : Row c n) : X := v.val i

theorem mev (i : Fin n) : Measurable (ev (c := c) i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

def Mix (c : Fin d → X → ℝ) (n : ℕ) (ν : Measure X) : Prop :=
  ∃ L : Measure (Row c n), IsProbabilityMeasure L ∧ ∀ i, L.map (ev i) = ν


theorem Mix.centered {ν : Measure X} [IsProbabilityMeasure ν]
    (h : Mix c n ν) (hn : 0 < n) (hc : Regular c) : Centered c ν := by
  obtain ⟨L, _, hm⟩ := h
  intro j
  have hi (i : Fin n) : Integrable (c j ∘ ev i) L := by
    apply Integrable.comp_measurable _ (mev i)
    rw [hm]
    exact (hc j).2 ν inferInstance
  have he (i : Fin n) : ∫ v, (c j ∘ ev i) v ∂L = ∫ x, c j x ∂ν := by
    simp only [Function.comp_apply]
    rw [← integral_map (mev i).aemeasurable (hc j).1.aestronglyMeasurable, hm]
  have hh := integral_finsetSum (μ := L) (f := fun i => c j ∘ ev i)
    Finset.univ (fun i _ => hi i)
  have hz : (fun v : Row c n => ∑ i, (c j ∘ ev i) v) = fun _ => (0:ℝ) :=
    funext fun v => v.property j
  rw [hz, integral_zero] at hh
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

/-- Product construction, with no identification of the two sample spaces. -/
theorem Mix.append {ν : Measure X} (h : Mix c m ν) (k : Mix c n ν) :
    Mix c (m+n) ν := by
  obtain ⟨A, hA, a⟩ := h
  obtain ⟨B, hB, b⟩ := k
  let f : Row c m × Row c n → Row c (m+n) := fun z =>
    ⟨Fin.append z.1.val z.2.val, fun j => by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, z.1.property j, z.2.property j, add_zero]⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (mev i).comp measurable_fst
    | right i =>
      simp only [Fin.append_right]
      exact (mev i).comp measurable_snd
  refine ⟨(A.prod B).map f, ConvexMix.probability_map hf.aemeasurable, ?_⟩
  intro i
  rw [Measure.map_map (mev i) hf]
  induction i using Fin.addCases with
  | left i =>
    have hh : ev (i.castAdd n) ∘ f = ev (c := c) i ∘ Prod.fst := by
      funext z
      exact Fin.append_left z.1.val z.2.val i
    rw [hh, ← Measure.map_map (mev i) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, a]
  | right i =>
    have hh : ev (i.natAdd m) ∘ f = ev (c := c) i ∘ Prod.snd := by
      funext z
      exact Fin.append_right z.1.val z.2.val i
    rw [hh, ← Measure.map_map (mev i) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, b]

theorem all_lengths {ν : Measure X}
    (h : ∀ k, d + 1 ≤ k → k ≤ 2*d + 1 → Mix c k ν) (hn : d + 1 ≤ n) :
    Mix c n ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hk : n ≤ 2*d + 1
    · exact h n hn hk
    have h' := (h (d+1) le_rfl (by omega)).append (ih (n-(d+1)) (by omega) (by omega))
    rwa [Nat.add_sub_of_le hn] at h'
end ConvexMix
